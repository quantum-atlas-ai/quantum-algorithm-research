import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedTrialModel
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.HhlAlgorithms.UniformHHL
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual reset leaves, their costs, and the coherent initialized trial. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

private theorem flag_branch (n : ℕ) (o : Bool)
    (A : Operator (2 ^ localPhysicalQubits n)) :
    (localPhysicalFlagInstrument n).branch o A =
      conjBranch (if o then Projector (localPhysicalFinSuccess n)
        else 1 - Projector (localPhysicalFinSuccess n)) A := by
  change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 =>
      (observedLeaf 1 (localPhysicalFlagProgram n) i).accepted = o),
      (observedInstrument 1 (by simp) (localPhysicalFlagProgram n)
        (by exact ⟨projector_isOrthogonalProjector _, trivial, trivial⟩)).branch i) A = _
  rw [LinearMap.sum_apply]
  simp only [Finset.sum_filter, Fin.sum_univ_two]
  cases o <;> simp [observedLeaf, localPhysicalFlagProgram, observedKrausLeaves,
    Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, observedInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch,
    conjBranch_apply]

private theorem initialized_branch_expand (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (κ : LocalResetLeaf n) (o : Bool)
    (A : Operator (2 ^ localPhysicalQubits n)) :
    (localInitializedInstrument n p q B a ω t ε i₀ r hB).branch (κ,o) A =
      (localPhysicalFlagInstrument n).branch o
        (conjBranch (localInitializedWordMatrix n p q B a ω t ε i₀ r)
          ((wireResetInstrument (localPhysicalQubits n)).branch κ A)) := by
  dsimp only [localInitializedInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen]
  rw [Finset.sum_eq_single (κ, (0, o))]
  · rfl
  · intro z hz hne
    have hh := (Finset.mem_filter.mp hz).2
    have hp : z.1 = κ ∧ z.2.2 = o := Prod.mk.inj hh
    exfalso
    apply hne
    exact Prod.ext hp.1 (Prod.ext (Subsingleton.elim _ _) hp.2)
  · intro hn
    exact (hn (by simp)).elim

private theorem reset_kraus_output {D : ℕ} (zero b : Fin D) (A : Operator D) :
    resetKraus zero b * A * (resetKraus zero b)ᴴ =
      A b b • outerProduct (Qatlib.Foundations.PureStateMath.Ket zero) := by
  ext x y
  by_cases hx : x = zero <;> by_cases hy : y = zero <;>
    simp [resetKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, hx, hy]

private theorem reset_leaf_output (m : ℕ)
    (κ : Fin (observedLeafCount (wireResetProgram m))) (A : Operator (2 ^ m)) :
    (wireResetInstrument m).branch κ A =
      Matrix.trace ((wireResetInstrument m).branch κ A) •
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (wireResetZero m)) := by
  obtain ⟨e, he⟩ := wire_reset_leaf_encoding m
  have hk := he (e.symm κ)
  rw [e.apply_symm_apply] at hk
  have hbranch : (wireResetInstrument m).branch κ A =
      A (bitVecEquiv m (e.symm κ)) (bitVecEquiv m (e.symm κ)) •
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (wireResetZero m)) := by
    change (observedLeaf 1 (wireResetProgram m) κ).operator * A *
      (observedLeaf 1 (wireResetProgram m) κ).operatorᴴ = _
    rw [hk, reset_kraus_output]
  rw [hbranch, Matrix.trace_smul, (outerProduct_density (normalized_ket _)).2]
  simp

private theorem initialized_word_zero (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ) :
    localInitializedWordMatrix n p q B a ω t ε i₀ r *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (wireResetZero (localPhysicalQubits n)) =
      relabelState (localPhysicalFinCode n)
        (rationalLocalGeneratedRun n p q B a ω t ε i₀ r) := by
  have hz : Qatlib.Foundations.PureStateMath.Ket (wireResetZero (localPhysicalQubits n)) =
      relabelState (localPhysicalFinCode n) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (localPhysicalQubits n))) := by
    funext j
    simp [relabelState, Qatlib.Foundations.PureStateMath.Ket, wireResetZero, localPhysicalFinCode, Equiv.symm_apply_eq]
    split_ifs <;> first | rfl | contradiction
  rw [hz]
  change ApplyGate (relabelGate (localPhysicalFinCode n) _)
    (relabelState (localPhysicalFinCode n) _) = _
  rw [applyGate_relabelGate, applyGate_mul]
  change relabelState (localPhysicalFinCode n)
    (evaluate (localPhysicalInput n B) (rationalLocalGeneratedWord n p q a ω t ε i₀ r) *ᵥ
      (reflectionProgramMatrix (localPhysicalInitializationFlips n i₀) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (ZeroStr (localPhysicalQubits n)))) = _
  dsimp only [localPhysicalQubits]
  rw [localPhysicalInitializationFlips_ket, localPhysicalEmbed_ket]
  rfl

private theorem branch_relabel {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (S : Finset I) (o : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    ProjectiveBranch (Projector (S.map e.toEmbedding)) o (relabelState e ψ) =
      relabelState e (ProjectiveBranch (Projector S) o ψ) := by
  have hm (j : J) : j ∈ S.map e.toEmbedding ↔ e.symm j ∈ S := by
    constructor
    · intro hj
      obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hj
      change e i = j at he
      rw [← he, e.symm_apply_apply]
      exact hi
    · intro hj
      exact Finset.mem_map.mpr ⟨e.symm j, hj, e.apply_symm_apply j⟩
  have ht : Collapse (relabelState e ψ) (S.map e.toEmbedding) =
      relabelState e (Collapse ψ S) := by
    funext j
    simp only [collapse_apply, relabelState, Function.comp_apply, hm]
  cases o
  · change (1 - Projector (S.map e.toEmbedding)) *ᵥ relabelState e ψ =
      relabelState e ((1 - Projector S) *ᵥ ψ)
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
    change relabelState e ψ - Collapse (relabelState e ψ) (S.map e.toEmbedding) =
      relabelState e (ψ - Collapse ψ S)
    rw [ht]
    rfl
  · exact ht

private theorem mass_relabel {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.MeasureProb (relabelState e ψ) Finset.univ = Qatlib.Foundations.PureStateMath.MeasureProb ψ Finset.univ := by
  exact e.symm.sum_comp (fun i => BornProb ψ i)

theorem localInitializedInstrument_branch (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (κ : LocalResetLeaf n) (o : Bool)
    (A : Operator (2 ^ localPhysicalQubits n)) :
    (localInitializedInstrument n p q B a ω t ε i₀ r hB).branch (κ,o) A =
      Matrix.trace ((wireResetInstrument (localPhysicalQubits n)).branch κ A) •
        outerProduct (relabelState (localPhysicalFinCode n)
          (ProjectiveBranch (Projector (localPhysicalSuccessSet n)) o
            (rationalLocalGeneratedRun n p q B a ω t ε i₀ r))) := by
  rw [initialized_branch_expand]
  conv_lhs => rw [reset_leaf_output]
  simp only [map_smul]
  rw [conjBranch_outerProduct, initialized_word_zero, flag_branch, conjBranch_outerProduct]
  change _ • outerProduct
    (ProjectiveBranch (Projector ((localPhysicalSuccessSet n).map
      (localPhysicalFinCode n).toEmbedding)) o (relabelState (localPhysicalFinCode n) _)) = _
  rw [branch_relabel]

private theorem initialized_probability (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n)
    (κ : LocalResetLeaf n) (o : Bool) :
    instrumentPMF (localInitializedInstrument n p q B a ω t ε i₀ r hB) ρ.property (κ,o) =
      instrumentPMF (wireResetInstrument (localPhysicalQubits n)) ρ.property κ *
        ENNReal.ofReal (ProjectiveBranchMass (Projector (localPhysicalSuccessSet n)) o
          (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) := by
  have hm : instrumentProb (localInitializedInstrument n p q B a ω t ε i₀ r hB)
      ρ.val (κ,o) = instrumentProb (wireResetInstrument (localPhysicalQubits n)) ρ.val κ *
        ProjectiveBranchMass (Projector (localPhysicalSuccessSet n)) o
          (rationalLocalGeneratedRun n p q B a ω t ε i₀ r) := by
    rw [instrumentProb, localInitializedInstrument_branch, Matrix.trace_smul,
      trace_branch_eq _ ρ.property.1, trace_outerProduct]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    change _ * Qatlib.Foundations.PureStateMath.MeasureProb (relabelState (localPhysicalFinCode n) _) Finset.univ = _
    rw [mass_relabel]
    rfl
  rw [instrumentPMF_apply, hm, ENNReal.ofReal_mul
    (instrumentProb_nonneg _ ρ.property.1 _)]
  rfl

private theorem initialized_flag_marginal (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n)
    (hy : Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) :
    (instrumentPMF (localInitializedInstrument n p q B a ω t ε i₀ r hB)
      ρ.property).map Prod.snd =
      uniformHHLFlagTrialLaw (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)
        hy (localPhysicalSuccessSet n) := by
  classical
  have hs : (∑ κ : LocalResetLeaf n,
      instrumentPMF (wireResetInstrument (localPhysicalQubits n)) ρ.property κ) = 1 := by
    simpa only [tsum_fintype] using
      (instrumentPMF (wireResetInstrument (localPhysicalQubits n)) ρ.property).tsum_coe
  ext o
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases o <;>
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
      ite_false, ite_true, add_zero, zero_add, initialized_probability] <;>
    rw [← Finset.sum_mul, hs, one_mul] <;> rfl


private theorem initialized_raw_erase (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n)
    (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) :
    (localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ).map
      (fun z => ((z.1.2.1, z.1.2.2), z.2)) =
      rationalBornTrialLaw s (rationalLocalGeneratedRun n p q B a ω t ε i₀)
        hy (localPhysicalSuccessSet n) := by
  simp only [localInitializedRawLaw, rationalBornTrialLaw, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  congr 1
  funext z
  have he := congrArg (fun μ : PMF Bool => μ.map (fun o => ((z.1,o),z.2)))
    (initialized_flag_marginal n p q B a ω t ε i₀ (rationalWindowRound s z.1).val
      hB ρ (hy _))
  simpa only [PMF.map_comp, Function.comp_def] using he

private theorem tagged_reset_law {K X : Type} [Fintype K] [DecidableEq K] [DecidableEq X]
    (μ : PMF (K × Bool)) (x y : X) (k l : ℕ) (κ : K) (o : Bool) :
    (μ.map (fun z => ((z.1,x,z.2),k))) ((κ,y,o),l) =
      if x = y ∧ k = l then μ (κ,o) else 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst x
    by_cases hkl : k = l
    · subst k
      cases o <;> simp [Prod.mk.injEq]
    · simp [Prod.mk.injEq, hkl, Ne.symm hkl]
  · simp [Prod.mk.injEq, hxy, Ne.symm hxy]

private theorem initialized_raw_point (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n)
    (κ : LocalResetLeaf n) (bits : Reg (s+1)) (o : Bool) (k : ℕ) :
    localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ ((κ,bits,o),k) =
      fairBitsCosted (s+1) (bits,k) *
        instrumentPMF (localInitializedInstrument n p q B a ω t ε i₀
          (rationalWindowRound s bits).val hB) ρ.property (κ,o) := by
  rw [localInitializedRawLaw, PMF.bind_apply]
  rw [tsum_eq_single (bits,k)]
  · rw [tagged_reset_law, if_pos ⟨rfl,rfl⟩]
  · intro z hz
    rw [tagged_reset_law]
    have hn : ¬ (z.1 = bits ∧ z.2 = k) := fun h => hz (Prod.ext h.1 h.2)
    rw [if_neg hn, mul_zero]

private theorem conditional_direction {I : Type} [Fintype I] [DecidableEq I]
    {ψ φ : Qatlib.Foundations.PureStateMath.QState I} (h : ConditionalState ψ = some φ) :
    ∃ c : ℂ, ψ = c • φ := by
  unfold ConditionalState at h
  split_ifs at h with hp
  have he : PostMeasure ψ Finset.univ = φ := Option.some.inj h
  have hc : (Real.sqrt (Qatlib.Foundations.PureStateMath.MeasureProb ψ Finset.univ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  refine ⟨(Real.sqrt (Qatlib.Foundations.PureStateMath.MeasureProb ψ Finset.univ) : ℂ), ?_⟩
  rw [← he]
  funext i
  simp [PostMeasure, collapse_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hc]

private theorem outer_smul {I : Type} (c : ℂ) (φ : Qatlib.Foundations.PureStateMath.QState I) :
    outerProduct (c • φ) = (c * star c) • outerProduct φ := by
  ext i j
  simp [outerProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_comm, mul_left_comm]

private theorem clock_pure {L : Type} [Fintype L] {D : ℕ}
    (J : Instrument L D D) (ρ : ClockDensity D) (l : L) (φ : Qatlib.Foundations.PureStateMath.QState (Fin D))
    (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) (hp : 0 < instrumentProb J ρ.val l)
    (hd : ∃ c : ℂ, J.branch l ρ.val = c • outerProduct φ) :
    (clockConditional J ρ l).val = outerProduct φ := by
  obtain ⟨c, hc⟩ := hd
  have ht : (instrumentProb J ρ.val l : ℂ) = c := by
    rw [← trace_branch_eq J ρ.property.1, hc, Matrix.trace_smul,
      (outerProduct_density hφ).2]
    simp
  have hn : (instrumentProb J ρ.val l : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hh := clockConditional_reconstruct J ρ l
  rw [hc, ← ht] at hh
  have hi := congrArg (fun A => (instrumentProb J ρ.val l : ℂ)⁻¹ • A) hh
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hi

private def initializedReceipt (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n)
    (z : (LocalResetLeaf n × Reg (s+1) × Bool) × ℕ) : LocalInitializedReceipt n :=
  let κ := z.1.1
  let r := (rationalWindowRound s z.1.2.1).val
  let word := rationalLocalGeneratedWord n p q a ω t ε i₀ r
  let leaf := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) κ
  { output := if z.1.2.2 then ConditionalState
      (localPhysicalReadData n (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) else none
    physical := clockConditional (localInitializedInstrument n p q B a ω t ε i₀ r hB)
      ρ (κ,z.1.2.2)
    core := ![z.2,0,adjointQueryCount word,adjointGateCount word]
    resetLeaf := κ
    initializationGates := leaf.gates + (localPhysicalInitializationFlips n i₀).length
    initializationMeasurements := leaf.measurements
    labelMeasurements := 1 }

private theorem initialized_trial_erase (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n)
    (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) :
    (localInitializedTrial n p q B a ω t ε i₀ s hB ρ).map (fun z => (z.output,z.core)) =
      rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy := by
  let f := fun z : (Reg (s+1) × Bool) × ℕ =>
    let r := (rationalWindowRound s z.1.1).val
    let word := rationalLocalGeneratedWord n p q a ω t ε i₀ r
    (if z.1.2 then ConditionalState
      (localPhysicalReadData n (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) else none,
      (![z.2,0,adjointQueryCount word,adjointGateCount word] : RationalResourceLedger))
  have he := congrArg (fun μ : CostedLaw (Reg (s+1) × Bool) => μ.map f)
    (initialized_raw_erase n p q B a ω t ε i₀ s hB ρ hy)
  simpa only [localInitializedTrial, rationalLocalGeneratedTrial, PMF.map_comp,
    Function.comp_def, f] using he

/-- G53: the actual initialized trial retains its sampled reset leaf, its exact
cost metadata and physical post-state. Forgetting those additional records gives
the original fair-bit/label-Born trial, for every incoming density. -/
theorem rational_local_initialized_trial :
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n),
    regPauliString n p * regPauliString n q = -(regPauliString n q * regPauliString n p) →
    0 < a → a < ω → 0 < ε → ε ≤ 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r),
      let y := rationalLocalGeneratedRun n p q B a ω t ε i₀
      let raw := localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ
      let law := localInitializedTrial n p q B a ω t ε i₀ s hB ρ
      let M : ℕ := 2 ^ s
      (raw.map (fun z => ((z.1.2.1, z.1.2.2), z.2))) =
        rationalBornTrialLaw s y hy (localPhysicalSuccessSet n) ∧
      law.map (fun z => (z.output, z.core)) =
        rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun z => z.output = none) ≤ ENNReal.ofReal (7/8 : ℝ) ∧
      (∀ (κ : LocalResetLeaf n) (bits : Reg (s+1)) (o : Bool) (k : ℕ),
        raw ((κ, bits, o), k) =
          instrumentPMF (wireResetInstrument (localPhysicalQubits n)) ρ.property κ *
            rationalBornTrialLaw s y hy (localPhysicalSuccessSet n) ((bits,o),k)) ∧
      (∀ (r : ℕ) (κ : LocalResetLeaf n) (o : Bool)
          (A : Operator (2 ^ localPhysicalQubits n)),
        (localInitializedInstrument n p q B a ω t ε i₀ r hB).branch (κ,o) A =
          Matrix.trace ((wireResetInstrument (localPhysicalQubits n)).branch κ A) •
            outerProduct (relabelState (localPhysicalFinCode n)
              (ProjectiveBranch (Projector (localPhysicalSuccessSet n)) o (y r)))) ∧
      (∀ z ∈ law.support,
        let leaf := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) z.resetLeaf
        z.initializationGates = leaf.gates + (localPhysicalInitializationFlips n i₀).length ∧
        z.initializationMeasurements = leaf.measurements ∧
        z.initializationGates ≤ localPhysicalQubits n + (2+n) ∧
        z.initializationMeasurements = localPhysicalQubits n ∧
        z.labelMeasurements = 1 ∧
        z.core 0 = s+1 ∧ z.core 1 = 0 ∧ z.core 2 ≤ 2*M-1 ∧
        z.core 3 ≤ M*(38*n+83) ∧
        localInitializedQuantumOverhead z ≤ M*(38*n+83) + 2*localPhysicalQubits n + (2+n) + 1 ∧
        (∀ φ, z.output = some φ → Qatlib.Foundations.PureStateMath.Normalized φ ∧
          z.physical.val = outerProduct (relabelState (localPhysicalFinCode n)
            (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
          Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) a ω)) *ᵥ
                (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))) := by
  intro n p q B a ω t ε i₀ s hB ρ hPQ ha haω hε hε1 hs
  obtain ⟨hy, hconditional, hfail, hsupport⟩ :=
    rational_local_generated_trial n p q B a ω t ε i₀ s hPQ hB ha haω hε hε1 hs
  have herase := initialized_raw_erase n p q B a ω t ε i₀ s hB ρ hy
  have hcore := initialized_trial_erase n p q B a ω t ε i₀ s hB ρ hy
  refine ⟨hy, herase, hcore, ?_, ?_, ?_, ?_⟩
  · rw [← hcore, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map] at hfail
    exact hfail
  · intro κ bits o k
    rw [initialized_raw_point, initialized_probability,
      (rational_born_trial_actual_law (LocalPhysicalRegister n) s
        (rationalLocalGeneratedRun n p q B a ω t ε i₀) hy (localPhysicalSuccessSet n)).1]
    ring
  · intro r κ o A
    exact localInitializedInstrument_branch n p q B a ω t ε i₀ r hB κ o A
  · intro z hz
    have hmem : (z.output,z.core) ∈
        (rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy).support := by
      rw [← hcore]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    obtain ⟨hbits, hzero, hinput, hgate, hout⟩ := hsupport (z.output,z.core) hmem
    change z ∈ ((localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ).map
      (initializedReceipt n p q B a ω t ε i₀ s hB ρ)).support at hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have hleaf := wire_reset_leaf_counts (localPhysicalQubits n) w.1.1
    have hflip : (localPhysicalInitializationFlips n i₀).length ≤ 2+n :=
      local_source_flips_length _ _
    have hinit : (initializedReceipt n p q B a ω t ε i₀ s hB ρ w).initializationGates ≤
        localPhysicalQubits n + (2+n) := Nat.add_le_add hleaf.2.2.2 hflip
    refine ⟨rfl, rfl, hinit, hleaf.2.2.1, rfl,
      hbits, hzero, hinput, hgate, ?_, ?_⟩
    · change (initializedReceipt n p q B a ω t ε i₀ s hB ρ w).core 3 +
        (initializedReceipt n p q B a ω t ε i₀ s hB ρ w).initializationGates +
        (initializedReceipt n p q B a ω t ε i₀ s hB ρ w).initializationMeasurements +
        (initializedReceipt n p q B a ω t ε i₀ s hB ρ w).labelMeasurements ≤ _
      have hm : (initializedReceipt n p q B a ω t ε i₀ s hB ρ w).initializationMeasurements =
          localPhysicalQubits n := hleaf.2.2.1
      have hl : (initializedReceipt n p q B a ω t ε i₀ s hB ρ w).labelMeasurements = 1 := rfl
      have hg : (initializedReceipt n p q B a ω t ε i₀ s hB ρ w).core 3 ≤
          2^s * (38*n+83) := hgate
      rw [hm, hl]
      omega
    · intro φ hφ
      obtain ⟨hnorm, herr⟩ := hout φ hφ
      refine ⟨hnorm, ?_, herr⟩
      have ho : w.1.2.2 = true := by
        cases he : w.1.2.2
        · simp [initializedReceipt, he] at hφ
        · rfl
      let r := (rationalWindowRound s w.1.2.1).val
      let J := localInitializedInstrument n p q B a ω t ε i₀ r hB
      let Ψ := localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ)
      have hc : ConditionalState (localPhysicalReadData n
          (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) = some φ := by
        simpa only [initializedReceipt, ho, if_true] using hφ
      have hcphys : ConditionalState (ProjectiveBranch (Projector (localPhysicalSuccessSet n))
          true (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) = some Ψ := by
        change ProjectiveConditionalState (Projector (localPhysicalSuccessSet n)) true _ = _
        simpa only [hc, Option.map_some] using hconditional r
      have hnraw := (PMF.mem_support_iff _ _).mp hw
      have hJ : instrumentPMF J ρ.property (w.1.1,true) ≠ 0 := by
        intro he
        apply hnraw
        have hh := initialized_raw_point n p q B a ω t ε i₀ s hB ρ
          w.1.1 w.1.2.1 w.1.2.2 w.2
        rw [ho, he, mul_zero] at hh
        change localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ
          ((w.1.1,w.1.2.1,w.1.2.2),w.2) = 0
        rw [ho]
        exact hh
      have hp : 0 < instrumentProb J ρ.val (w.1.1,true) := by
        by_contra h
        apply hJ
        exact ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h)
      change (clockConditional J ρ (w.1.1,w.1.2.2)).val = _
      rw [ho]
      apply clock_pure J ρ (w.1.1,true) (relabelState (localPhysicalFinCode n) Ψ)
        (normalized_relabelState _ (normalized_of_conditionalState_eq_some hcphys)) hp
      obtain ⟨c, hdir⟩ := conditional_direction hcphys
      refine ⟨Matrix.trace ((wireResetInstrument (localPhysicalQubits n)).branch w.1.1 ρ.val) *
        (c * star c), ?_⟩
      rw [localInitializedInstrument_branch]
      have hv : relabelState (localPhysicalFinCode n)
          (ProjectiveBranch (Projector (localPhysicalSuccessSet n)) true
            (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) =
            c • relabelState (localPhysicalFinCode n) Ψ := by
        rw [hdir]
        rfl
      rw [hv, outer_smul, smul_smul]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
