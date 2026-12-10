import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitializedWord
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The actual initialized decoded-word instrument and its finite Born laws. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ENNReal

def withReadout {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
    (U : Operator (Dimension n)) (hU : U ∈ Matrix.unitaryGroup (Fin (Dimension n)) ℂ)
    (readout : Instrument L (Dimension n) (Dimension n)) :
    Instrument (LocalResetLeaf n × L) (Dimension n) (Dimension n) :=
  ((wireResetInstrument (localPhysicalQubits n)).seq
    ((unitaryInstrument U hU).seq readout)).coarsen (fun z => (z.1,z.2.2))

theorem withReadout_branch {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
    (U : Operator (Dimension n)) (hU : U ∈ Matrix.unitaryGroup (Fin (Dimension n)) ℂ)
    (readout : Instrument L (Dimension n) (Dimension n))
    (κ : LocalResetLeaf n) (z : L) (X : Operator (Dimension n)) :
    (withReadout n U hU readout).branch (κ,z) X =
      readout.branch z (conjBranch U
        ((wireResetInstrument (localPhysicalQubits n)).branch κ X)) := by
  dsimp only [withReadout,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen]
  rw [Finset.sum_eq_single (κ,(0,z))]
  · rfl
  · intro a ha hne
    have he := (Finset.mem_filter.mp ha).2
    have hp : a.1 = κ ∧ a.2.2 = z := Prod.mk.inj he
    exact (hne (Prod.ext hp.1 (Prod.ext (Subsingleton.elim _ _) hp.2))).elim
  · intro hn
    exact (hn (by simp)).elim

def instrument (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (r : ℕ) :
    Instrument (Outcome n) (Dimension n) (Dimension n) :=
  withReadout n (localInitializedWordMatrix n p q B a ω t ε i₀ r)
    (localInitializedWordMatrix_unitary n p q B a ω t ε i₀ r hB)
    (FineLabel.instrument n)

theorem instrument_branch (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (r : ℕ)
    (κ : LocalResetLeaf n) (z : FineLabel.Outcome) (X : Operator (Dimension n)) :
    (instrument n p q B a ω t ε i₀ hB r).branch (κ,z) X =
      (FineLabel.instrument n).branch z
        (conjBranch (localInitializedWordMatrix n p q B a ω t ε i₀ r)
          ((wireResetInstrument (localPhysicalQubits n)).branch κ X)) :=
  withReadout_branch n _ _ _ κ z X

section Actual
attribute [local irreducible] computedRawSchedule NativeWord.expectedOutput
  NativeWord.expectedOps NativeWord.numericTapes rationalGeneratedCoefficients
  rationalGeneratedPrepareBits

theorem instrument_actual (A Ω T E Z : BinaryRationalInput)
    (ha : 0 < A.value) (haw : A.value < Ω.value)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (B : Matrix (Reg n) (Reg n) ℂ) (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome) :
    (instrument n p q B A.value Ω.value T.value E.value i₀ hB r).branch (κ,z) =
      initializedBranch A Ω T E Z n p q i₀ B r κ z := by
  apply LinearMap.ext
  intro X
  rw [instrument_branch]
  simp only [initializedBranch,LinearMap.comp_apply,
    emitted_cpFold A Ω T E Z ha haw]
  rw [localInitializedWordMatrix,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
  rw [← conjBranch_comp]
  rfl

end Actual

private theorem reset_kraus_output {D : ℕ} (zero b : Fin D) (X : Operator D) :
    resetKraus zero b * X * (resetKraus zero b)ᴴ =
      X b b • outerProduct (Qatlib.Foundations.PureStateMath.Ket zero) := by
  ext i j
  by_cases hi : i = zero <;> by_cases hj : j = zero <;>
    simp [resetKraus,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.smul_apply,outerProduct,Qatlib.Foundations.PureStateMath.Ket,hi,hj]

private theorem reset_leaf_output (m : ℕ)
    (κ : Fin (observedLeafCount (wireResetProgram m))) (X : Operator (2^m)) :
    (wireResetInstrument m).branch κ X =
      Matrix.trace ((wireResetInstrument m).branch κ X) •
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (wireResetZero m)) := by
  obtain ⟨e,he⟩ := wire_reset_leaf_encoding m
  have hk := he (e.symm κ)
  rw [e.apply_symm_apply] at hk
  have hb : (wireResetInstrument m).branch κ X =
      X (bitVecEquiv m (e.symm κ)) (bitVecEquiv m (e.symm κ)) •
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (wireResetZero m)) := by
    change (observedLeaf 1 (wireResetProgram m) κ).operator * X *
      (observedLeaf 1 (wireResetProgram m) κ).operatorᴴ = _
    rw [hk,reset_kraus_output]
  rw [hb,Matrix.trace_smul,(outerProduct_density (normalized_ket _)).2]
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
    simp [relabelState,Qatlib.Foundations.PureStateMath.Ket,wireResetZero,localPhysicalFinCode,Equiv.symm_apply_eq]
    split_ifs <;> first | rfl | contradiction
  rw [hz]
  change ApplyGate (relabelGate (localPhysicalFinCode n) _)
    (relabelState (localPhysicalFinCode n) _) = _
  rw [applyGate_relabelGate,applyGate_mul]
  change relabelState (localPhysicalFinCode n)
    (evaluate (localPhysicalInput n B) (rationalLocalGeneratedWord n p q a ω t ε i₀ r) *ᵥ
      (reflectionProgramMatrix (localPhysicalInitializationFlips n i₀) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (ZeroStr (localPhysicalQubits n)))) = _
  dsimp only [localPhysicalQubits]
  rw [localPhysicalInitializationFlips_ket,localPhysicalEmbed_ket]
  rfl

theorem instrument_factored (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (r : ℕ)
    (κ : LocalResetLeaf n) (z : FineLabel.Outcome) (X : Operator (Dimension n)) :
    (instrument n p q B a ω t ε i₀ hB r).branch (κ,z) X =
      Matrix.trace ((wireResetInstrument (localPhysicalQubits n)).branch κ X) •
        (FineLabel.instrument n).branch z
          (outerProduct (relabelState (localPhysicalFinCode n)
            (rationalLocalGeneratedRun n p q B a ω t ε i₀ r))) := by
  rw [instrument_branch]
  conv_lhs => rw [reset_leaf_output]
  simp only [map_smul]
  rw [conjBranch_outerProduct,initialized_word_zero]

theorem pmf_map_coarsen {L K : Type} [Fintype L] [Fintype K] [DecidableEq K]
    {D : ℕ} (I : Instrument L D D) (f : L → K) (ρ : ClockDensity D) :
    (instrumentPMF I ρ.property).map f = instrumentPMF (I.coarsen f) ρ.property := by
  ext z
  rw [PMF.map_apply,tsum_fintype,instrumentPMF_apply,instrumentProb_coarsen,
    ENNReal.ofReal_sum_of_nonneg (fun l _ => instrumentProb_nonneg I ρ.property.1 l)]
  simp only [Finset.sum_filter,instrumentPMF_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [eq_comm]

theorem withReadout_coarsen_branch {L K : Type} [Fintype L] [Fintype K]
    [DecidableEq L] [DecidableEq K] (n : ℕ)
    (U : Operator (Dimension n)) (hU : U ∈ Matrix.unitaryGroup (Fin (Dimension n)) ℂ)
    (I : Instrument L (Dimension n) (Dimension n)) (f : L → K)
    (κ : LocalResetLeaf n) (z : K) (X : Operator (Dimension n)) :
    ((withReadout n U hU I).coarsen (fun a => (a.1,f a.2))).branch (κ,z) X =
      (I.coarsen f).branch z
        (conjBranch U ((wireResetInstrument (localPhysicalQubits n)).branch κ X)) := by
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,LinearMap.sum_apply,Finset.sum_filter,
    Fintype.sum_prod_type,Prod.mk.injEq]
  rw [Finset.sum_eq_single κ]
  · simp only [true_and]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : f a = z
    · simp only [if_pos ha]
      exact withReadout_branch n U hU I κ a X
    · simp [ha]
  · intro a _ hne
    apply Finset.sum_eq_zero
    intro b _
    simp [hne]
  · simp

theorem instrument_coarse_pmf (hFine : FineLabel.FineLabelSpecification)
    (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (r : ℕ) (ρ : Density n) :
    (instrumentPMF (instrument n p q B a ω t ε i₀ hB r) ρ.property).map
      (fun z => (z.1,FineLabel.accept z.2)) =
      instrumentPMF (localInitializedInstrument n p q B a ω t ε i₀ r hB) ρ.property := by
  rw [pmf_map_coarsen]
  ext z
  rcases z with ⟨κ,b⟩
  rw [instrumentPMF_apply,instrumentPMF_apply]
  unfold instrumentProb
  change ENNReal.ofReal (Matrix.trace
    (((withReadout n (localInitializedWordMatrix n p q B a ω t ε i₀ r)
      (localInitializedWordMatrix_unitary n p q B a ω t ε i₀ r hB)
      (FineLabel.instrument n)).coarsen
        (fun a : Outcome n => (a.1,FineLabel.accept a.2))).branch (κ,b) ρ.val)).re = _
  rw [withReadout_coarsen_branch]
  have ho : localInitializedInstrument n p q B a ω t ε i₀ r hB =
      withReadout n (localInitializedWordMatrix n p q B a ω t ε i₀ r)
        (localInitializedWordMatrix_unitary n p q B a ω t ε i₀ r hB)
        (localPhysicalFlagInstrument n) := rfl
  rw [ho,withReadout_branch]
  have hf := hFine.2.2 n
    (conjBranch (localInitializedWordMatrix n p q B a ω t ε i₀ r)
      ((wireResetInstrument (localPhysicalQubits n)).branch κ ρ.val))
  cases b
  · exact congrArg (fun x : ℂ => ENNReal.ofReal x.re) hf.2.1
  · exact congrArg (fun x : ℂ => ENNReal.ofReal x.re) (congrArg Matrix.trace hf.1)

/-- For arbitrary sampling precision: forgetting only the additional fine bit
readout yields the original initialized raw law, including the reset leaf. -/
theorem rawLaw_coarse (hFine : FineLabel.FineLabelSpecification)
    (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n) :
    (rawLaw n s (instrument n p q B a ω t ε i₀ hB) ρ).map
      (fun z => ((z.1.1,z.1.2.1,FineLabel.accept z.1.2.2),z.2)) =
      localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ := by
  simp only [rawLaw,localInitializedRawLaw,PMF.map_bind,PMF.map_comp,Function.comp_def]
  congr 1
  funext z
  have he := congrArg (fun μ : PMF (LocalResetLeaf n × Bool) =>
    μ.map (fun out => ((out.1,z.1,out.2),z.2)))
      (instrument_coarse_pmf hFine n p q B a ω t ε i₀ hB
        (rationalWindowRound s z.1).val ρ)
  simpa only [PMF.map_comp,Function.comp_def] using he

private theorem tagged_law {K L X : Type} [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] [DecidableEq X]
    (μ : PMF (K × L)) (x y : X) (k l : ℕ) (κ : K) (o : L) :
    (μ.map (fun z => ((z.1,x,z.2),k))) ((κ,y,o),l) =
      if x = y ∧ k = l then μ (κ,o) else 0 := by
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst x
    by_cases hkl : k = l
    · subst k
      simp [Prod.mk.injEq,ite_and]
    · simp [Prod.mk.injEq,hkl,Ne.symm hkl]
  · simp [Prod.mk.injEq,hxy,Ne.symm hxy]

theorem rawLaw_point (n s : ℕ)
    (J : ℕ → Instrument (Outcome n) (Dimension n) (Dimension n)) (ρ : Density n)
    (κ : LocalResetLeaf n) (bits : Reg (s+1)) (z : FineLabel.Outcome) (k : ℕ) :
    rawLaw n s J ρ ((κ,bits,z),k) = fairBitsCosted (s+1) (bits,k) *
      ENNReal.ofReal (instrumentProb (J (rationalWindowRound s bits).val) ρ.val (κ,z)) := by
  rw [rawLaw,PMF.bind_apply,tsum_eq_single (bits,k)]
  · rw [tagged_law,if_pos ⟨rfl,rfl⟩]
    rfl
  · intro a ha
    rw [tagged_law]
    have hn : ¬ (a.1 = bits ∧ a.2 = k) := fun h => ha (Prod.ext h.1 h.2)
    rw [if_neg hn,mul_zero]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
