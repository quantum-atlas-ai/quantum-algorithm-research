import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitializedInstrument
import QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.HhlAlgorithms.UniformHHL
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Initialized trials of the actual decoded native word, with ordinary
forward/adjoint calls, fine label readout and retained physical receipts. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ENNReal

attribute [local irreducible] computedRawSchedule NativeWord.expectedOutput
  NativeWord.expectedOps NativeWord.numericTapes rationalGeneratedCoefficients
  rationalGeneratedPrepareBits

private theorem mass_relabel {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.MeasureProb (relabelState e ψ) Finset.univ = Qatlib.Foundations.PureStateMath.MeasureProb ψ Finset.univ :=
  e.symm.sum_comp (fun i => BornProb ψ i)

private theorem old_probability (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n)
    (κ : LocalResetLeaf n) (o : Bool) :
    instrumentPMF (localInitializedInstrument n p q B a ω t ε i₀ r hB) ρ.property (κ,o) =
      instrumentPMF (wireResetInstrument (localPhysicalQubits n)) ρ.property κ *
        ENNReal.ofReal (ProjectiveBranchMass (Projector (localPhysicalSuccessSet n)) o
          (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) := by
  have hm : instrumentProb (localInitializedInstrument n p q B a ω t ε i₀ r hB)
      ρ.val (κ,o) = instrumentProb (wireResetInstrument (localPhysicalQubits n)) ρ.val κ *
        ProjectiveBranchMass (Projector (localPhysicalSuccessSet n)) o
          (rationalLocalGeneratedRun n p q B a ω t ε i₀ r) := by
    rw [instrumentProb,localInitializedInstrument_branch,Matrix.trace_smul,
      trace_branch_eq _ ρ.property.1,trace_outerProduct]
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    change _ * Qatlib.Foundations.PureStateMath.MeasureProb (relabelState (localPhysicalFinCode n) _) Finset.univ = _
    rw [mass_relabel]
    rfl
  rw [instrumentPMF_apply,hm,ENNReal.ofReal_mul (instrumentProb_nonneg _ ρ.property.1 _)]
  rfl

private theorem old_flag_marginal (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n)
    (hy : Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) :
    (instrumentPMF (localInitializedInstrument n p q B a ω t ε i₀ r hB) ρ.property).map
      Prod.snd = uniformHHLFlagTrialLaw (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)
        hy (localPhysicalSuccessSet n) := by
  have hs : (∑ κ : LocalResetLeaf n,
      instrumentPMF (wireResetInstrument (localPhysicalQubits n)) ρ.property κ) = 1 := by
    simpa only [tsum_fintype] using
      (instrumentPMF (wireResetInstrument (localPhysicalQubits n)) ρ.property).tsum_coe
  ext o
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
  cases o <;>
    simp only [Fintype.sum_bool,Bool.false_eq_true,Bool.true_eq_false,
      ite_false,ite_true,add_zero,zero_add,old_probability] <;>
    rw [← Finset.sum_mul,hs,one_mul] <;> rfl

private theorem old_raw_born (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n)
    (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) :
    (localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ).map
      (fun z => ((z.1.2.1,z.1.2.2),z.2)) =
      rationalBornTrialLaw s (rationalLocalGeneratedRun n p q B a ω t ε i₀)
        hy (localPhysicalSuccessSet n) := by
  simp only [localInitializedRawLaw,rationalBornTrialLaw,PMF.map_bind,
    PMF.map_comp,Function.comp_def]
  congr 1
  funext z
  have he := congrArg (fun μ : PMF Bool => μ.map (fun o => ((z.1,o),z.2)))
    (old_flag_marginal n p q B a ω t ε i₀ (rationalWindowRound s z.1).val hB ρ (hy _))
  simpa only [PMF.map_comp,Function.comp_def] using he

/-- Arbitrary-window Born marginal. This does not require the family window
equation, a success bound, or an extra assumption on the incoming density. -/
theorem rawLaw_born (hFine : FineLabel.FineLabelSpecification)
    (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n)
    (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) :
    (rawLaw n s (instrument n p q B a ω t ε i₀ hB) ρ).map
      (fun z => ((z.1.2.1,FineLabel.accept z.1.2.2),z.2)) =
      rationalBornTrialLaw s (rationalLocalGeneratedRun n p q B a ω t ε i₀)
        hy (localPhysicalSuccessSet n) := by
  have he := congrArg (fun μ : CostedLaw (LocalResetLeaf n × Reg (s+1) × Bool) =>
    μ.map (fun z => ((z.1.2.1,z.1.2.2),z.2)))
      (rawLaw_coarse hFine n p q B a ω t ε i₀ s hB ρ)
  simpa only [PMF.map_comp,Function.comp_def] using
    he.trans (old_raw_born n p q B a ω t ε i₀ s hB ρ hy)

/-- Arbitrary-window output/core marginal for the actual decoded native word.
Only the existing normalization theorem is an internal bridge premise here;
the final original-input theorem constructs that proof itself. -/
theorem trial_marginal (hFine : FineLabel.FineLabelSpecification)
    (A Ω T E Z : BinaryRationalInput) (ha : 0 < A.value) (haw : A.value < Ω.value)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (s : ℕ) (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n)
    (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized
      (rationalLocalGeneratedRun n p q B A.value Ω.value T.value E.value i₀ r)) :
    (trial A Ω T E Z n p q i₀ B s
      (instrument n p q B A.value Ω.value T.value E.value i₀ hB) ρ).map
        (fun z => (z.output,z.core)) =
      rationalLocalGeneratedTrial n p q B A.value Ω.value T.value E.value i₀ s hy := by
  let f := fun z : (Reg (s+1) × Bool) × ℕ =>
    let r := (rationalWindowRound s z.1.1).val
    let word := rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r
    (if z.1.2 then ConditionalState (localPhysicalReadData n
      (rationalLocalGeneratedRun n p q B A.value Ω.value T.value E.value i₀ r)) else none,
      (![z.2,0,adjointQueryCount word,adjointGateCount word] : RationalResourceLedger))
  have he := congrArg (fun μ : CostedLaw (Reg (s+1) × Bool) => μ.map f)
    (rawLaw_born hFine n p q B A.value Ω.value T.value E.value i₀ s hB ρ hy)
  have hq (r : ℕ) : forwardCalls (emittedSteps A Ω T E Z n p q i₀ r) +
      backwardCalls (emittedSteps A Ω T E Z n p q i₀ r) =
      adjointQueryCount (rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r) := by
    rw [emittedSteps_eq A Ω T E Z ha haw,forwardCalls_reverse,backwardCalls_reverse,
      ← queryCount_directions]
  have hg (r : ℕ) : adjointGateCount (emittedSteps A Ω T E Z n p q i₀ r) =
      adjointGateCount (rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r) := by
    rw [emittedSteps_eq A Ω T E Z ha haw,gateCount_reverse]
  simpa only [trial,receipt,rationalLocalGeneratedTrial,PMF.map_comp,Function.comp_def,
    f,run_eq A Ω T E Z ha haw,hq,hg] using he

/-- Conditional representatives coincide whenever their actual branch maps
coincide, including the zero-mass fallback to the same incoming density. -/
theorem clockConditional_branch_congr {L K : Type} [Fintype L] [Fintype K] {D : ℕ}
    (I : Instrument L D D) (J : Instrument K D D) (ρ : ClockDensity D)
    (l : L) (k : K) (h : I.branch l = J.branch k) :
    clockConditional I ρ l = clockConditional J ρ k := by
  apply Subtype.ext
  simp only [clockConditional,instrumentProb,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.conditionalState,h]

theorem instrument_success_branch (hFine : FineLabel.FineLabelSpecification)
    (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome)
    (hz : FineLabel.accept z = true) :
    (instrument n p q B a ω t ε i₀ hB r).branch (κ,z) =
      (localInitializedInstrument n p q B a ω t ε i₀ r hB).branch (κ,true) := by
  have hz0 : z = (false,false) := by
    rcases z with ⟨b,c⟩
    cases b <;> cases c <;> simp_all [FineLabel.accept]
  subst z
  apply LinearMap.ext
  intro X
  rw [instrument_branch]
  have ho : localInitializedInstrument n p q B a ω t ε i₀ r hB =
      withReadout n (localInitializedWordMatrix n p q B a ω t ε i₀ r)
        (localInitializedWordMatrix_unitary n p q B a ω t ε i₀ r hB)
        (localPhysicalFlagInstrument n) := rfl
  rw [ho,withReadout_branch]
  have hf := (hFine.2.2 n
    (conjBranch (localInitializedWordMatrix n p q B a ω t ε i₀ r)
      ((wireResetInstrument (localPhysicalQubits n)).branch κ X))).1
  simpa [FineLabel.acceptedInstrument,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,LinearMap.sum_apply,
    Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,FineLabel.accept] using hf

def coarseRaw {n s : ℕ}
    (w : (LocalResetLeaf n × Reg (s+1) × FineLabel.Outcome) × ℕ) :
    (LocalResetLeaf n × Reg (s+1) × Bool) × ℕ :=
  ((w.1.1,w.1.2.1,FineLabel.accept w.1.2.2),w.2)

def coarseReceipt (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n)
    (w : (LocalResetLeaf n × Reg (s+1) × Bool) × ℕ) : LocalInitializedReceipt n :=
  let r := (rationalWindowRound s w.1.2.1).val
  let word := rationalLocalGeneratedWord n p q a ω t ε i₀ r
  let leaf := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) w.1.1
  { output := if w.1.2.2 then ConditionalState
      (localPhysicalReadData n (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) else none
    physical := clockConditional (localInitializedInstrument n p q B a ω t ε i₀ r hB)
      ρ (w.1.1,w.1.2.2)
    core := ![w.2,0,adjointQueryCount word,adjointGateCount word]
    resetLeaf := w.1.1
    initializationGates := leaf.gates + (localPhysicalInitializationFlips n i₀).length
    initializationMeasurements := leaf.measurements
    labelMeasurements := 1 }

private theorem receipt_output_core (A Ω T E Z : BinaryRationalInput)
    (ha : 0 < A.value) (haw : A.value < Ω.value)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (s : ℕ) (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n)
    (w : (LocalResetLeaf n × Reg (s+1) × FineLabel.Outcome) × ℕ) :
    let J := instrument n p q B A.value Ω.value T.value E.value i₀ hB
    let new := receipt A Ω T E Z n p q i₀ B s J ρ w
    let old := coarseReceipt n p q B A.value Ω.value T.value E.value i₀ s hB ρ (coarseRaw w)
    new.output = old.output ∧ new.core = old.core := by
  constructor
  · simp only [receipt,coarseReceipt,coarseRaw,run_eq A Ω T E Z ha haw]
  · simp only [receipt,coarseReceipt,coarseRaw,
      emittedSteps_eq A Ω T E Z ha haw,forwardCalls_reverse,backwardCalls_reverse,
      gateCount_reverse,← queryCount_directions]

private theorem receipt_physical_success (hFine : FineLabel.FineLabelSpecification)
    (A Ω T E Z : BinaryRationalInput)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (s : ℕ) (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : Density n)
    (w : (LocalResetLeaf n × Reg (s+1) × FineLabel.Outcome) × ℕ)
    (hw : FineLabel.accept w.1.2.2 = true) :
    (receipt A Ω T E Z n p q i₀ B s
      (instrument n p q B A.value Ω.value T.value E.value i₀ hB) ρ w).physical =
    (coarseReceipt n p q B A.value Ω.value T.value E.value i₀ s hB ρ (coarseRaw w)).physical := by
  simp only [receipt,coarseReceipt,coarseRaw,hw]
  exact clockConditional_branch_congr _ _ ρ _ _
    (instrument_success_branch hFine n p q B A.value Ω.value T.value E.value i₀ hB
      (rationalWindowRound s w.1.2.1).val w.1.1 w.1.2.2 hw)

private theorem overhead_sum (G m k : ℕ) : G+(m+k)+m+2 = G+2*m+k+2 := by omega

/-- The complete frozen G109 endpoint. No physical or numerical certificate
remains a premise of the original-input consumer. -/
theorem native_initialized_trial : NativeInitializedSpecification := by
  refine ⟨NativeWord.native_word,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B hB hPQ
  dsimp only
  let s := windowBits A Ω T E Z
  let J := instrument n p q B A.value Ω.value T.value E.value i₀ hB
  have hRuns := (rational_local_generated_runs n p q B A.value Ω.value T.value E.value i₀ hB).2.2.2.2
  have hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized
      (rationalLocalGeneratedRun n p q B A.value Ω.value T.value E.value i₀ r) :=
    fun r => (hRuns r).2.2.2.2
  have hFine := FineLabel.fine_label
  refine ⟨windowBits_eq A Ω T E Z,?_,J,hy,?_,?_,?_⟩
  · intro r
    have hg := NativeWord.generated_semantics A Ω T E Z ha haw n p q i₀ r
    dsimp only [NativeWord.GeneratedSemantics] at hg
    have hrec : chronologicalRecords n (emittedBytes A Ω T E Z n p q i₀ r) =
        (NativeWord.expectedOps A Ω T E Z n p q i₀ r).reverse := by
      simp only [chronologicalRecords,decodedRecords,emittedBytes,hg.1]
      rfl
    have hs : emittedSteps A Ω T E Z n p q i₀ r =
        (NativeWord.denote n (NativeWord.expectedOps A Ω T E Z n p q i₀ r)).reverse := by
      simp only [emittedSteps,steps,hrec,NativeWord.denote,List.map_reverse]
    have hd := emitted_directions A Ω T E Z ha haw n p q i₀ r
    refine ⟨hg.1,hrec,hs,?_,hd.1,hd.2,queryCount_directions _,?_,
      run_eq A Ω T E Z ha haw n p q i₀ B r,?_⟩
    · rw [emittedSteps_eq A Ω T E Z ha haw]
      intro U hU
      exact (hRuns r).1 U (List.mem_reverse.mp hU)
    · rw [emittedSteps_eq A Ω T E Z ha haw,gateCount_reverse]
    · intro X
      exact congrArg (fun f : Operator (Dimension n) →ₗ[ℂ] Operator (Dimension n) => f X)
        (emitted_cpFold A Ω T E Z ha haw n p q i₀ B r)
  · intro r κ z
    exact instrument_actual A Ω T E Z ha haw n p q i₀ B hB r κ z
  · intro r κ z X
    rw [run_eq A Ω T E Z ha haw]
    exact instrument_factored n p q B A.value Ω.value T.value E.value i₀ hB r κ z X
  · intro ρ
    have hMarg := trial_marginal hFine A Ω T E Z ha haw n p q i₀ B s hB ρ hy
    obtain ⟨hyOld,_,hOldCore,hOldFail,_,_,hOldSupport⟩ :=
      rational_local_initialized_trial n p q B A.value Ω.value T.value E.value i₀ s hB ρ
        hPQ ha haw he he1 (windowBits_eq A Ω T E Z)
    have hFail : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (trial A Ω T E Z n p q i₀ B s J ρ)
        (fun z => z.output = none) ≤ ENNReal.ofReal (7/8 : ℝ) := by
      have hEq := congrArg (fun μ : PMF (Option (Qatlib.Foundations.PureStateMath.QState (Reg n)) × RationalResourceLedger) =>
        Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event μ (fun z => z.1 = none)) (hMarg.trans hOldCore.symm)
      simp only [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map] at hEq
      exact hEq.trans_le hOldFail
    refine ⟨rawLaw_born hFine n p q B A.value Ω.value T.value E.value i₀ s hB ρ hy,
      hMarg,hFail,rawLaw_point n s J ρ,?_⟩
    intro z hz
    change z ∈ ((rawLaw n s J ρ).map (receipt A Ω T E Z n p q i₀ B s J ρ)).support at hz
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have hCoarse : coarseRaw w ∈
        (localInitializedRawLaw n p q B A.value Ω.value T.value E.value i₀ s hB ρ).support := by
      rw [← rawLaw_coarse hFine n p q B A.value Ω.value T.value E.value i₀ s hB ρ]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w,hw,rfl⟩
    have hOldMem : coarseReceipt n p q B A.value Ω.value T.value E.value i₀ s hB ρ (coarseRaw w) ∈
        (localInitializedTrial n p q B A.value Ω.value T.value E.value i₀ s hB ρ).support := by
      change _ ∈ ((localInitializedRawLaw n p q B A.value Ω.value T.value E.value i₀ s hB ρ).map
        (coarseReceipt n p q B A.value Ω.value T.value E.value i₀ s hB ρ)).support
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨coarseRaw w,hCoarse,rfl⟩
    obtain ⟨_,_,hInit,hMeas,_,hBits,hZero,hQueries,hGates,_,hOutput⟩ := hOldSupport _ hOldMem
    have hEq := receipt_output_core A Ω T E Z ha haw n p q i₀ B s hB ρ w
    let r := (rationalWindowRound s w.1.2.1).val
    have hDir := emitted_directions A Ω T E Z ha haw n p q i₀ r
    have hQ : (receipt A Ω T E Z n p q i₀ B s J ρ w).core 2 ≤ 2*2^s-1 := by
      rw [hEq.2]
      exact hQueries
    have hG : (receipt A Ω T E Z n p q i₀ B s J ρ w).core 3 ≤ 2^s*(38*n+83) := by
      rw [hEq.2]
      exact hGates
    have hI : (receipt A Ω T E Z n p q i₀ B s J ρ w).initializationGates ≤
        localPhysicalQubits n+(2+n) := hInit
    have hM : (receipt A Ω T E Z n p q i₀ B s J ρ w).initializationMeasurements =
        localPhysicalQubits n := hMeas
    refine ⟨rfl,hDir.1,hDir.2,?_,?_,rfl,hQ,hG,rfl,rfl,hI,hM,rfl,?_,?_,?_⟩
    · rw [hEq.2]
      exact hBits
    · rw [hEq.2]
      exact hZero
    · obtain ⟨i,hi⟩ := (hFine.1 n).2.2.1.2 w.1.2.2
      have hl := (hFine.1 n).2.2.2.2.2 1 i
      rw [hi] at hl
      exact ⟨i,hi,hl.2.1,hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2.1⟩
    · change (receipt A Ω T E Z n p q i₀ B s J ρ w).core 3 +
        (receipt A Ω T E Z n p q i₀ B s J ρ w).initializationGates +
        (receipt A Ω T E Z n p q i₀ B s J ρ w).initializationMeasurements + 2 ≤ _
      rw [hM]
      exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hG hI)
        (localPhysicalQubits n)) 2).trans_eq (overhead_sum _ _ _)
    · intro φ hφ
      have hOldOut := hEq.1.symm.trans hφ
      obtain ⟨hn,hphys,herr⟩ := hOutput φ hOldOut
      refine ⟨hn,?_,herr⟩
      have hAcc : FineLabel.accept w.1.2.2 = true := by
        cases heq : FineLabel.accept w.1.2.2
        · simp [receipt,heq] at hφ
        · rfl
      have hp := receipt_physical_success hFine A Ω T E Z n p q i₀ B s hB ρ w hAcc
      change (receipt A Ω T E Z n p q i₀ B s J ρ w).physical.val = _
      rw [hp]
      exact hphys

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
