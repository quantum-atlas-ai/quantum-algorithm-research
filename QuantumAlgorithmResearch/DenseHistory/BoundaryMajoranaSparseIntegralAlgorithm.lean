import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAccuracy
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayAE
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegralAlgorithm
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Total original-input sparse-action integral estimator. The only array passed
to the array-AE backend is the actual SparseData.tailInput, shared as a finite
value. The target is the original full-H/Y0 integral of the same paid Pprep
marginal. It does not depend on either a dense or a sparse approximation.

Zero chains and zero time emit literal width-zero empty programs with their
actual rational constant output. The nontrivial branch uses the finite
array-AE trial and actual fresh-confidence backend. No density, ODE accuracy,
center-error, iid, reset or success law enters the constructor or final
original-input endpoint. Preparation, inverses, controls and the entire
purifier/zero-seed-reflection register remain in the actual backend budget.
There is no zero-normalization shortcut, free source, fixed-alphabet synthesis
or CPU/bit-runtime claim.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseIntegralAlgorithm

open Matrix TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n)
open PauliClockSignalExpectation
open scoped Classical Matrix.Norms.L2Operator

abbrev Program := PaidFiniteFreshMedian.Trial

def constantProgram (q : ℚ) : Program := ⟨0,[],fun _ => q⟩

/-- Same sparse array, same actual Pprep, no dense data-path instantiation. -/
def positiveTrial {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) : Program :=
  let y := BoundaryMajoranaSparseData.tailInput x T eps
  BoundaryMajoranaArrayAE.trial y eps hn Pprep

def freshProgram {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : Program :=
  let y := BoundaryMajoranaSparseData.tailInput x T eps
  let q := BoundaryMajoranaArrayAE.trial y eps hn Pprep
  PaidFiniteFreshMedian.confidence q eta

/-- The two finite branch checks precede sparse ODE/normalization/AE work. -/
def program {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : Program :=
  if hn : 0 < n x then
    if T=0 then constantProgram 0 else freshProgram x T eps hn Pprep eta
  else constantProgram T

def width {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : ℕ :=
  (program x T eps Pprep eta).width

def instructions {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    List (Instruction (width x T eps Pprep eta)) := (program x T eps Pprep eta).word

def estimate {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    Reg (width x T eps Pprep eta) → ℚ := (program x T eps Pprep eta).decode

noncomputable def output {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    QState (Reg (width x T eps Pprep eta)) :=
  PaidFiniteFreshMedian.execute (program x T eps Pprep eta)

/-- The original target density is from this exact paid Pprep. This helper
discharges the array-AE center premise internally using the ACTUAL sparse
array error; it does not borrow the dense ODE array or its normalization. -/
theorem array_original_error {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    |BoundaryMajoranaPreparedReadout.targetMean
        (BoundaryMajoranaSparseData.tailInput x T eps) Pprep-
      BoundaryMajoranaOriginalReadout.targetMean x T Pprep| ≤ (eps : ℝ)/16 := by
  let A := BoundaryMajoranaLinear.observable (BoundaryMajoranaArrayNorm.arrayCoefficients
    (BoundaryMajoranaSparseData.tailInput x T eps))
  let K := BoundaryMajoranaOriginalReadout.originalIntegral x T
  have hr := FilteredEvolution.density_readout_error A K (rhoPrep Pprep)
    (rhoPrep_positive Pprep) (rhoPrep_trace Pprep hP)
  rw [Matrix.trace_mul_comm A (rhoPrep Pprep),Matrix.trace_mul_comm K (rhoPrep Pprep)] at hr
  have he : ‖A-K‖ ≤ (eps : ℝ)/16 :=
    BoundaryMajoranaSparseAccuracy.observable_integral_error x T eps heps hn
  exact hr.trans he

theorem program_of_pos {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : 0 < n x) :
    program x T eps Pprep eta=
      if T=0 then constantProgram 0 else freshProgram x T eps hn Pprep eta := dif_pos hn

theorem program_of_nonpos {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : ¬0 < n x) :
    program x T eps Pprep eta=constantProgram T := dif_neg hn

theorem program_of_pos_nonzero {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : 0 < n x) (ht : T ≠ 0) :
    program x T eps Pprep eta=freshProgram x T eps hn Pprep eta := by
  rw [program_of_pos x T eps Pprep eta hn,if_neg ht]

theorem program_of_zero_chain {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : n x=0) :
    program x T eps Pprep eta=constantProgram T :=
  program_of_nonpos x T eps Pprep eta (by rw [hn]; omega)

theorem program_of_zero_time {e : ℕ} (x : Input) (eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    program x 0 eps Pprep eta=constantProgram 0 := by
  by_cases hn : 0 < n x
  · rw [program_of_pos x 0 eps Pprep eta hn,if_pos rfl]
  · exact program_of_nonpos x 0 eps Pprep eta hn

theorem positiveTrial_legal {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((positiveTrial x T eps hn Pprep).word.map interpret) :=
  BoundaryMajoranaArrayAE.trial_legal (BoundaryMajoranaSparseData.tailInput x T eps)
    eps hn Pprep hP

/-- Actual single-trial good probability with its original target internally
established. The local center-error premise is absent from this consumer. -/
theorem positiveTrial_success {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    (3 : ℝ)/4 ≤ MeasureProb (PaidFiniteFreshMedian.execute (positiveTrial x T eps hn Pprep))
      (Finset.univ.filter (fun z => |((positiveTrial x T eps hn Pprep).decode z : ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep| ≤ 7*(eps : ℝ)/16)) :=
  BoundaryMajoranaArrayAE.single_success_to_center
    (BoundaryMajoranaSparseData.tailInput x T eps) eps heps hn Pprep hP
    (BoundaryMajoranaOriginalReadout.targetMean x T Pprep)
    (array_original_error x T eps heps hn Pprep hP)

private def packetLegal (p : Program) : Prop := reflectionLegal (p.word.map interpret)
private def packetLength (p : Program) : ℕ := p.word.length

private theorem constant_legal (q : ℚ) : packetLegal (constantProgram q) := by
  intro g hg
  cases hg

private theorem fresh_legal {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    packetLegal (freshProgram x T eps hn Pprep eta) :=
  (PaidFiniteFreshMedian.confidence_resources (positiveTrial x T eps hn Pprep)
    (positiveTrial_legal x T eps hn Pprep hP) eta).1

theorem program_legal {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((program x T eps Pprep eta).word.map interpret) := by
  change packetLegal (program x T eps Pprep eta)
  by_cases hn : 0 < n x
  · by_cases ht : T=0
    · rw [program_of_pos x T eps Pprep eta hn,if_pos ht]
      exact constant_legal 0
    · rw [program_of_pos_nonzero x T eps Pprep eta hn ht]
      exact fresh_legal x T eps hn Pprep eta hP
  · rw [program_of_nonpos x T eps Pprep eta hn]
    exact constant_legal T

theorem instructions_legal {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x T eps Pprep eta).map interpret) :=
  program_legal x T eps Pprep eta hP

theorem output_execution {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    output x T eps Pprep eta = Run 1
      (reflectionCompile ((instructions x T eps Pprep eta).map interpret))
      (Ket (ZeroStr (width x T eps Pprep eta))) := rfl

theorem output_normalized {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    Normalized (output x T eps Pprep eta) :=
  PaidFiniteFreshMedian.execute_normalized _ (program_legal x T eps Pprep eta hP)

/-- A real-radius wrapper keeps branch rewriting on the whole dependent
packet. Its Born event is the full physical output event, with no postselection. -/
noncomputable def failureProbability (p : Program) (radius target : ℝ) : ℝ :=
  MeasureProb (PaidFiniteFreshMedian.execute p)
    (Finset.univ.filter (fun z => radius < |(p.decode z : ℝ)-target|))

private theorem failureProbability_mono_radius (p : Program) (target R S : ℝ)
    (hRS : R ≤ S) : failureProbability p S target ≤ failureProbability p R target := by
  apply measureProb_mono
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_lt hRS (Finset.mem_filter.mp hz).2⟩

private theorem constant_failure (q eps : ℚ) (heps : 0 < eps) :
    failureProbability (constantProgram q) (eps : ℝ) (q : ℝ)=0 := by
  have hp : ¬(eps : ℝ) < 0 := not_lt_of_ge (by exact_mod_cast heps.le)
  simp [failureProbability,constantProgram,hp,MeasureProb]

private theorem fresh_failure {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) (Pprep : List (Instruction (n x+e)))
    (eta : ℚ) (heta : 0 < eta) (hP : reflectionLegal (Pprep.map interpret)) :
    failureProbability (freshProgram x T eps hn Pprep eta) (eps : ℝ)
      (BoundaryMajoranaOriginalReadout.targetMean x T Pprep) ≤ (eta : ℝ) := by
  let q := positiveTrial x T eps hn Pprep
  let mu := BoundaryMajoranaOriginalReadout.targetMean x T Pprep
  have hepsR : (0 : ℝ) < eps := by exact_mod_cast heps
  have hR : (0 : ℝ) ≤ 7*(eps : ℝ)/16 := by positivity
  have hg : (3 : ℝ)/4 ≤ MeasureProb (PaidFiniteFreshMedian.execute q)
      (Finset.univ.filter (fun z => |(q.decode z : ℝ)-mu| ≤ 7*(eps : ℝ)/16)) :=
    positiveTrial_success x T eps heps hn Pprep hP
  have hf : failureProbability (PaidFiniteFreshMedian.confidence q eta)
      (7*(eps : ℝ)/16) mu ≤ (eta : ℝ) :=
    PaidFiniteFreshMedian.confidence_failure_of_single_good q
      (positiveTrial_legal x T eps hn Pprep hP) mu (7*(eps : ℝ)/16) hR hg eta heta
  have hRle : 7*(eps : ℝ)/16 ≤ (eps : ℝ) := by
    linarith
  exact (failureProbability_mono_radius (PaidFiniteFreshMedian.confidence q eta)
    mu _ _ hRle).trans hf

/-- Total original full-H/Y0 failure guarantee. Its only premises are the
actual finite Pprep legality and positive requested error/confidence. -/
theorem failureProbability_le {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (heta : 0 < eta)
    (hP : reflectionLegal (Pprep.map interpret)) :
    failureProbability (program x T eps Pprep eta) (eps : ℝ)
      (BoundaryMajoranaOriginalReadout.targetMean x T Pprep) ≤ (eta : ℝ) := by
  have hetaR : (0 : ℝ) ≤ eta := by exact_mod_cast heta.le
  by_cases hn : 0 < n x
  · by_cases ht : T=0
    · subst T
      rw [program_of_zero_time,BoundaryMajoranaIntegralAlgorithm.targetMean_zero_time]
      simpa only [Rat.cast_zero] using (constant_failure 0 eps heps).le.trans hetaR
    · rw [program_of_pos_nonzero x T eps Pprep eta hn ht]
      exact fresh_failure x T eps heps hn Pprep eta heta hP
  · rw [program_of_nonpos x T eps Pprep eta hn,
      BoundaryMajoranaIntegralAlgorithm.targetMean_zero_chain x T Pprep hP
        (Nat.eq_zero_of_not_pos hn)]
    exact (constant_failure T eps heps).le.trans hetaR

theorem original_integral_failure {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (heta : 0 < eta)
    (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (output x T eps Pprep eta)
      (Finset.univ.filter (fun z => (eps : ℝ) < |(estimate x T eps Pprep eta z : ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|)) ≤ (eta : ℝ) :=
  failureProbability_le x T eps heps Pprep eta heta hP

/-- Exact literal tag fee; actual constant branches execute no preparation. -/
def tagFee {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : ℕ :=
  if hn : 0 < n x then
    if T=0 then 0 else (2*PaidFiniteFreshMedian.confidenceRounds eta+1)*
      (positiveTrial x T eps hn Pprep).word.length
  else 0

/-- Actual array-AE budget repeated by the actual fresh count. The backend
includes every A/Aadjoint/control occurrence and ZeroReflection.cost(n+e).
In particular e may contain the unobserved remainder of an original chain. -/
def fullBudget {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : ℕ :=
  if hn : 0 < n x then
    if T=0 then 0 else (2*PaidFiniteFreshMedian.confidenceRounds eta+1)*
      BoundaryMajoranaArrayAE.gateBudget
        (BoundaryMajoranaSparseData.tailInput x T eps) eps hn Pprep
  else 0

/-- Concrete positive-branch fee, retaining all repetitions of Pprep and
the reflection on the ENTIRE n+e old register, not just the observed cut. -/
theorem fullBudget_of_pos_nonzero {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : 0 < n x) (ht : T ≠ 0) :
    let y := BoundaryMajoranaSparseData.tailInput x T eps
    let h := BoundaryMajoranaArrayAE.gridBits y eps
    fullBudget x T eps Pprep eta=(2*PaidFiniteFreshMedian.confidenceRounds eta+1)*
      ((Pprep.length+(14*n x-2))+(2^h-1)*
        (62*(Pprep.length+(14*n x-2))+31*TaylorZeroReflection.cost (n x+e)+5+
          2*(600*h+301))+2*PaidNumericalQFT.gateBudget (localQFT h)) := by
  simpa only [fullBudget,dif_pos hn,if_neg ht] using
    congrArg (fun b : ℕ => (2*PaidFiniteFreshMedian.confidenceRounds eta+1)*b)
      (BoundaryMajoranaArrayAE.gateBudget_expand
        (BoundaryMajoranaSparseData.tailInput x T eps) eps hn Pprep)

theorem width_eq {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    width x T eps Pprep eta = if 0 < n x then if T=0 then 0 else
      (2*PaidFiniteFreshMedian.confidenceRounds eta+1)*
        BoundaryMajoranaArrayAE.physicalWidth (BoundaryMajoranaSparseData.tailInput x T eps) e eps
      else 0 := by
  by_cases hn : 0 < n x
  · by_cases ht : T=0
    · simp only [width,program,dif_pos hn,if_pos hn,if_pos ht,constantProgram]
    · simp only [width,program,dif_pos hn,if_pos hn,if_neg ht,freshProgram,
        PaidFiniteFreshMedian.confidence,PaidFiniteFreshMedian.fresh,
        BoundaryMajoranaArrayAE.trial]
  · simp only [width,program,dif_neg hn,if_neg hn,constantProgram]

theorem instructions_length {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    (instructions x T eps Pprep eta).length=tagFee x T eps Pprep eta := by
  change packetLength (program x T eps Pprep eta)=tagFee x T eps Pprep eta
  by_cases hn : 0 < n x
  · by_cases ht : T=0
    · rw [program_of_pos x T eps Pprep eta hn,if_pos ht]
      simp only [packetLength,constantProgram,tagFee,dif_pos hn,if_pos ht,List.length_nil]
    · have hh := (PaidFiniteFreshMedian.confidence_resources (positiveTrial x T eps hn Pprep)
        (positiveTrial_legal x T eps hn Pprep hP) eta).2.2.1
      rw [program_of_pos_nonzero x T eps Pprep eta hn ht]
      simpa only [packetLength,freshProgram,positiveTrial,tagFee,dif_pos hn,if_neg ht] using hh
  · rw [program_of_nonpos x T eps Pprep eta hn]
    simp only [packetLength,constantProgram,tagFee,dif_neg hn,List.length_nil]

theorem tagFee_le_fullBudget {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    tagFee x T eps Pprep eta ≤ fullBudget x T eps Pprep eta := by
  by_cases hn : 0 < n x
  · by_cases ht : T=0
    · simp only [tagFee,fullBudget,dif_pos hn,if_pos ht,le_refl]
    · simp only [tagFee,fullBudget,dif_pos hn,if_neg ht]
      exact Nat.mul_le_mul_left _ (BoundaryMajoranaArrayAE.word_length_le
        (BoundaryMajoranaSparseData.tailInput x T eps) eps hn Pprep hP)
  · simp only [tagFee,fullBudget,dif_neg hn,le_refl]

theorem resources {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x T eps Pprep eta).map interpret) ∧
      (instructions x T eps Pprep eta).length=tagFee x T eps Pprep eta ∧
      QueryCount (reflectionCompile ((instructions x T eps Pprep eta).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x T eps Pprep eta).map interpret))=
        tagFee x T eps Pprep eta ∧
      GateCount (reflectionCompile ((instructions x T eps Pprep eta).map interpret)) ≤
        fullBudget x T eps Pprep eta := by
  have hl := instructions_length x T eps Pprep eta hP
  have hg : GateCount (reflectionCompile ((instructions x T eps Pprep eta).map interpret))=
      tagFee x T eps Pprep eta := by
    rw [gateCount_reflectionCompile,List.length_map,hl]
  exact ⟨instructions_legal x T eps Pprep eta hP,hl,queryCount_reflectionCompile _,hg,
    hg.le.trans (tagFee_le_fullBudget x T eps Pprep eta hP)⟩

theorem inverse_resources {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions x T eps Pprep eta)).map interpret) ∧
      (wordAdjoint (instructions x T eps Pprep eta)).length=tagFee x T eps Pprep eta ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions x T eps Pprep eta)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x T eps Pprep eta)).map interpret))=
        tagFee x T eps Pprep eta ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x T eps Pprep eta)).map interpret)) ≤
        fullBudget x T eps Pprep eta := by
  have hl := (wordAdjoint_length (instructions x T eps Pprep eta)).trans
    (instructions_length x T eps Pprep eta hP)
  have hg : GateCount (reflectionCompile ((wordAdjoint (instructions x T eps Pprep eta)).map interpret))=
      tagFee x T eps Pprep eta := by
    rw [gateCount_reflectionCompile,List.length_map,hl]
  refine ⟨?_,hl,queryCount_reflectionCompile _,hg,
    hg.le.trans (tagFee_le_fullBudget x T eps Pprep eta hP)⟩
  rw [interpret_wordAdjoint]
  exact reflectionAdjoint_legal _ (instructions_legal x T eps Pprep eta hP)

theorem inverse_matrix {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (wordAdjoint (instructions x T eps Pprep eta))=(matrix (instructions x T eps Pprep eta))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal x T eps Pprep eta hP)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseIntegralAlgorithm
