import QuantumAlgorithmResearch.DenseHistory.PaidAEReference
import QuantumAlgorithmResearch.DenseHistory.PaidAEMeasurement
import QuantumAlgorithmResearch.DenseHistory.PaidAEPrecision
import QuantumAlgorithmResearch.DenseHistory.PauliClockAEStatistics
import Mathlib.Analysis.Real.Pi.Bounds
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Statistics of the actual finite precision-selected AE word, started from its
complete physical zero string.  Only the actual counter wires are measured;
no flag, eigenwire, old work, comparison node, or reflection scratch is
postselected.  The same finite Aword determines the preparation matrix,
zero seed, false-readout event, descriptor lowering, and Frozen reference law.

A single whole-output norm bound of 1/64 gives a 1/32 bound for any entire
set of labels.  No sum of per-label perturbations is used.  The final Pauli
clock consumer evaluates nativeAEDecode on that actual physical label, with
the already fixed signal bias added once to the estimator radius.  It does
not multiply that bias by the AE grid size.

The instruction constructor is precisely PaidAEPrecision.instructions; all
matrix laws below are proved consumers.  Paid finite purification remains
an explicit legal input word.  No fresh median repetition, machine runtime,
or general fixed-alphabet synthesis theorem is asserted here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEPhysicalStatistics

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- No new producer: these are exactly the three finite precision choices. -/
def instructions (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :=
  PaidAEPrecision.instructions h D Aword r

/-- Execute the complete actual finite word, before measuring any coordinate. -/
noncomputable def output (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    QState (Reg (PaidAECommonFrame.physicalWidth h D)) :=
  Run 1 (reflectionCompile ((instructions h D Aword r).map interpret))
    (Ket (ZeroStr (PaidAECommonFrame.physicalWidth h D)))

noncomputable def probability (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (good : Finset (Fin (2^h))) : ℝ :=
  MeasureProb (output h D Aword r) (PaidAEMeasurement.physicalEvent h D good)

noncomputable def logicalOutput (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    QState (PaidAECommonFrame.Logical h D) :=
  ApplyGate (PaidAEProgram.target h D Aword r) (Ket (PaidAEMeasurement.seed h D))

noncomputable def referenceOutput (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    QState (PaidAEReference.Reference h D) :=
  Run (aeControlledGate (2^h) (preparedMark (PaidAEReference.goodEvent r)))
    (countedAECircuit (2^h) (matrix Aword) (ZeroStr D)) (PaidAEReference.initial h D)

theorem output_eq_matrix (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    output h D Aword r=matrix (instructions h D Aword r)*ᵥ
      Ket (ZeroStr (PaidAECommonFrame.physicalWidth h D)) := by
  unfold output
  rw [run_reflectionCompile]
  rfl

theorem resources (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((instructions h D Aword r).map interpret) ∧
      QueryCount (reflectionCompile ((instructions h D Aword r).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions h D Aword r).map interpret))≤
        PaidAEProgram.gateBudget h D Aword :=
  PaidAEPrecision.resources h D Aword r hA

theorem output_normalized (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) : Normalized (output h D Aword r) := by
  rw [output_eq_matrix]
  exact normalized_applyGate
    (reflectionProgramMatrix_unitary _ (resources h D Aword r hA).1) (normalized_ket _)

theorem logicalOutput_normalized (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) : Normalized (logicalOutput h D Aword r) := by
  apply normalized_applyGate _ (normalized_ket _)
  exact PaidAEProgram.targetProgram_unitary h D Aword r hA (PaidAEWordPlan.steps h)

/-- This is the exact Reference bridge, not a supplied sampling law. -/
theorem logicalOutput_reference (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    logicalOutput h D Aword r=
      relabelState (PaidAEReference.reader h D) (referenceOutput h D Aword r) := by
  have hh:=PaidAEReference.target_run_counted h D Aword r (PaidAEReference.initial h D)
  rw [PaidAEReference.initial_reader] at hh
  exact hh

/-- The complete physical residual includes every possibly dirty output bit. -/
theorem output_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    ‖toEuclidean_fromVec (output h D Aword r-
      PaidAECommonFrame.frame h D*ᵥlogicalOutput h D Aword r)‖≤1/64 := by
  have he:=PaidAEProgram.output_error h D Aword r (PaidAEPrecision.kF h)
    (PaidAEPrecision.bPhi h) (PaidAEPrecision.bA h Aword) hA
    (Ket (PaidAEMeasurement.seed h D))
  have hn : ‖toEuclidean_fromVec (Ket (PaidAEMeasurement.seed h D))‖=1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _)
  rw [PaidAEMeasurement.frame_seed_zero,hn,mul_one] at he
  calc
    _ ≤ PaidAEProgram.errorBudget h Aword (PaidAEPrecision.kF h)
        (PaidAEPrecision.bPhi h) (PaidAEPrecision.bA h Aword) := by
      rw [output_eq_matrix]
      exact he
    _ ≤ 1/64 := PaidAEPrecision.errorBudget_le h Aword

/-- One Born estimate for an arbitrary whole event, independently of its size. -/
theorem probability_logical_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) (good : Finset (Fin (2^h))) :
    |probability h D Aword r good-
      MeasureProb (logicalOutput h D Aword r) (PaidAEMeasurement.logicalEvent h D good)|≤1/32 := by
  have he:=PaidAEMeasurement.framed_event_error h D good (output h D Aword r)
    (logicalOutput h D Aword r) (output_normalized h D Aword r hA)
    (logicalOutput_normalized h D Aword r hA) (1/64) (output_error h D Aword r hA)
  have hc : (2:ℝ)*(1/64)=1/32 := by norm_num
  simpa only [probability,hc] using he

noncomputable def referenceEvent (h D : ℕ) (good : Finset (Fin (2^h))) :
    Finset (PaidAEReference.Reference h D) :=
  Finset.univ.filter (fun p => p.1∈good)

theorem referenceEvent_map (h D : ℕ) (good : Finset (Fin (2^h))) :
    (referenceEvent h D good).map (PaidAEReference.reader h D).toEmbedding=
      PaidAEMeasurement.logicalEvent h D good := by
  ext u
  simp only [Finset.mem_map_equiv,referenceEvent,PaidAEMeasurement.logicalEvent,
    Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

/-- Exact finite partition of an event into its marginal labels. This is a
sum identity, with no estimate applied to the individual summands. -/
theorem referenceEvent_marginal (h D : ℕ) (ψ : QState (PaidAEReference.Reference h D))
    (good : Finset (Fin (2^h))) :
    MeasureProb ψ (referenceEvent h D good)=
      ∑ z ∈ good, MeasureProb ψ (Finset.univ.filter (fun p => p.1=z)) := by
  simp only [MeasureProb,referenceEvent,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_ite_eq]

theorem logicalEvent_aeLaw (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) (hM : 2≤2^h)
    (good : Finset (Fin (2^h))) :
    MeasureProb (logicalOutput h D Aword r) (PaidAEMeasurement.logicalEvent h D good)=
      ∑ z ∈ good,
        (aeLaw (2^h) (matrix Aword) (ZeroStr D) (PaidAEReference.goodEvent r)
          (reflectionProgramMatrix_unitary _ hA) hM).prob z := by
  rw [logicalOutput_reference,← referenceEvent_map,measureProb_relabelState,
    referenceEvent_marginal]
  rfl

/-- The actual finite program's complete good-label mass is close to its
same-A, same-seed, same-event Frozen AE law. No abstract sampler is an input. -/
theorem probability_aeLaw_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) (hM : 2≤2^h)
    (good : Finset (Fin (2^h))) :
    |probability h D Aword r good-
      ∑ z ∈ good,
        (aeLaw (2^h) (matrix Aword) (ZeroStr D) (PaidAEReference.goodEvent r)
          (reflectionProgramMatrix_unitary _ hA) hM).prob z|≤1/32 := by
  have he:=probability_logical_error h D Aword r hA good
  rw [logicalEvent_aeLaw h D Aword r hA hM good] at he
  exact he

section PauliClock

abbrev ClockInput := PauliClockAEStatistics.Input

/-- The old Hadamard readout is wire zero inside the entire paid A register;
it is a different coordinate from the newly added AE control flag. -/
def readout (x : ClockInput) : Fin (PauliClockAEStatistics.width x) :=
  ⟨0,by unfold PauliClockAEStatistics.width; omega⟩

theorem clock_goodEvent (x : ClockInput) :
    PaidAEReference.goodEvent (readout x)=PauliClockAEStatistics.goodEvent x := rfl

def clockInstructions (x : ClockInput) (h : ℕ) :=
  instructions h (PauliClockAEStatistics.width x) (PauliClockAEStatistics.Aword x) (readout x)

noncomputable def clockOutput (x : ClockInput) (h : ℕ) :=
  output h (PauliClockAEStatistics.width x) (PauliClockAEStatistics.Aword x) (readout x)

/-- Genuine rational postprocessing of the actual physical counter label. -/
def signedEstimate (x : ClockInput) (h kdec : ℕ)
    (z : Reg (PaidAECommonFrame.physicalWidth h (PauliClockAEStatistics.width x))) : ℚ :=
  PauliClockAEStatistics.signedEstimate (2^h) kdec
    (PaidAEMeasurement.label h (PauliClockAEStatistics.width x) z)

noncomputable def goodLabels (x : ClockInput) (h kdec : ℕ) : Finset (Fin (2^h)) :=
  Finset.univ.filter (fun z =>
    |(PauliClockAEStatistics.signedEstimate (2^h) kdec z:ℝ)-PauliClockAEStatistics.clockSignal x|≤
      PauliClockAEStatistics.radius x (2^h) kdec)

theorem physical_goodLabels (x : ClockInput) (h kdec : ℕ) :
    PaidAEMeasurement.physicalEvent h (PauliClockAEStatistics.width x) (goodLabels x h kdec)=
      Finset.univ.filter (fun z => |(signedEstimate x h kdec z:ℝ)-
        PauliClockAEStatistics.clockSignal x|≤PauliClockAEStatistics.radius x (2^h) kdec) := by
  ext z
  simp [PaidAEMeasurement.physicalEvent,goodLabels,signedEstimate]

theorem two_le_counter (h : ℕ) (hh : 1≤h) : 2≤2^h := by
  have hp : 0<2^(h-1) := by positivity
  have hs : h=(h-1)+1 := by omega
  rw [hs,pow_succ]
  omega

theorem clock_reference_law (x : ClockInput)
    (hP : reflectionLegal (x.Pprep.map interpret)) (h : ℕ) (hM : 2≤2^h) :
    aeLaw (2^h) (matrix (PauliClockAEStatistics.Aword x))
      (ZeroStr (PauliClockAEStatistics.width x)) (PaidAEReference.goodEvent (readout x))
      (reflectionProgramMatrix_unitary _ (PauliClockAEStatistics.Aword_legal x hP)) hM=
        PauliClockAEStatistics.labelLaw x hP (2^h) hM := by
  simp only [clock_goodEvent,PauliClockAEStatistics.labelLaw,PauliClockAEStatistics.matrixA]

/-- Actual native AE output, actual counter readout and actual rational decoder.
The radius is exactly 2*BHMT radius + 2*decoder tolerance + signalBias.
The fixed signal bias occurs once, independently of the grid size 2^h. -/
theorem signed_clockSignal_success (x : ClockInput)
    (hP : reflectionLegal (x.Pprep.map interpret)) (h kdec : ℕ) (hh : 1≤h) :
    MeasureProb (clockOutput x h)
      (Finset.univ.filter (fun z => |(signedEstimate x h kdec z:ℝ)-
        PauliClockAEStatistics.clockSignal x|≤PauliClockAEStatistics.radius x (2^h) kdec))≥
      8/Real.pi^2-1/32 := by
  have hM:=two_le_counter h hh
  have he:=probability_aeLaw_error h (PauliClockAEStatistics.width x)
    (PauliClockAEStatistics.Aword x) (readout x) (PauliClockAEStatistics.Aword_legal x hP)
    hM (goodLabels x h kdec)
  rw [clock_reference_law x hP h hM] at he
  have hs:=PauliClockAEStatistics.signed_clockSignal_success x hP (2^h) kdec hM
  change (∑ z ∈ goodLabels x h kdec,
    (PauliClockAEStatistics.labelLaw x hP (2^h) hM).prob z)≥8/Real.pi^2 at hs
  have hl : -((1:ℝ)/32)≤probability h (PauliClockAEStatistics.width x)
      (PauliClockAEStatistics.Aword x) (readout x) (goodLabels x h kdec)-
    ∑ z ∈ goodLabels x h kdec,
      (PauliClockAEStatistics.labelLaw x hP (2^h) hM).prob z := (abs_le.mp he).1
  have hout : probability h (PauliClockAEStatistics.width x)
      (PauliClockAEStatistics.Aword x) (readout x) (goodLabels x h kdec)≥8/Real.pi^2-1/32 := by
    linarith
  simpa only [probability,physical_goodLabels,clockOutput] using hout

/-- A convenient constant-success lower bound, without changing the radius. -/
theorem success_constant : (3:ℝ)/4≤8/Real.pi^2-1/32 := by
  have hp : 0<Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have hu' : Real.pi≤(16:ℝ)/5 :=
    Real.pi_lt_d2.le.trans (by norm_num)
  have hu : Real.pi^2≤256/25 := by
    nlinarith [mul_self_le_mul_self Real.pi_pos.le hu']
  have hf : (25:ℝ)/32≤8/Real.pi^2 := by
    apply (le_div_iff₀ hp).mpr
    nlinarith
  linarith

theorem signed_clockSignal_three_quarters (x : ClockInput)
    (hP : reflectionLegal (x.Pprep.map interpret)) (h kdec : ℕ) (hh : 1≤h) :
    MeasureProb (clockOutput x h)
      (Finset.univ.filter (fun z => |(signedEstimate x h kdec z:ℝ)-
        PauliClockAEStatistics.clockSignal x|≤PauliClockAEStatistics.radius x (2^h) kdec))≥
      3/4 :=
  success_constant.trans (signed_clockSignal_success x hP h kdec hh)

theorem clockOutput_normalized (x : ClockInput) (h : ℕ)
    (hP : reflectionLegal (x.Pprep.map interpret)) : Normalized (clockOutput x h) :=
  output_normalized h (PauliClockAEStatistics.width x) (PauliClockAEStatistics.Aword x)
    (readout x) (PauliClockAEStatistics.Aword_legal x hP)

theorem clock_resources (x : ClockInput) (h : ℕ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    reflectionLegal ((clockInstructions x h).map interpret) ∧
      QueryCount (reflectionCompile ((clockInstructions x h).map interpret))=0 ∧
      GateCount (reflectionCompile ((clockInstructions x h).map interpret))≤
        PaidAEProgram.gateBudget h (PauliClockAEStatistics.width x) (PauliClockAEStatistics.Aword x) :=
  resources h (PauliClockAEStatistics.width x) (PauliClockAEStatistics.Aword x)
    (readout x) (PauliClockAEStatistics.Aword_legal x hP)

end PauliClock

end QuantumAlgorithmResearch.DenseHistory.PaidAEPhysicalStatistics
