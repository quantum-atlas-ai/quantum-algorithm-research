import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAEStatistics
import QuantumAlgorithmResearch.DenseHistory.PaidFreshWordProduct
import QuantumAlgorithmResearch.DenseHistory.PaidAEMedian
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.LayeredMean
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
Fresh disjoint physical executions of the same actual Majorana native AE
word, followed by the native rational median of its actual scaled decoder.
The one-trial law is the full-register Born law of that word from zero.
The joint product law follows from the actual Fresh word and full zero seed;
neither independence nor a success/sampling law is supplied by a caller.

The original-integral center and 7eps/16 radius are unchanged. In particular
the systematic bias and native single-run perturbation are already included
in the actual one-trial success bound and are not added again per copy.
Every fresh block includes the complete data/purifier and AE work registers,
with every paid preparation/control/inverse occurrence charged. No reset,
unknown-state copying, zero-spin bypass, fixed-alphabet or CPU theorem is
asserted. The positive-spin endpoints require an actual original data wire.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFreshMedian

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n)
open scoped Classical BigOperators Matrix.Norms.L2Operator

def singleWidth (x : Input) (e : ℕ) (T eps : ℚ) : ℕ :=
  BoundaryMajoranaAEStatistics.physicalWidth x e T eps

def word {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : List (Instruction (singleWidth x e T eps)) :=
  BoundaryMajoranaAEStatistics.instructions x T eps hn Pprep

def copies (r : ℕ) : ℕ := 2*r+1

def width (x : Input) (e : ℕ) (T eps : ℚ) (r : ℕ) : ℕ :=
  copies r*singleWidth x e T eps

def instructions {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) :
    List (Instruction (width x e T eps r)) :=
  PaidFreshWordProduct.instructions (copies r) (word x T eps hn Pprep)

noncomputable def output {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) : QState (Reg (width x e T eps r)) :=
  PaidFreshWordProduct.output (copies r) (word x T eps hn Pprep)

def blockRead (x : Input) (e : ℕ) (T eps : ℚ) (r : ℕ)
    (z : Reg (width x e T eps r)) (j : Fin (2*r+1)) : Reg (singleWidth x e T eps) :=
  PaidFreshWordProduct.blockEquiv (copies r) (singleWidth x e T eps) z j

def trial (x : Input) (e : ℕ) (T eps : ℚ) (z : Reg (singleWidth x e T eps)) : ℚ :=
  BoundaryMajoranaAEStatistics.estimate x e T eps z

def tupleEstimate (x : Input) (e : ℕ) (T eps : ℚ) (r : ℕ)
    (ω : Fin (2*r+1) → Reg (singleWidth x e T eps)) : ℚ :=
  nativeRationalMedian r (fun j => trial x e T eps (ω j))

/-- Executable rational postprocessing of one complete measured bitstring. -/
def estimate (x : Input) (e : ℕ) (T eps : ℚ) (r : ℕ)
    (z : Reg (width x e T eps r)) : ℚ :=
  nativeRationalMedian r (fun j => trial x e T eps (blockRead x e T eps r z j))

noncomputable def center {e : ℕ} (x : Input) (T : ℚ)
    (Pprep : List (Instruction (n x+e))) : ℝ :=
  BoundaryMajoranaOriginalReadout.targetMean x T Pprep

noncomputable def radius (eps : ℚ) : ℝ := 7*(eps:ℝ)/16

theorem radius_nonneg (eps : ℚ) (heps : 0<eps) : 0≤radius eps := by
  have hp : (0:ℝ)<eps := by exact_mod_cast heps
  unfold radius
  positivity

theorem word_legal {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((word x T eps hn Pprep).map interpret) :=
  (BoundaryMajoranaAEStatistics.resources x T eps hn Pprep hP).1

theorem singleOutput_eq {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) :
    PaidFreshWordProduct.singleOutput (word x T eps hn Pprep)=
      BoundaryMajoranaAEStatistics.output x T eps hn Pprep := rfl

/-- This distribution is defined by the actual complete physical trial. -/
noncomputable def oneLaw {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    FinDist (Reg (singleWidth x e T eps)) where
  prob z := BornProb (PaidFreshWordProduct.singleOutput (word x T eps hn Pprep)) z
  nonneg z := bornProb_nonneg _ z
  sum_one := bornProb_sum_eq_one
    (PaidFreshWordProduct.singleOutput_normalized (word x T eps hn Pprep)
      (word_legal x T eps hn Pprep hP))

theorem oneLaw_mass {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret))
    (E : Reg (singleWidth x e T eps) → Prop) :
    Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw x T eps hn Pprep hP) E=
      MeasureProb (BoundaryMajoranaAEStatistics.output x T eps hn Pprep) (Finset.univ.filter E) := by
  rw [← singleOutput_eq x T eps hn Pprep]
  rfl

theorem single_good {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0<eps) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    (3:ℝ)/4≤Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw x T eps hn Pprep hP)
      (fun z => |(trial x e T eps z:ℝ)-center x T Pprep|≤radius eps) := by
  rw [oneLaw_mass]
  simpa only [trial,center,radius,singleWidth] using
    BoundaryMajoranaAEStatistics.success_three_quarters x T eps heps hn Pprep hP

theorem single_bad {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0<eps) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw x T eps hn Pprep hP)
      (fun z => radius eps < |(trial x e T eps z:ℝ)-center x T Pprep|)≤1/4 := by
  have hg := single_good x T eps heps hn Pprep hP
  have hc := Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass_complement (oneLaw x T eps hn Pprep hP)
    (fun z => |(trial x e T eps z:ℝ)-center x T Pprep|≤radius eps)
  simp only [not_le] at hc
  linarith

noncomputable def tupleFailure {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) :
    Finset (Fin (2*r+1) → Reg (singleWidth x e T eps)) :=
  Finset.univ.filter (fun ω => radius eps < |(tupleEstimate x e T eps r ω:ℝ)-center x T Pprep|)

noncomputable def failureEvent {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) : Finset (Reg (width x e T eps r)) :=
  Finset.univ.filter (fun z => radius eps < |(estimate x e T eps r z:ℝ)-center x T Pprep|)

theorem tupleFailure_eq_sorted {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) :
    tupleFailure x T eps Pprep r=Finset.univ.filter
      (fun ω : Fin (2*r+1) → Reg (singleWidth x e T eps) => radius eps<
        |sortedBlockMedian r (fun j => (trial x e T eps (ω j):ℝ))-center x T Pprep|) := by
  ext ω
  simp only [tupleFailure,Finset.mem_filter,Finset.mem_univ,true_and,
    tupleEstimate,nativeRationalMedian_cast]

theorem failureEvent_eq {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) :
    PaidFreshWordProduct.event (copies r) (singleWidth x e T eps)
      (tupleFailure x T eps Pprep r)=failureEvent x T eps Pprep r := by
  ext z
  rw [PaidFreshWordProduct.mem_event]
  constructor
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩

/-- Entire physical tuple-event law from the actual disjoint words. This
is the proof of the product law, rather than an iid caller premise. -/
theorem failure_probability_eq_product {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (output x T eps hn Pprep r) (failureEvent x T eps Pprep r)=
      (oneLaw x T eps hn Pprep hP).probEvent
        (fun ω : Fin (2*r+1) → Reg (singleWidth x e T eps) => radius eps<
          |sortedBlockMedian r (fun j => (trial x e T eps (ω j):ℝ))-center x T Pprep|) := by
  unfold output
  rw [← failureEvent_eq x T eps Pprep r]
  erw [PaidFreshWordProduct.output_event (N:=singleWidth x e T eps)
    (copies r) (word x T eps hn Pprep) (word_legal x T eps hn Pprep hP)
    (tupleFailure x T eps Pprep r)]
  rw [tupleFailure_eq_sorted]
  rfl

theorem median_failure {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0<eps) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (output x T eps hn Pprep r) (failureEvent x T eps Pprep r)≤(8/9:ℝ)^r := by
  rw [failure_probability_eq_product x T eps hn Pprep r hP]
  apply Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.sorted_median_failure (oneLaw x T eps hn Pprep hP)
    (fun z => (trial x e T eps z:ℝ)) r (center x T Pprep) (radius eps) (radius_nonneg eps heps)
  exact (single_bad x T eps heps hn Pprep hP).trans (by norm_num)

/-- The same median at the requested eps; the tighter radius is unchanged
in the underlying single-trial theorem. -/
theorem median_original_integral_failure {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e))) (r : ℕ)
    (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (output x T eps hn Pprep r)
      (Finset.univ.filter (fun z => (eps:ℝ) < |(estimate x e T eps r z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|))≤(8/9:ℝ)^r := by
  have hp : (0:ℝ)<eps := by exact_mod_cast heps
  have hr : radius eps≤(eps:ℝ) := by unfold radius; linarith
  have hsub : Finset.univ.filter (fun z : Reg (width x e T eps r) =>
      (eps:ℝ) < |(estimate x e T eps r z:ℝ)-BoundaryMajoranaOriginalReadout.targetMean x T Pprep|) ⊆
      failureEvent x T eps Pprep r := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.trans_lt (Finset.mem_filter.mp hz).2⟩
  exact (measureProb_mono (output x T eps hn Pprep r) hsub).trans
    (median_failure x T eps heps hn Pprep r hP)

theorem output_execution {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) :
    output x T eps hn Pprep r=
      Run 1 (reflectionCompile ((instructions x T eps hn Pprep r).map interpret))
        (Ket (ZeroStr (width x e T eps r))) := rfl

theorem output_normalized {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) (hP : reflectionLegal (Pprep.map interpret)) :
    Normalized (output x T eps hn Pprep r) :=
  PaidFreshWordProduct.output_normalized (copies r) (word x T eps hn Pprep)
    (word_legal x T eps hn Pprep hP)

theorem word_length_le {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    (word x T eps hn Pprep).length≤PaidAEProgram.gateBudget
      (BoundaryMajoranaAEStatistics.gridBits x T eps) (n x+e)
      (BoundaryMajoranaAEStatistics.Aword x T eps hn Pprep) := by
  have hh := (BoundaryMajoranaAEStatistics.resources x T eps hn Pprep hP).2.2
  simpa only [gateCount_reflectionCompile,List.length_map,word] using hh

theorem exact_counts {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) (hP : reflectionLegal (Pprep.map interpret)) :
    width x e T eps r=(2*r+1)*singleWidth x e T eps ∧
      (instructions x T eps hn Pprep r).length=(2*r+1)*(word x T eps hn Pprep).length ∧
      QueryCount (reflectionCompile ((instructions x T eps hn Pprep r).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x T eps hn Pprep r).map interpret))=
        (2*r+1)*(word x T eps hn Pprep).length := by
  have hf := PaidFreshWordProduct.instructions_resources (copies r) (word x T eps hn Pprep)
    (word_legal x T eps hn Pprep hP)
  exact ⟨rfl,hf.2.1,hf.2.2.1,hf.2.2.2⟩

/-- Exact physical width and emitted list length, with every full paid
single-trial budget multiplied by the actual fresh-copy count. -/
theorem resources {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x T eps hn Pprep r).map interpret) ∧
      (instructions x T eps hn Pprep r).length=(2*r+1)*(word x T eps hn Pprep).length ∧
      QueryCount (reflectionCompile ((instructions x T eps hn Pprep r).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x T eps hn Pprep r).map interpret))≤
        (2*r+1)*PaidAEProgram.gateBudget (BoundaryMajoranaAEStatistics.gridBits x T eps) (n x+e)
          (BoundaryMajoranaAEStatistics.Aword x T eps hn Pprep) := by
  have hf := PaidFreshWordProduct.instructions_resources (copies r) (word x T eps hn Pprep)
    (word_legal x T eps hn Pprep hP)
  refine ⟨hf.1,hf.2.1,hf.2.2.1,?_⟩
  calc
    _ = (2*r+1)*(word x T eps hn Pprep).length := hf.2.2.2
    _ ≤ _ := Nat.mul_le_mul_left (2*r+1) (word_length_le x T eps hn Pprep hP)

theorem inverse_resources {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions x T eps hn Pprep r)).map interpret) ∧
      (wordAdjoint (instructions x T eps hn Pprep r)).length=(instructions x T eps hn Pprep r).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions x T eps hn Pprep r)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x T eps hn Pprep r)).map interpret))≤
        (2*r+1)*PaidAEProgram.gateBudget (BoundaryMajoranaAEStatistics.gridBits x T eps) (n x+e)
          (BoundaryMajoranaAEStatistics.Aword x T eps hn Pprep) := by
  have hf := resources x T eps hn Pprep r hP
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ hf.1
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length]
    simpa only [gateCount_reflectionCompile,List.length_map] using hf.2.2.2

theorem inverse_exact_counts {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) (hP : reflectionLegal (Pprep.map interpret)) :
    (wordAdjoint (instructions x T eps hn Pprep r)).length=
        (2*r+1)*(word x T eps hn Pprep).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions x T eps hn Pprep r)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x T eps hn Pprep r)).map interpret))=
        (2*r+1)*(word x T eps hn Pprep).length := by
  have hf := exact_counts x T eps hn Pprep r hP
  refine ⟨(wordAdjoint_length _).trans hf.2.1,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length]
  exact hf.2.1

theorem inverse_matrix {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (r : ℕ) (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (wordAdjoint (instructions x T eps hn Pprep r))=
      (matrix (instructions x T eps hn Pprep r))ᴴ :=
  matrix_wordAdjoint _ (resources x T eps hn Pprep r hP).1

def confidenceRounds (eta : ℚ) : ℕ := PaidAEMedian.confidenceRounds eta

theorem confidence_tail (eta : ℚ) (heta : 0<eta) :
    (8/9:ℝ)^(confidenceRounds eta)≤(eta:ℝ) := PaidAEMedian.confidence_tail eta heta

def confidenceInstructions {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    List (Instruction (width x e T eps (confidenceRounds eta))) :=
  instructions x T eps hn Pprep (confidenceRounds eta)

def confidenceEstimate (x : Input) (e : ℕ) (T eps eta : ℚ)
    (z : Reg (width x e T eps (confidenceRounds eta))) : ℚ :=
  estimate x e T eps (confidenceRounds eta) z

theorem confidence_failure {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0<eps) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret))
    (eta : ℚ) (heta : 0<eta) :
    MeasureProb (output x T eps hn Pprep (confidenceRounds eta))
      (Finset.univ.filter (fun z => 7*(eps:ℝ)/16 < |(confidenceEstimate x e T eps eta z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|))≤(eta:ℝ) := by
  simpa only [failureEvent,confidenceEstimate,radius,center] using
    (median_failure x T eps heps hn Pprep (confidenceRounds eta) hP).trans (confidence_tail eta heta)

/-- High-confidence original full-H/Y0 expectation consumer for the actual
fresh zero program and actual rational median. No iid/reset law is input. -/
theorem confidence_original_integral_failure {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (eta : ℚ) (heta : 0<eta) :
    MeasureProb (output x T eps hn Pprep (confidenceRounds eta))
      (Finset.univ.filter (fun z => (eps:ℝ) < |(confidenceEstimate x e T eps eta z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|))≤(eta:ℝ) := by
  simpa only [confidenceEstimate] using
    (median_original_integral_failure x T eps heps hn Pprep (confidenceRounds eta) hP).trans
      (confidence_tail eta heta)

theorem confidence_resources {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) (eta : ℚ) :
    reflectionLegal ((confidenceInstructions x T eps hn Pprep eta).map interpret) ∧
      (confidenceInstructions x T eps hn Pprep eta).length=
        (2*confidenceRounds eta+1)*(word x T eps hn Pprep).length ∧
      QueryCount (reflectionCompile ((confidenceInstructions x T eps hn Pprep eta).map interpret))=0 ∧
      GateCount (reflectionCompile ((confidenceInstructions x T eps hn Pprep eta).map interpret))≤
        (2*confidenceRounds eta+1)*PaidAEProgram.gateBudget
          (BoundaryMajoranaAEStatistics.gridBits x T eps) (n x+e)
          (BoundaryMajoranaAEStatistics.Aword x T eps hn Pprep) :=
  resources x T eps hn Pprep (confidenceRounds eta) hP

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFreshMedian
