import QuantumAlgorithmResearch.DenseHistory.PaidFreshWordProduct
import QuantumAlgorithmResearch.DenseHistory.PaidAEPhysicalStatistics
import Qatlib.Concepts.MonteCarloMean.LayeredMean.NativeComposedMean
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.LayeredMean
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
Fresh physical executions and an executable rational median of the actual
paid Pauli-clock AE estimate.  Every trial is the same finite clockInstructions
word, placed in its own complete physical register.  All registers start in
one joint zero string.  Their product Born law is a theorem about those
actual instructions, rather than an independent-sampling input premise.

The whole measured block, including its unmeasured work, is retained in the
single-trial law.  The actual counter label feeds nativeAEDecode and the
resulting rational values feed nativeRationalMedian.  The estimator radius
is unchanged; its physical signal bias occurs once.  The success constant
3/4 implies the existing sorted-median tail (8/9)^r.

confidenceRounds reads one finite rational eta only.  Six median rounds per
dyadic bit give failure at most eta when eta>0.  Width, tags, and preparation
cost are multiplied by the actual number 2*r+1 of fresh executions.  There
is no reset, unknown-state copying, free purification, or machine-time claim.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEMedian

open Matrix Qatlib TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev Input := PauliClockAEStatistics.Input

def singleWidth (x : Input) (h : ℕ) : ℕ :=
  PaidAECommonFrame.physicalWidth h (PauliClockAEStatistics.width x)

def word (x : Input) (h : ℕ) : List (Instruction (singleWidth x h)) :=
  PaidAEPhysicalStatistics.clockInstructions x h

def copies (r : ℕ) : ℕ := 2*r+1

def width (x : Input) (h r : ℕ) : ℕ := copies r*singleWidth x h

/-- Actual finite tags on disjoint blocks; the constructor reads no matrix. -/
def instructions (x : Input) (h r : ℕ) : List (Instruction (width x h r)) :=
  PaidFreshWordProduct.instructions (copies r) (word x h)

noncomputable def output (x : Input) (h r : ℕ) : QState (Reg (width x h r)) :=
  PaidFreshWordProduct.output (copies r) (word x h)

/-- Only addresses are read; every coordinate of each trial remains present. -/
def blockRead (x : Input) (h r : ℕ) (z : Reg (width x h r)) (j : Fin (2*r+1)) :
    Reg (singleWidth x h) :=
  PaidFreshWordProduct.blockEquiv (copies r) (singleWidth x h) z j

def trial (x : Input) (h kdec : ℕ) (z : Reg (singleWidth x h)) : ℚ :=
  PaidAEPhysicalStatistics.signedEstimate x h kdec z

def tupleEstimate (x : Input) (h kdec r : ℕ)
    (ω : Fin (2*r+1) → Reg (singleWidth x h)) : ℚ :=
  nativeRationalMedian r (fun j => trial x h kdec (ω j))

/-- Executable rational postprocessing of the one measured physical bitstring. -/
def estimate (x : Input) (h kdec r : ℕ) (z : Reg (width x h r)) : ℚ :=
  nativeRationalMedian r (fun j => trial x h kdec (blockRead x h r z j))

noncomputable def radius (x : Input) (h kdec : ℕ) : ℝ :=
  PauliClockAEStatistics.radius x (2^h) kdec

noncomputable def center (x : Input) : ℝ := PauliClockAEStatistics.clockSignal x

theorem radius_nonneg (x : Input) (h kdec : ℕ) : 0≤radius x h kdec := by
  unfold radius PauliClockAEStatistics.radius PauliClockAEStatistics.bhmtRadius
    PauliClockAEStatistics.signalBias
  positivity

theorem word_legal (x : Input) (h : ℕ)
    (hP : reflectionLegal (x.Pprep.map interpret)) : reflectionLegal ((word x h).map interpret) :=
  (PaidAEPhysicalStatistics.clock_resources x h hP).1

theorem singleOutput_eq (x : Input) (h : ℕ) :
    PaidFreshWordProduct.singleOutput (word x h)=PaidAEPhysicalStatistics.clockOutput x h := rfl

/-- The one-trial distribution is the actual full-register Born distribution. -/
noncomputable def oneLaw (x : Input) (h : ℕ)
    (hP : reflectionLegal (x.Pprep.map interpret)) : FinDist (Reg (singleWidth x h)) where
  prob z := BornProb (PaidFreshWordProduct.singleOutput (word x h)) z
  nonneg z := bornProb_nonneg _ z
  sum_one := bornProb_sum_eq_one
    (PaidFreshWordProduct.singleOutput_normalized (word x h) (word_legal x h hP))

theorem oneLaw_mass (x : Input) (h : ℕ) (hP : reflectionLegal (x.Pprep.map interpret))
    (E : Reg (singleWidth x h) → Prop) :
    Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw x h hP) E=
      MeasureProb (PaidAEPhysicalStatistics.clockOutput x h) (Finset.univ.filter E) := by
  rw [← singleOutput_eq]
  all_goals rfl

theorem single_good (x : Input) (h kdec : ℕ) (hh : 1≤h)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    (3:ℝ)/4≤Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw x h hP)
      (fun z => |(trial x h kdec z:ℝ)-center x|≤radius x h kdec) := by
  rw [oneLaw_mass]
  exact PaidAEPhysicalStatistics.signed_clockSignal_three_quarters x hP h kdec hh

theorem single_bad (x : Input) (h kdec : ℕ) (hh : 1≤h)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw x h hP)
      (fun z => radius x h kdec < |(trial x h kdec z:ℝ)-center x|)≤1/4 := by
  have hg:=single_good x h kdec hh hP
  have hc:=Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass_complement (oneLaw x h hP)
    (fun z => |(trial x h kdec z:ℝ)-center x|≤radius x h kdec)
  simp only [not_le] at hc
  linarith

noncomputable def tupleFailure (x : Input) (h kdec r : ℕ) :
    Finset (Fin (2*r+1) → Reg (singleWidth x h)) :=
  Finset.univ.filter (fun ω => radius x h kdec < |(tupleEstimate x h kdec r ω:ℝ)-center x|)

noncomputable def failureEvent (x : Input) (h kdec r : ℕ) : Finset (Reg (width x h r)) :=
  Finset.univ.filter (fun z => radius x h kdec < |(estimate x h kdec r z:ℝ)-center x|)

theorem tupleFailure_eq_sorted (x : Input) (h kdec r : ℕ) :
    tupleFailure x h kdec r=Finset.univ.filter (fun ω : Fin (2*r+1) → Reg (singleWidth x h) =>
      radius x h kdec < |sortedBlockMedian r (fun j => (trial x h kdec (ω j):ℝ))-center x|) := by
  ext ω
  simp only [tupleFailure,Finset.mem_filter,Finset.mem_univ,true_and,tupleEstimate,
    nativeRationalMedian_cast]

theorem failureEvent_eq (x : Input) (h kdec r : ℕ) :
    PaidFreshWordProduct.event (copies r) (singleWidth x h) (tupleFailure x h kdec r)=
      failureEvent x h kdec r := by
  ext z
  rw [PaidFreshWordProduct.mem_event]
  constructor
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩

/-- The joint law used by the median bound is derived from the actual fresh
word and complete zero state. It is not an iid or success-law assumption. -/
theorem failure_probability_eq_product (x : Input) (h kdec r : ℕ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    MeasureProb (output x h r) (failureEvent x h kdec r)=
      (oneLaw x h hP).probEvent (fun ω : Fin (2*r+1) → Reg (singleWidth x h) =>
        radius x h kdec < |sortedBlockMedian r (fun j => (trial x h kdec (ω j):ℝ))-center x|) := by
  unfold output
  rw [← failureEvent_eq]
  erw [PaidFreshWordProduct.output_event (N:=singleWidth x h) (copies r) (word x h)
    (word_legal x h hP) (tupleFailure x h kdec r)]
  rw [tupleFailure_eq_sorted]
  rfl

/-- Actual physical failure probability for the native rational median. -/
theorem median_failure (x : Input) (h kdec r : ℕ) (hh : 1≤h)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    MeasureProb (output x h r) (failureEvent x h kdec r)≤(8/9:ℝ)^r := by
  rw [failure_probability_eq_product x h kdec r hP]
  apply Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.sorted_median_failure (oneLaw x h hP)
    (fun z => (trial x h kdec z:ℝ)) r (center x) (radius x h kdec) (radius_nonneg x h kdec)
  exact (single_bad x h kdec hh hP).trans (by norm_num)

theorem output_normalized (x : Input) (h r : ℕ)
    (hP : reflectionLegal (x.Pprep.map interpret)) : Normalized (output x h r) :=
  PaidFreshWordProduct.output_normalized (copies r) (word x h) (word_legal x h hP)

theorem word_length_le (x : Input) (h : ℕ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    (word x h).length≤PaidAEProgram.gateBudget h (PauliClockAEStatistics.width x)
      (PauliClockAEStatistics.Aword x) := by
  have hc:=(PaidAEPhysicalStatistics.clock_resources x h hP).2.2
  simpa only [word,gateCount_reflectionCompile,List.length_map] using hc

/-- Exact fresh-block width and complete emitted tag count are retained. -/
theorem resources (x : Input) (h r : ℕ) (hP : reflectionLegal (x.Pprep.map interpret)) :
    reflectionLegal ((instructions x h r).map interpret) ∧
      (instructions x h r).length=(2*r+1)*(word x h).length ∧
      QueryCount (reflectionCompile ((instructions x h r).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x h r).map interpret))≤
        (2*r+1)*PaidAEProgram.gateBudget h (PauliClockAEStatistics.width x)
          (PauliClockAEStatistics.Aword x) := by
  have hf:=PaidFreshWordProduct.instructions_resources (copies r) (word x h) (word_legal x h hP)
  refine ⟨hf.1,hf.2.1,hf.2.2.1,?_⟩
  calc
    _ = (2*r+1)*(word x h).length := hf.2.2.2
    _ ≤ _ := Nat.mul_le_mul_left (2*r+1) (word_length_le x h hP)

/-- Finite rational confidence data. Total also for eta<=0; the guarantee
below requires eta>0. The emitted quantum word still has 2*r+1 fresh copies. -/
def confidenceRounds (η : ℚ) : ℕ := 6*FilteredEvolution.Clock.dyadicBits (1/η)

theorem confidence_tail_rat (η : ℚ) (hη : 0<η) :
    (8/9:ℚ)^(confidenceRounds η)≤η := by
  let k:=FilteredEvolution.Clock.dyadicBits (1/η)
  have hb : 1/η≤(2:ℚ)^k := FilteredEvolution.Clock.dyadicBits_bound (1/η)
  have hp : (0:ℚ)<2^k := by positivity
  have hc : (1:ℚ)≤(2:ℚ)^k*η := (div_le_iff₀ hη).mp hb
  have hi : (1/2:ℚ)^k≤η := by
    rw [div_pow,one_pow]
    apply (div_le_iff₀ hp).mpr
    simpa only [mul_comm] using hc
  change (8/9:ℚ)^(6*k)≤η
  calc
    _ = ((8/9:ℚ)^6)^k := pow_mul _ _ _
    _ ≤ (1/2:ℚ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    _ ≤ η := hi

theorem confidence_tail (η : ℚ) (hη : 0<η) :
    (8/9:ℝ)^(confidenceRounds η)≤(η:ℝ) := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr (confidence_tail_rat η hη)
  push_cast at hh
  exact hh

def confidenceInstructions (x : Input) (h : ℕ) (η : ℚ) :=
  instructions x h (confidenceRounds η)

def confidenceEstimate (x : Input) (h kdec : ℕ) (η : ℚ)
    (z : Reg (width x h (confidenceRounds η))) : ℚ :=
  estimate x h kdec (confidenceRounds η) z

/-- Actual native median failure at the finite confidence choice. The center
and radius are the same clipped original-cut clock signal and one-time bias. -/
theorem confidence_failure (x : Input) (h kdec : ℕ) (hh : 1≤h)
    (hP : reflectionLegal (x.Pprep.map interpret)) (η : ℚ) (hη : 0<η) :
    MeasureProb (output x h (confidenceRounds η))
      (Finset.univ.filter (fun z => radius x h kdec<
        |(confidenceEstimate x h kdec η z:ℝ)-center x|))≤(η:ℝ) := by
  simpa only [failureEvent,confidenceEstimate] using
    (median_failure x h kdec (confidenceRounds η) hh hP).trans (confidence_tail η hη)

end QuantumAlgorithmResearch.DenseHistory.PaidAEMedian
