import QuantumAlgorithmResearch.DenseHistory.PauliClockThreeAEMedian
import QuantumAlgorithmResearch.DenseHistory.OriginalClockSignalCombination
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
Finite rational-input original-integral consumer. The supplied paid word
Pprep is retained literally. Its actual data marginal is the only density
appearing in the target; an arbitrary density is not supplied for free.
The locality radius, normalization, clock order/degree/size, all simulator
precisions, and the three actual fresh AE-median words are produced by the
existing finite constructors.

The only semantic promises are legality of Pprep, the original finite
coefficient bounds, and the observable Bohr gap of the original full
Hamiltonian. No gap is transferred to the cut or effective Hamiltonian.
The deterministic original-integral error is epsilon/4; the actual three
AE-median error is 3 epsilon/8, including its existing signal-bias ledger.
Their sum is 5 epsilon/8. No signal bias is added a second time.

At T=0 the physical width retains the exact base-width definition, while
the emitted instruction list is empty and the rational estimate is zero.
The complete physical output always means Run of that actual finite list
on one complete all-zero input. Literal inverse resources are recorded;
no inverse-estimator success claim is made.

This consumer does not provide arbitrary-state preparation, certify the
gap promise efficiently, establish a CPU/fixed-alphabet bound, or close
the original general G4/G5 endpoints.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockIntegralAlgorithm

open MeasureTheory
open Matrix hiding single
open TaylorFiniteInstructions
open FilteredEvolution FilteredEvolution.PauliChain
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

/-- Original finite data. Coefficient functions are only read on finite
chain windows; no density, chosen clock parameters, or success law occurs. -/
structure Input where
  n : ℕ
  e : ℕ
  h : ℕ → ℚ
  J : ℕ → ℚ
  T : ℚ
  ε : ℚ
  Δ : ℚ
  Jmax : ℚ
  Pprep : List (Instruction (n+e))

def radius (x : Input) : ℕ := Clock.localityRadius x.n x.T x.ε x.Δ x.Jmax

theorem radius_le (x : Input) : radius x ≤ x.n :=
  Clock.localityRadius_le x.n x.T x.ε x.Δ x.Jmax

def alpha (x : Input) : ℚ := rationalNormalization (radius x) x.h x.J

def clockPlan (x : Input) : Clock.RationalClockPlan :=
  Clock.clockParameters x.T x.ε x.Δ (alpha x)

def parameters (x : Input) : PauliClockThreeAEInputs.Parameters where
  n:=x.n
  R:=radius x
  hRn:=radius_le x
  q:=(clockPlan x).bits
  m:=(clockPlan x).m
  d:=(clockPlan x).d
  e:=x.e
  h:=x.h
  J:=x.J
  g:=Clock.rationalNormalizer (clockPlan x).m (clockPlan x).d
  S:=Clock.coreWindow x.T x.ε x.Δ
  T:=x.T
  ε:=x.ε
  Pprep:=x.Pprep

theorem parameters_scale (x : Input) :
    (parameters x).g=Clock.coreScale x.T x.ε x.Δ := by
  change Clock.rationalNormalizer (Clock.clockParameters x.T x.ε x.Δ (alpha x)).m
      (Clock.clockParameters x.T x.ε x.Δ (alpha x)).d =
    Clock.rationalNormalizer (Clock.clockParameters x.T x.ε x.Δ 0).m
      (Clock.clockParameters x.T x.ε x.Δ 0).d
  have hc := Clock.clockParameters_core_independent x.T x.ε x.Δ (alpha x) 0
  rw [hc.1,hc.2]

/-- These are conclusions of the actual finite parameter searches. -/
theorem parameters_spec (x : Input) (hT : 0 ≤ x.T) (hε : 0 < x.ε) (hΔ : 0 < x.Δ) :
    1 ≤ (parameters x).m ∧ Odd (parameters x).d ∧
      0 < (parameters x).g ∧ 0 < (parameters x).S := by
  have hc := Clock.clockParameters_spec x.T x.ε x.Δ (alpha x) hT hε hΔ
  refine ⟨hc.1,hc.2.1,?_,Clock.coreWindow_pos x.T x.ε x.Δ hT hε hΔ⟩
  rw [parameters_scale]
  exact Clock.coreScale_pos x.T x.ε x.Δ hT hε hΔ

/-- This physical width is retained even for the exact empty T=0 branch. -/
def width (x : Input) (η : ℚ) : ℕ := PauliClockThreeAEMedian.width (parameters x) η

def instructions (x : Input) (η : ℚ) : List (Instruction (width x η)) :=
  if x.T=0 then [] else PauliClockThreeAEMedian.instructions (parameters x) η

def estimate (x : Input) (η : ℚ) (z : Reg (width x η)) : ℚ :=
  if x.T=0 then 0 else PauliClockThreeAEMedian.estimate (parameters x) η z

noncomputable def output (x : Input) (η : ℚ) : QState (Reg (width x η)) :=
  Run 1 (reflectionCompile ((instructions x η).map interpret)) (Ket (ZeroStr (width x η)))

def gateBudget (x : Input) (η : ℚ) : ℕ :=
  if x.T=0 then 0 else PauliClockThreeAEMedian.gateBudget (parameters x) η

theorem instructions_zero (x : Input) (η : ℚ) (hT : x.T=0) : instructions x η=[] := by
  simp only [instructions,if_pos hT]

theorem estimate_zero (x : Input) (η : ℚ) (hT : x.T=0) (z : Reg (width x η)) :
    estimate x η z=0 := by
  simp only [estimate,if_pos hT]

theorem gateBudget_zero (x : Input) (η : ℚ) (hT : x.T=0) : gateBudget x η=0 := by
  simp only [gateBudget,if_pos hT]

theorem output_zero (x : Input) (η : ℚ) (hT : x.T=0) :
    output x η=Ket (ZeroStr (width x η)) := by
  simp [output,instructions,hT,reflectionCompile]

theorem output_nonzero (x : Input) (η : ℚ) (hT : x.T ≠ 0) :
    output x η=PauliClockThreeAEMedian.output (parameters x) η := by
  rw [output,instructions,if_neg hT]
  exact (PauliClockThreeAEMedian.output_eq_run (parameters x) η).symm

theorem resources (x : Input) (η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    reflectionLegal ((instructions x η).map interpret) ∧
      (instructions x η).length =
        (if x.T=0 then 0 else
          (PauliClockThreeAEMedian.wordD (parameters x) η).length+
            ((PauliClockThreeAEMedian.wordP (parameters x) η).length+
              (PauliClockThreeAEMedian.wordQ (parameters x) η).length)) ∧
      QueryCount (reflectionCompile ((instructions x η).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x η).map interpret)) ≤ gateBudget x η := by
  by_cases hT : x.T=0
  · simp [instructions,gateBudget,hT,reflectionCompile,reflectionLegal]
  · have hh := PauliClockThreeAEMedian.resources (parameters x) η hP
    simpa only [instructions,gateBudget,if_neg hT] using hh

theorem instructions_unitary (x : Input) (η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    reflectionProgramMatrix ((instructions x η).map interpret) ∈
      Matrix.unitaryGroup (Reg (width x η)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources x η hP).1

theorem output_normalized (x : Input) (η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) : Normalized (output x η) := by
  unfold output
  rw [run_reflectionCompile]
  exact normalized_applyGate (instructions_unitary x η hP) (normalized_ket _)

theorem inverse_resources (x : Input) (η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions x η)).map interpret) ∧
      (wordAdjoint (instructions x η)).length=(instructions x η).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions x η)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x η)).map interpret)) ≤ gateBudget x η := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources x η hP).1
  · have hh := (resources x η hP).2.2.2
    simpa only [gateCount_reflectionCompile,List.length_map,wordAdjoint_length] using hh

/-- The promise is on the original full chain, with the original Y0. -/
def gapPromise (x : Input) : Prop :=
  ObservableBohrGap
    (full x.n (fun j => (x.h j:ℝ)) (fun j => (x.J j:ℝ))) (full_hermitian x.n _ _)
    (single x.n .Y 0) (x.Δ:ℝ)

/-- The only density here is the marginal of the actual supplied word. -/
noncomputable def fullIntegral (x : Input) : ℝ :=
  ∫ t in (0:ℝ)..(x.T:ℝ),
    (Matrix.trace ((hamiltonianDynamics
      (full x.n (fun j => (x.h j:ℝ)) (fun j => (x.J j:ℝ))) (full_hermitian x.n _ _)).flow t
        (single x.n .Y 0)*PauliClockSignalExpectation.rhoPrep x.Pprep)).re

theorem fullIntegral_zero (x : Input) (hT : x.T=0) : fullIntegral x=0 := by
  simp [fullIntegral,hT]

theorem core_error (x : Input) (hP : reflectionLegal (x.Pprep.map interpret))
    (hT : 0 ≤ x.T) (hε : 0 < x.ε) (hΔ : 0 < x.Δ) (hJmax : 0 ≤ x.Jmax)
    (hh : ∀ j,j < x.n → |x.h j| ≤ x.Jmax)
    (hJ : ∀ j,j+1 < x.n → |x.J j| ≤ x.Jmax) (hgap : gapPromise x) :
    |fullIntegral x-PauliClockThreeAEMedian.target (parameters x)| ≤ (x.ε:ℝ)/4 := by
  exact OriginalClockSignalCombination.automatic_full_integral_budget x.h x.J x.Pprep hP
    x.T x.ε x.Δ x.Jmax hT hε hΔ hJmax hh hJ hgap

noncomputable def failureEvent (x : Input) (η : ℚ) : Finset (Reg (width x η)) :=
  Finset.univ.filter (fun z => (x.ε:ℝ) < |(estimate x η z:ℝ)-fullIntegral x|)

theorem failureEvent_zero (x : Input) (η : ℚ) (hT : x.T=0) (hε : 0 ≤ x.ε) :
    failureEvent x η=∅ := by
  have hεR : (0:ℝ) ≤ x.ε := by exact_mod_cast hε
  ext z
  simp [failureEvent,estimate,hT,fullIntegral_zero x hT,not_lt_of_ge hεR]

/-- Deterministic event inclusion for the actual finite decoder. The
5 epsilon/8 ledger is obtained by one triangle inequality. -/
theorem failure_subset (x : Input) (η : ℚ) (hT0 : x.T ≠ 0)
    (hP : reflectionLegal (x.Pprep.map interpret))
    (hT : 0 ≤ x.T) (hε : 0 < x.ε) (hΔ : 0 < x.Δ) (hJmax : 0 ≤ x.Jmax)
    (hh : ∀ j,j < x.n → |x.h j| ≤ x.Jmax)
    (hJ : ∀ j,j+1 < x.n → |x.J j| ≤ x.Jmax) (hgap : gapPromise x) :
    failureEvent x η ⊆ PauliClockThreeAEMedian.failureEvent (parameters x) η := by
  intro z hz
  by_contra hn
  have hgood : |(PauliClockThreeAEMedian.estimate (parameters x) η z:ℝ)-
      PauliClockThreeAEMedian.target (parameters x)| ≤ 3*(x.ε:ℝ)/8 := by
    apply le_of_not_gt
    intro hbad
    apply hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,hbad⟩
  have hcore := core_error x hP hT hε hΔ hJmax hh hJ hgap
  have hcore' : |PauliClockThreeAEMedian.target (parameters x)-fullIntegral x| ≤ (x.ε:ℝ)/4 := by
    simpa only [abs_sub_comm] using hcore
  have hall : |(PauliClockThreeAEMedian.estimate (parameters x) η z:ℝ)-fullIntegral x| ≤
      5*(x.ε:ℝ)/8 := by
    calc
      _ ≤ |(PauliClockThreeAEMedian.estimate (parameters x) η z:ℝ)-
          PauliClockThreeAEMedian.target (parameters x)|+
          |PauliClockThreeAEMedian.target (parameters x)-fullIntegral x| := abs_sub_le _ _ _
      _ ≤ 3*(x.ε:ℝ)/8+(x.ε:ℝ)/4 := add_le_add hgood hcore'
      _ = _ := by ring
  have hbad : (x.ε:ℝ) < |(PauliClockThreeAEMedian.estimate (parameters x) η z:ℝ)-fullIntegral x| := by
    simpa only [estimate,if_neg hT0] using (Finset.mem_filter.mp hz).2
  have hεR : (0:ℝ) < x.ε := by exact_mod_cast hε
  linarith

/-- Actual Born failure probability for the original full-Hamiltonian
integral, with no postselection or caller approximation/independence law. -/
theorem failure_probability (x : Input) (η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret))
    (hT : 0 ≤ x.T) (hε : 0 < x.ε) (hΔ : 0 < x.Δ) (hJmax : 0 ≤ x.Jmax)
    (hh : ∀ j,j < x.n → |x.h j| ≤ x.Jmax)
    (hJ : ∀ j,j+1 < x.n → |x.J j| ≤ x.Jmax) (hgap : gapPromise x) (hη : 0 < η) :
    MeasureProb (output x η) (failureEvent x η) ≤ (η:ℝ) := by
  by_cases hT0 : x.T=0
  · rw [failureEvent_zero x η hT0 hε.le]
    simp only [MeasureProb,Finset.sum_empty]
    exact_mod_cast hη.le
  · rw [output_nonzero x η hT0]
    have hs := parameters_spec x hT hε hΔ
    exact (measureProb_mono _ (failure_subset x η hT0 hP hT hε hΔ hJmax hh hJ hgap)).trans
      (PauliClockThreeAEMedian.failure_probability (parameters x) η hP hs.2.1
        hs.2.2.1.le hs.2.2.2.le hT hε hη)

end QuantumAlgorithmResearch.DenseHistory.PauliClockIntegralAlgorithm
