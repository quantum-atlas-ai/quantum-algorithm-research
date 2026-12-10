import QuantumAlgorithmResearch.TrotterCommutatorTightness.ActualPauliTensorLowerBound
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.SourceIntegralRecursion
import Mathlib.Tactic
/-!
# Positive integer accuracy and minimal original-word visits

The selector reuses orderedSegmentCount. The minimum ranges over positive
segment counts for the literal interleaved Pauli word, without assuming that
its error is monotone. This is exact-real research evidence, not a finite
precision selection or gate-synthesis algorithm.
-/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterAccuracyResearch
open Matrix Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Foundations.OperatorErrors.OperatorError
open TrotterPauliResearch TrotterPauliTensorResearch Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterIntegralResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

def pauliError (N : ℕ) (a t : ℝ) (r : ℕ) : ℝ :=
  ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
    NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖

def upperSignal (N : ℕ) (a t : ℝ) : ℝ :=
  (N : ℝ)*((5/4 : ℝ)*(‖pauliFifthError‖*|a|^5*|t|^5))

def lowerSignal (N : ℕ) (a t : ℝ) : ℝ :=
  (9/500 : ℝ)*(N : ℝ)*|a|^5*|t|^5/Real.pi

def fourthRoot (x : ℝ) : ℝ := x^((1 : ℝ)/4)

theorem upperSignal_nonneg (N : ℕ) (a t : ℝ) : 0 ≤ upperSignal N a t := by
  unfold upperSignal
  positivity

theorem lowerSignal_nonneg (N : ℕ) (a t : ℝ) : 0 ≤ lowerSignal N a t := by
  unfold lowerSignal
  positivity

theorem fourthRoot_le_of_le_pow (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ y^4) : fourthRoot x ≤ y := by
  have hp := Real.rpow_le_rpow hx h (show (0 : ℝ) ≤ 1/4 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy] at hp
  norm_num at hp
  exact hp

/-- Reuse the existing selector with its scalar numerator normalized to U. -/
def pauliSelectedSteps (N : ℕ) (a t ε : ℝ) : ℕ :=
  orderedSegmentCount (5*upperSignal N a t) 1 ε 4

theorem pauliSelectedSteps_eq (N : ℕ) (a t ε : ℝ) :
    pauliSelectedSteps N a t ε =
      max 1 (Nat.ceil (fourthRoot (upperSignal N a t/ε))) := by
  unfold pauliSelectedSteps orderedSegmentCount fourthRoot
  norm_num
  congr 3
  ring

theorem pauli_selected_budget (N : ℕ) (a t ε : ℝ) (hε : 0 < ε) :
    0 < pauliSelectedSteps N a t ε ∧
      upperSignal N a t / (pauliSelectedSteps N a t ε : ℝ)^4 ≤ ε := by
  have h := ordered_selected_scalar_budget (5*upperSignal N a t) 1 ε 4
    (mul_nonneg (by norm_num) (upperSignal_nonneg N a t)) hε (by decide)
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  norm_num [pauliSelectedSteps]
  ring

theorem pauli_selected_success (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) :
    0 < pauliSelectedSteps N a t ε ∧
      pauliError N a t (pauliSelectedSteps N a t ε) ≤ ε := by
  obtain ⟨hr, hb⟩ := pauli_selected_budget N a t ε hε
  refine ⟨hr, ?_⟩
  calc
    pauliError N a t _ ≤ (N : ℝ)*((5/4 : ℝ)*
        (‖pauliFifthError‖*|a|^5*|t|^5/(pauliSelectedSteps N a t ε : ℝ)^4)) :=
      actual_pauli_interleaved_upper N a t _ hr ht
    _ = upperSignal N a t/(pauliSelectedSteps N a t ε : ℝ)^4 := by
      unfold upperSignal
      ring
    _ ≤ ε := hb

theorem pauli_selected_le (N : ℕ) (a t ε : ℝ) (hε : 0 < ε) :
    (pauliSelectedSteps N a t ε : ℝ) ≤ 1+fourthRoot (upperSignal N a t/ε) := by
  have h := orderedSegmentCount_le (5*upperSignal N a t) 1 ε 4
    (mul_nonneg (by norm_num) (upperSignal_nonneg N a t)) hε
  norm_num only [abs_one, one_pow, mul_one] at h
  have hq : 5*upperSignal N a t/(5*ε) = upperSignal N a t/ε := by ring
  rw [hq] at h
  exact h

theorem pauli_selected_zero (N : ℕ) (a t ε : ℝ)
    (hz : upperSignal N a t = 0) : pauliSelectedSteps N a t ε = 1 := by
  apply orderedSegmentCount_of_zero (5*upperSignal N a t) 1 ε 4 (by decide)
  simp [hz]

theorem pauli_success_exists (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ pauliError N a t r ≤ ε :=
  ⟨pauliSelectedSteps N a t ε, pauli_selected_success N a t ε ht hε⟩

def pauliLeastSteps (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) : ℕ :=
  Nat.find (pauli_success_exists N a t ε ht hε)

theorem pauli_least_success (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) :
    0 < pauliLeastSteps N a t ε ht hε ∧
      pauliError N a t (pauliLeastSteps N a t ε ht hε) ≤ ε :=
  Nat.find_spec (pauli_success_exists N a t ε ht hε)

theorem pauli_least_le (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (r : ℕ)
    (hr : 0 < r) (herr : pauliError N a t r ≤ ε) :
    pauliLeastSteps N a t ε ht hε ≤ r :=
  Nat.find_min' (pauli_success_exists N a t ε ht hε) ⟨hr, herr⟩

theorem pauli_before_least_fails (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (r : ℕ)
    (hr : 0 < r) (hlt : r < pauliLeastSteps N a t ε ht hε) :
    ε < pauliError N a t r := by
  by_contra h
  have hl := pauli_least_le N a t ε ht hε r hr (le_of_not_gt h)
  omega

theorem pauli_successful_root_lower (N : ℕ) (a t ε : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000)
    (hε : 0 < ε) (hε1 : ε < 1) (herr : pauliError N a t r ≤ ε) :
    max 1 (fourthRoot (lowerSignal N a t/ε)) ≤ (r : ℝ) := by
  have hn := actual_pauli_interleaved_necessary_steps N a t ε r hN hr ht hε1 herr
  have hd : lowerSignal N a t/ε ≤ (r : ℝ)^4 := by
    apply (div_le_iff₀ hε).mpr
    simpa only [lowerSignal, mul_comm] using! hn
  apply max_le
  · exact_mod_cast hr
  · exact fourthRoot_le_of_le_pow _ _ (div_nonneg (lowerSignal_nonneg N a t) hε.le)
      (Nat.cast_nonneg r) hd

theorem pauli_least_bracket (N : ℕ) (a t ε : ℝ)
    (hN : 0 < N) (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (hε1 : ε < 1) :
    max 1 (fourthRoot (lowerSignal N a t/ε)) ≤
        (pauliLeastSteps N a t ε ht hε : ℝ) ∧
      (pauliLeastSteps N a t ε ht hε : ℝ) ≤
        1+fourthRoot (upperSignal N a t/ε) := by
  have hm := pauli_least_success N a t ε ht hε
  have hs := pauli_selected_success N a t ε ht hε
  have hl := pauli_least_le N a t ε ht hε _ hs.1 hs.2
  refine ⟨pauli_successful_root_lower N a t ε _ hN hm.1 ht hε hε1 hm.2, ?_⟩
  exact (show (pauliLeastSteps N a t ε ht hε : ℝ) ≤
    (pauliSelectedSteps N a t ε : ℝ) by exact_mod_cast hl).trans
      (pauli_selected_le N a t ε hε)

/-- Cost is the length of the literal original word at the successful minimum. -/
def pauliLeastVisits (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) : ℕ :=
  (recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t
    (pauliLeastSteps N a t ε ht hε)).length

theorem pauli_least_visits_eq (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) :
    pauliLeastVisits N a t ε ht hε = 20*N*pauliLeastSteps N a t ε ht hε := by
  exact interleaved_fourth_order_visits _ _ _ _ _

theorem pauli_least_visits_minimal (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (r : ℕ)
    (hr : 0 < r) (herr : pauliError N a t r ≤ ε) :
    pauliLeastVisits N a t ε ht hε ≤
      (recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).length := by
  rw [pauli_least_visits_eq, interleaved_fourth_order_visits]
  exact Nat.mul_le_mul_left _ (pauli_least_le N a t ε ht hε r hr herr)

theorem pauli_least_visits_bracket (N : ℕ) (a t ε : ℝ)
    (hN : 0 < N) (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (hε1 : ε < 1) :
    20*(N : ℝ)*max 1 (fourthRoot (lowerSignal N a t/ε)) ≤
        (pauliLeastVisits N a t ε ht hε : ℝ) ∧
      (pauliLeastVisits N a t ε ht hε : ℝ) ≤
        20*(N : ℝ)*(1+fourthRoot (upperSignal N a t/ε)) := by
  obtain ⟨hl,hu⟩ := pauli_least_bracket N a t ε hN ht hε hε1
  rw [pauli_least_visits_eq]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity),
    mul_le_mul_of_nonneg_left hu (by positivity)⟩

theorem pauli_least_zero (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (hz : upperSignal N a t = 0) :
    pauliLeastSteps N a t ε ht hε = 1 ∧ pauliLeastVisits N a t ε ht hε = 20*N := by
  have hs := pauli_selected_success N a t ε ht hε
  rw [pauli_selected_zero N a t ε hz] at hs
  have hl := pauli_least_le N a t ε ht hε 1 hs.1 hs.2
  have hp := (pauli_least_success N a t ε ht hε).1
  have he : pauliLeastSteps N a t ε ht hε = 1 := by omega
  exact ⟨he, by rw [pauli_least_visits_eq, he, mul_one]⟩

#print axioms pauliSelectedSteps_eq
#print axioms pauli_selected_budget
#print axioms pauli_selected_success
#print axioms pauli_selected_le
#print axioms pauli_selected_zero
#print axioms pauli_least_success
#print axioms pauli_least_le
#print axioms pauli_before_least_fails
#print axioms pauli_successful_root_lower
#print axioms pauli_least_bracket
#print axioms pauli_least_visits_eq
#print axioms pauli_least_visits_minimal
#print axioms pauli_least_visits_bracket
#print axioms pauli_least_zero


/-- The returned integer, actual error, and original visit count are certified together. -/
theorem pauli_selected_execution (N : ℕ) (a t ε : ℝ)
    (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) :
    let r := pauliSelectedSteps N a t ε
    let w := recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r
    0 < r ∧ ‖w.prod - NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ≤ ε ∧
      w.length = 20*N*r ∧
      (w.length : ℝ) ≤ 20*(N : ℝ)*(1+fourthRoot (upperSignal N a t/ε)) := by
  have hs := pauli_selected_success N a t ε ht hε
  refine ⟨hs.1, hs.2, interleaved_fourth_order_visits _ _ _ _ _, ?_⟩
  rw [interleaved_fourth_order_visits]
  push_cast
  exact mul_le_mul_of_nonneg_left (pauli_selected_le N a t ε hε) (by positivity)

def lowerRootConstant : ℝ := fourthRoot (9/(500*Real.pi))
def upperRootConstant : ℝ := fourthRoot ((5/4 : ℝ)*‖pauliFifthError‖)
def signalRoot (N : ℕ) (a t ε : ℝ) : ℝ :=
  fourthRoot ((N : ℝ)*|a|^5*|t|^5/ε)

theorem lowerRootConstant_pos : 0 < lowerRootConstant := by
  unfold lowerRootConstant fourthRoot
  positivity

theorem signalRoot_nonneg (N : ℕ) (a t ε : ℝ) (hε : 0 < ε) :
    0 ≤ signalRoot N a t ε := by
  unfold signalRoot fourthRoot
  positivity

theorem lower_root_factor (N : ℕ) (a t ε : ℝ) (hε : 0 < ε) :
    fourthRoot (lowerSignal N a t/ε) = lowerRootConstant*signalRoot N a t ε := by
  have he : lowerSignal N a t/ε =
      (9/(500*Real.pi))*((N : ℝ)*|a|^5*|t|^5/ε) := by unfold lowerSignal; ring
  rw [he]
  exact Real.mul_rpow (by positivity) (by positivity)

theorem upper_root_factor (N : ℕ) (a t ε : ℝ) (hε : 0 < ε) :
    fourthRoot (upperSignal N a t/ε) = upperRootConstant*signalRoot N a t ε := by
  have he : upperSignal N a t/ε =
      ((5/4 : ℝ)*‖pauliFifthError‖)*((N : ℝ)*|a|^5*|t|^5/ε) := by unfold upperSignal; ring
  rw [he]
  exact Real.mul_rpow (by positivity) (by positivity)

/-- Explicit uniform constants, retaining the positive-integer baseline. -/
theorem pauli_least_steps_scale (N : ℕ) (a t ε : ℝ)
    (hN : 0 < N) (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (hε1 : ε < 1) :
    (lowerRootConstant/(1+lowerRootConstant))*(1+signalRoot N a t ε) ≤
        (pauliLeastSteps N a t ε ht hε : ℝ) ∧
      (pauliLeastSteps N a t ε ht hε : ℝ) ≤
        max 1 upperRootConstant*(1+signalRoot N a t ε) := by
  obtain ⟨hl,hu⟩ := pauli_least_bracket N a t ε hN ht hε hε1
  rw [lower_root_factor N a t ε hε] at hl
  rw [upper_root_factor N a t ε hε] at hu
  have h1 := (le_max_left 1 (lowerRootConstant*signalRoot N a t ε)).trans hl
  have hx := (le_max_right 1 (lowerRootConstant*signalRoot N a t ε)).trans hl
  have ha := lowerRootConstant_pos
  have hbase := mul_le_mul_of_nonneg_left h1 ha.le
  have hX := signalRoot_nonneg N a t ε hε
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 1+lowerRootConstant by positivity)).mpr
    nlinarith
  · have hmax1 : (1 : ℝ) ≤ max 1 upperRootConstant := le_max_left _ _
    have hmaxb := mul_le_mul_of_nonneg_right (le_max_right 1 upperRootConstant) hX
    nlinarith

theorem pauli_least_visits_scale (N : ℕ) (a t ε : ℝ)
    (hN : 0 < N) (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (hε1 : ε < 1) :
    20*(lowerRootConstant/(1+lowerRootConstant))*
        ((N : ℝ)+(N : ℝ)*signalRoot N a t ε) ≤
      (pauliLeastVisits N a t ε ht hε : ℝ) ∧
    (pauliLeastVisits N a t ε ht hε : ℝ) ≤
      20*max 1 upperRootConstant*((N : ℝ)+(N : ℝ)*signalRoot N a t ε) := by
  obtain ⟨hl,hu⟩ := pauli_least_steps_scale N a t ε hN ht hε hε1
  have hL := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 20*(N : ℝ) by positivity)
  have hU := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 20*(N : ℝ) by positivity)
  rw [pauli_least_visits_eq]
  push_cast
  constructor
  · convert hL using 1
    ring
  · convert hU using 1
    ring

-- The empty register and zero common strength retain one positive segment.
example (a t ε : ℝ) (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) :
    pauliLeastSteps 0 a t ε ht hε = 1 ∧ pauliLeastVisits 0 a t ε ht hε = 0 := by
  simpa using! pauli_least_zero 0 a t ε ht hε (by simp [upperSignal])

example (N : ℕ) (t ε : ℝ) (hε : 0 < ε) :
    pauliLeastSteps N 0 t ε (by norm_num) hε = 1 ∧
      pauliLeastVisits N 0 t ε (by norm_num) hε = 20*N :=
  pauli_least_zero N 0 t ε (by norm_num) hε (by simp [upperSignal])

#print axioms pauli_selected_execution
#print axioms lowerRootConstant_pos
#print axioms lower_root_factor
#print axioms upper_root_factor
#print axioms pauli_least_steps_scale
#print axioms pauli_least_visits_scale


/-- The explicit selector is within a fixed factor of the true successful minimum. -/
theorem pauli_selected_constant_factor (N : ℕ) (a t ε : ℝ)
    (hN : 0 < N) (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (hε1 : ε < 1) :
    (pauliLeastSteps N a t ε ht hε : ℝ) ≤ (pauliSelectedSteps N a t ε : ℝ) ∧
      (pauliSelectedSteps N a t ε : ℝ) ≤
        (1+upperRootConstant/lowerRootConstant)*(pauliLeastSteps N a t ε ht hε : ℝ) := by
  have hs := pauli_selected_success N a t ε ht hε
  have hm := pauli_least_success N a t ε ht hε
  have hl := (pauli_least_bracket N a t ε hN ht hε hε1).1
  have h1 := (le_max_left 1 (fourthRoot (lowerSignal N a t/ε))).trans hl
  have hx := (le_max_right 1 (fourthRoot (lowerSignal N a t/ε))).trans hl
  rw [lower_root_factor N a t ε hε] at hx
  have ha := lowerRootConstant_pos
  have hb : 0 ≤ upperRootConstant := by unfold upperRootConstant fourthRoot; positivity
  have hmul := mul_le_mul_of_nonneg_left hx (div_nonneg hb ha.le)
  have he : (upperRootConstant/lowerRootConstant)*
      (lowerRootConstant*signalRoot N a t ε) = upperRootConstant*signalRoot N a t ε := by
    field_simp
  rw [he] at hmul
  have hu := pauli_selected_le N a t ε hε
  rw [upper_root_factor N a t ε hε] at hu
  refine ⟨?_, ?_⟩
  · exact_mod_cast pauli_least_le N a t ε ht hε _ hs.1 hs.2
  · nlinarith

theorem pauli_selected_visits_constant_factor (N : ℕ) (a t ε : ℝ)
    (hN : 0 < N) (ht : |a*t| ≤ 1/5000) (hε : 0 < ε) (hε1 : ε < 1) :
    let w := recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t
      (pauliSelectedSteps N a t ε)
    (pauliLeastVisits N a t ε ht hε : ℝ) ≤ (w.length : ℝ) ∧
      (w.length : ℝ) ≤ (1+upperRootConstant/lowerRootConstant)*
        (pauliLeastVisits N a t ε ht hε : ℝ) := by
  obtain ⟨hl,hu⟩ := pauli_selected_constant_factor N a t ε hN ht hε hε1
  try dsimp only
  rw [pauli_least_visits_eq, interleaved_fourth_order_visits]
  push_cast
  refine ⟨mul_le_mul_of_nonneg_left hl (by positivity), ?_⟩
  have h := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 20*(N : ℝ) by positivity)
  convert h using 1
  ring

#print axioms pauli_selected_constant_factor
#print axioms pauli_selected_visits_constant_factor

end TrotterAccuracyResearch
