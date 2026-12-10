import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeSegmented

/-!

# Named endpoints recovered from uncompiled near-opposite drafts

The original source snapshots are preserved as historical material. These
statements keep every parameter and window; they do not assert an additional
asymptotic tightness result. The former totalErrorMassBound is the identical
current simulationMassBound, and totalTimeWindow differs only by min_assoc.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Matrix
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Preserved draft endpoint from blob `5f8f7645b871b37d98b634f0a959cb562751487c`. -/
theorem totalTimeWindow_bounds (k : ℕ) :
    totalTimeWindow k ≤ 1 ∧ totalTimeWindow k ≤ 1/coefficientMassBound k ∧
    totalTimeWindow k ≤ leadingConstant k/(4*transportMassBound k) ∧
    totalTimeWindow k ≤ 1/(8*simulationMassBound k) := by
  unfold totalTimeWindow
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- Preserved draft endpoint from blob `e1809261b29c50952e90f6eea4c09f92b3728800`. -/
theorem original_near_segmented_bounds (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    |ε| * leadingConstant k/4 * (|t|^(2*k+3)/(r : ℝ)^(2*k+2)) ≤
      ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
        NormedSpace.exp (t • (nearA ε+nearB ε))‖ ∧
    ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
        NormedSpace.exp (t • (nearA ε+nearB ε))‖ ≤
      min (|ε| * simulationMassBound k * (|t|^(2*k+3)/(r : ℝ)^(2*k+2))) (1/8) := by
  have h := original_near_segmented_two_sided k r ε t hr hε ht
  have hs := original_near_segmented_small k r ε t hr hε ht
  simpa only [stepScale] using (And.intro h.1 (le_min h.2 hs))

/-- Preserved draft endpoint from blob `3cba594ed89872aa1f38dcaf33b687b4e99d1227`. -/
theorem polynomialEval_listMass (ps : List (Polynomial LocalMatrix)) (ε : ℝ)
    (hε : |ε| ≤ 1) : suzukiMass (ps.map (polynomialEval ε)) ≤ polynomialListMass ps := by
  induction ps with
  | nil => simp [suzukiMass,polynomialListMass]
  | cons p ps ih =>
    have hp : ‖polynomialEval ε p‖ ≤ polynomialMass p := by
      simpa only [pow_zero,one_mul] using
        polynomialEval_order_bound p 0 ε hε (by intro n hn; omega)
    simpa only [suzukiMass,polynomialListMass,List.map_cons,List.sum_cons] using add_le_add hp ih

/-- Preserved draft endpoint from blob `3cba594ed89872aa1f38dcaf33b687b4e99d1227`. -/
theorem near_word_unitary (k : ℕ) (ε h : ℝ) :
    suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  apply pf_word_unitary
  apply recursiveSuzukiGenerators_antiHermitian
  intro X hX
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl | rfl
  · exact (near_antiHermitian ε).1
  · exact (near_antiHermitian ε).2

/-- Preserved draft endpoint from blob `3cba594ed89872aa1f38dcaf33b687b4e99d1227`. -/
theorem near_ideal_unitary (ε h : ℝ) :
    NormedSpace.exp (h • (ε • axisY)) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply general_trotter_exp_unitary
  rw [← near_sum,Matrix.conjTranspose_add,(near_antiHermitian ε).1,(near_antiHermitian ε).2]
  abel

/-- Preserved draft endpoint from blob `3cba594ed89872aa1f38dcaf33b687b4e99d1227`. -/
theorem near_word_increment (k : ℕ) (ε h : ℝ) (hε : |ε| ≤ 1) :
    ‖suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h-1‖ ≤
      coefficientMassBound k * |h| := by
  have hs : ∀ X ∈ recursiveSuzukiGenerators [nearA ε,nearB ε] k,Xᴴ = -X := by
    apply recursiveSuzukiGenerators_antiHermitian
    intro X hX
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
    rcases hX with rfl | rfl
    · exact (near_antiHermitian ε).1
    · exact (near_antiHermitian ε).2
  exact (skew_word_increment _ hs h).trans
    ((mul_le_mul_of_nonneg_left (near_actual_mass k ε hε) (abs_nonneg h)).trans_eq (mul_comm _ _))

/-- Preserved draft endpoint from blob `3cba594ed89872aa1f38dcaf33b687b4e99d1227`. -/
theorem near_ideal_increment (ε h : ℝ) (hε : |ε| ≤ 1) :
    ‖NormedSpace.exp (h • (ε • axisY))-1‖ ≤ |h| := by
  have hX : (ε • axisY)ᴴ = -(ε • axisY) := by
    rw [← near_sum,Matrix.conjTranspose_add,(near_antiHermitian ε).1,(near_antiHermitian ε).2]
    abel
  have hn : ‖ε • axisY‖ ≤ 1 := by
    have hY : ‖axisY‖ = (1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.1
    rw [norm_smul,Real.norm_eq_abs,hY,mul_one]
    exact hε
  exact (skew_exp_increment _ hX h).trans
    ((mul_le_mul_of_nonneg_left hn (abs_nonneg h)).trans_eq (mul_one _))

#print axioms totalTimeWindow_bounds
#print axioms original_near_segmented_bounds
#print axioms polynomialEval_listMass
#print axioms near_word_unitary
#print axioms near_ideal_unitary
#print axioms near_word_increment
#print axioms near_ideal_increment
end TrotterNearOppositeResearch
