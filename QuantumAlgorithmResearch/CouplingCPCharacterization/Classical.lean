import QuantumAlgorithmResearch.CouplingCPCharacterization.Core
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Classical legality and the exact grand-coupling threshold

The theorems concern the literal four-index array from `Core`. Necessity uses a
pointwise three-input binary-disagreement inequality, averaged over an arbitrary
finite shared random map. Sufficiency supplies all nine deterministic atoms.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open scoped BigOperators

/-- Every parameter in the stated classical interval gives a legal coupling. -/
theorem coupling_legal (t : ℝ) (ht : -1 ≤ t) (ht' : t ≤ 1) :
    IsLegal (coupling t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [Fin.ext_iff, coupling, correlation] <;> linarith
  · intro a x y
    simp only [Fin.sum_univ_three]
    fin_cases a <;> fin_cases x <;> fin_cases y <;>
      norm_num [Fin.ext_iff, coupling, correlation, kernel] <;> ring
  · intro b x y
    simp only [Fin.sum_univ_three]
    fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [Fin.ext_iff, coupling, correlation, kernel] <;> ring
  · intro a b x
    fin_cases a <;> fin_cases b <;> fin_cases x <;>
      norm_num [Fin.ext_iff, coupling, correlation, kernel]
  · intro a b x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [Fin.ext_iff, coupling, correlation]

/-- The deterministic coupling associated with one shared map. -/
noncomputable def mapAtom (f : Point → Point) : Coupling :=
  fun a b x y => if f x = a ∧ f y = b then 1 else 0

/-- A separating linear functional: twice the binary count minus three times
its binary-disagreement count, on the three input points. -/
noncomputable def binaryWitness (C : Coupling) : ℝ :=
  2 * (C 0 0 0 0 + C 1 1 0 0 + C 0 0 1 1 + C 1 1 1 1 +
    C 0 0 2 2 + C 1 1 2 2) -
  3 * (C 0 1 0 1 + C 1 0 0 1 + C 0 1 0 2 + C 1 0 0 2 +
    C 0 1 1 2 + C 1 0 1 2)

/-- Every deterministic three-input map satisfies the binary cut inequality. -/
theorem binaryWitness_mapAtom_nonneg (f : Point → Point) :
    0 ≤ binaryWitness (mapAtom f) := by
  unfold binaryWitness mapAtom
  generalize h0 : f 0 = a
  generalize h1 : f 1 = b
  generalize h2 : f 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num

/-- The same inequality holds for every finite shared-random-map representation. -/
theorem binaryWitness_nonneg_of_grand (C : Coupling) (hC : IsGrand C) :
    0 ≤ binaryWitness C := by
  obtain ⟨r, p, f, hp, _, hC⟩ := hC
  have hsum : 0 ≤ ∑ k : Fin r, p k * binaryWitness (mapAtom (f k)) :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (hp k) (binaryWitness_mapAtom_nonneg (f k))
  have pull (c : ℝ) (g : Fin r → ℝ) :
      (∑ k : Fin r, p k * (c * g k)) = c * ∑ k : Fin r, p k * g k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have heq : binaryWitness C =
      ∑ k : Fin r, p k * binaryWitness (mapAtom (f k)) := by
    simp only [binaryWitness, hC, mapAtom]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [pull]
  rw [heq]
  exact hsum

/-- The witness evaluates to the exact affine obstruction for the source family. -/
theorem binaryWitness_coupling (t : ℝ) :
    binaryWitness (coupling t) = 1 + 3 * t := by
  norm_num [Fin.ext_iff, binaryWitness, coupling, correlation]
  ring

/-- A grand representation forces the sharp classical parameter bound. -/
theorem coupling_grand_lower_bound (t : ℝ) (h : IsGrand (coupling t)) :
    -(1 / 3 : ℝ) ≤ t := by
  have hw := binaryWitness_nonneg_of_grand (coupling t) h
  rw [binaryWitness_coupling] at hw
  linarith

/-- Two binary constant maps, one tail constant map, and six nonconstant maps. -/
def grandMap : Fin 9 → Point → Point :=
  ![![0, 0, 0], ![1, 1, 1], ![2, 2, 2],
    ![0, 0, 1], ![0, 1, 0], ![1, 0, 0],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- Exact weights of the nine atoms; the two constants detect the threshold. -/
noncomputable def grandWeight (t : ℝ) : Fin 9 → ℝ :=
  ![(1 + 3 * t) / 12, (1 + 3 * t) / 12, 1 / 3,
    (1 - t) / 12, (1 - t) / 12, (1 - t) / 12,
    (1 - t) / 12, (1 - t) / 12, (1 - t) / 12]

/-- The explicit atoms realize the entire array, not just selected marginals. -/
theorem coupling_eq_grand_atoms (t : ℝ) (a b x y : Point) :
    coupling t a b x y =
      ∑ k : Fin 9, grandWeight t k *
        (if grandMap k x = a ∧ grandMap k y = b then 1 else 0) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    dsimp [coupling, correlation, grandMap, grandWeight] <;> ring

/-- Above the cut threshold, all nine exact atom weights are probabilities. -/
theorem coupling_grand_of_lower_bound (t : ℝ)
    (ht : -(1 / 3 : ℝ) ≤ t) (ht' : t ≤ 1) : IsGrand (coupling t) := by
  refine ⟨9, grandWeight t, grandMap, ?_, ?_, coupling_eq_grand_atoms t⟩
  · intro k
    fin_cases k <;> norm_num [grandWeight] <;> linarith
  · norm_num [grandWeight, Fin.sum_univ_succ]
    ring

/-- Exact grand-coupling criterion on the full legal parameter interval. -/
theorem coupling_grand_iff (t : ℝ) (_ht : -1 ≤ t) (ht' : t ≤ 1) :
    IsGrand (coupling t) ↔ -(1 / 3 : ℝ) ≤ t :=
  ⟨coupling_grand_lower_bound t, fun h => coupling_grand_of_lower_bound t h ht'⟩

/-- The trine endpoint is not a shared random map, despite its legal marginals. -/
theorem trine_not_grand : ¬ IsGrand (coupling (-(1 / 2 : ℝ))) := by
  intro h
  have ht := coupling_grand_lower_bound (-(1 / 2 : ℝ)) h
  norm_num at ht

/-- Full frozen classical endpoint, restated without importing research contracts. -/
theorem classical_endpoint :
    (∀ t : ℝ, -1 ≤ t → t ≤ 1 → IsLegal (coupling t)) ∧
    (∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      (IsGrand (coupling t) ↔ -(1 / 3 : ℝ) ≤ t)) :=
  ⟨coupling_legal, coupling_grand_iff⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization
