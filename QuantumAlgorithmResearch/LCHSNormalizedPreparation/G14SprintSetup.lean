module

public import Qatlib.Concepts.BlockEncoding.LCU
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact public-scale setup for the G14 successful corner

The four-label layout absorbs surplus mass into opposite identity branches.
All weights and signs are computed on rational inputs, even when a block
has zero coefficient mass. The square roots occur in the matrix semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP

/-- Real coefficients of the identity, imaginary Pauli, and real Pauli terms. -/
structure Coefficients where
  c₀ : ℚ
  c₁ : ℚ
  c₂ : ℚ
  deriving DecidableEq, Repr

/-- The rational mass before padding to the public scale. -/
def mass (c : Coefficients) : ℚ := |c.c₀| + |c.c₁| + |c.c₂|

/-- Compute the four exact rational weights for the fixed SELECT label order. -/
def weights (α : ℚ) (c : Coefficients) : Fin 4 → ℚ :=
  ![(α - |c.c₁| - |c.c₂| + c.c₀) / 2,
    (α - |c.c₁| - |c.c₂| - c.c₀) / 2, |c.c₁|, |c.c₂|]

/-- Every padded weight is nonnegative at any scale dominating the mass. -/
theorem weights_nonneg (α : ℚ) (c : Coefficients) (h : mass c ≤ α) (j : Fin 4) :
    0 ≤ weights α c j := by
  have h₀ := le_abs_self c.c₀
  have h₁ := neg_abs_le c.c₀
  unfold mass at h
  fin_cases j <;> simp [weights] <;> linarith

/-- The padded preparation has the same mass on every block. -/
theorem weights_sum (α : ℚ) (c : Coefficients) :
    ∑ j, weights α c j = α := by
  simp [weights, Fin.sum_univ_succ]
  ring

/-- The three rotation probabilities for the root, left child, and right child. -/
structure PreparationTree where
  root : ℚ
  left : ℚ
  right : ℚ
  deriving DecidableEq, Repr

/-- An empty child receives zero rotation probability through rational division by zero. -/
def preparationTree (α : ℚ) (c : Coefficients) : PreparationTree :=
  let w := weights α c
  ⟨(w 2 + w 3) / α, w 1 / (w 0 + w 1), w 3 / (w 2 + w 3)⟩

/-- Leaf probabilities obtained by applying one root and two child rotations to zero labels. -/
def treeProbabilities (tree : PreparationTree) : Fin 4 → ℚ :=
  ![(1 - tree.root) * (1 - tree.left), (1 - tree.root) * tree.left,
    tree.root * (1 - tree.right), tree.root * tree.right]

/-- A conditional split preserves both child masses, including when both are zero. -/
private theorem child_masses (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) * (1 - y / (x + y)) = x ∧ (x + y) * (y / (x + y)) = y := by
  by_cases hz : x + y = 0
  · have hx₀ : x = 0 := by linarith
    have hy₀ : y = 0 := by linarith
    simp [hx₀, hy₀]
  · have hm : (x + y) * (y / (x + y)) = y := by
      calc
        _ = y * ((x + y) / (x + y)) := by ring
        _ = y := by rw [div_self hz, mul_one]
    exact ⟨by rw [mul_sub, mul_one, hm]; ring, hm⟩

/-- The rational tree produces exactly the four padded leaf masses at the public scale. -/
theorem tree_probabilities (α : ℚ) (c : Coefficients) (hα : 0 < α) (h : mass c ≤ α) :
    treeProbabilities (preparationTree α c) = fun j => weights α c j / α := by
  let w := weights α c
  have hsum : w 0 + w 1 + (w 2 + w 3) = α := by
    simp [w, weights]
    ring
  have hleft : 1 - (w 2 + w 3) / α = (w 0 + w 1) / α := by
    calc
      _ = α / α - (w 2 + w 3) / α := by rw [div_self hα.ne']
      _ = (w 0 + w 1) / α := by
        rw [← sub_div, show α - (w 2 + w 3) = w 0 + w 1 by linarith]
  have hl := child_masses (w 0) (w 1) (weights_nonneg α c h 0) (weights_nonneg α c h 1)
  have hr := child_masses (w 2) (w 3) (weights_nonneg α c h 2) (weights_nonneg α c h 3)
  have hdiv (x y : ℚ) : (x / α) * y = (x * y) / α := by ring
  funext j
  fin_cases j
  · change (1 - (w 2 + w 3) / α) * (1 - w 1 / (w 0 + w 1)) = w 0 / α
    rw [hleft, hdiv, hl.1]
  · change (1 - (w 2 + w 3) / α) * (w 1 / (w 0 + w 1)) = w 1 / α
    rw [hleft, hdiv, hl.2]
  · change ((w 2 + w 3) / α) * (1 - w 3 / (w 2 + w 3)) = w 2 / α
    rw [hdiv, hr.1]
  · change ((w 2 + w 3) / α) * (w 3 / (w 2 + w 3)) = w 3 / α
    rw [hdiv, hr.2]

/-- A zero coefficient is assigned the positive phase. -/
def signedUnit (x : ℚ) : ℚ := if x < 0 then -1 else 1

/-- Multiplying the chosen phase by the magnitude recovers the signed coefficient. -/
theorem abs_mul_signedUnit (x : ℚ) : |x| * signedUnit x = x := by
  by_cases h : x < 0
  · simp [signedUnit, h, abs_of_neg h]
  · simp [signedUnit, h, abs_of_nonneg (le_of_not_gt h)]

/-- The square-root amplitudes of the padded preparation. -/
noncomputable def amplitudes (α : ℚ) (c : Coefficients) (j : Fin 4) : ℂ :=
  (Real.sqrt ((weights α c j / α : ℚ) : ℝ) : ℂ)

/-- The four branches carry their complete phases, including the imaginary Pauli phase. -/
noncomputable def selectBranches {I : Type*} [DecidableEq I] (c : Coefficients)
    (P Q : Matrix I I ℂ) : Fin 4 → Matrix I I ℂ :=
  ![1, -1, ((signedUnit c.c₁ : ℂ) * Complex.I) • P, (signedUnit c.c₂ : ℂ) • Q]

/-- The rescaled operator represented by the signed rational coefficients. -/
noncomputable def coefficientMatrix {I : Type*} [DecidableEq I] (c : Coefficients)
    (P Q : Matrix I I ℂ) : Matrix I I ℂ :=
  (c.c₀ : ℂ) • 1 + ((c.c₁ : ℂ) * Complex.I) • P + (c.c₂ : ℂ) • Q

/-- Each real amplitude contributes exactly its normalized rational weight. -/
theorem amplitude_weight (α : ℚ) (c : Coefficients) (hα : 0 < α) (h : mass c ≤ α)
    (j : Fin 4) : star (amplitudes α c j) * amplitudes α c j = (weights α c j / α : ℚ) := by
  have hs : 0 ≤ ((weights α c j / α : ℚ) : ℝ) := by
    exact_mod_cast div_nonneg (weights_nonneg α c h j) hα.le
  unfold amplitudes
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]
  norm_cast

/-- The padded amplitude vector is normalized even when the original mass is zero. -/
theorem amplitudes_normalized (α : ℚ) (c : Coefficients) (hα : 0 < α) (h : mass c ≤ α) :
    ∑ j, star (amplitudes α c j) * amplitudes α c j = 1 := by
  simp only [amplitude_weight α c hα h]
  have hm : (∑ j : Fin 4, weights α c j / α) = 1 := by
    rw [← Finset.sum_div, weights_sum, div_self hα.ne']
  exact_mod_cast hm

/-- The opposite identity branches cancel only the padding, leaving the original coefficient. -/
theorem coefficient_sum {I : Type*} [DecidableEq I] (α : ℚ) (c : Coefficients)
    (P Q : Matrix I I ℂ) :
    (∑ j, (weights α c j : ℂ) • selectBranches c P Q j) = coefficientMatrix c P Q := by
  have h₁ : (↑|c.c₁| : ℂ) * (signedUnit c.c₁ : ℂ) = c.c₁ := by
    exact_mod_cast abs_mul_signedUnit c.c₁
  have h₂ : (↑|c.c₂| : ℂ) * (signedUnit c.c₂ : ℂ) = c.c₂ := by
    exact_mod_cast abs_mul_signedUnit c.c₂
  have hid : weights α c 0 - weights α c 1 = c.c₀ := by
    simp [weights]
    ring
  have hid' : (weights α c 0 : ℂ) - (weights α c 1 : ℂ) = c.c₀ := by
    exact_mod_cast hid
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  change (weights α c 0 : ℂ) • (1 : Matrix I I ℂ) +
      ((weights α c 1 : ℂ) • (-1 : Matrix I I ℂ) +
        ((↑|c.c₁| : ℂ) • (((signedUnit c.c₁ : ℂ) * Complex.I) • P) +
          (↑|c.c₂| : ℂ) • ((signedUnit c.c₂ : ℂ) • Q))) = coefficientMatrix c P Q
  rw [smul_smul, ← mul_assoc, h₁, smul_smul, h₂, smul_neg,
    ← add_assoc, ← add_assoc, ← sub_eq_add_neg, ← sub_smul, hid']
  rfl

/-- The successful corner of the ideal preparation and phased SELECT has exactly the public
normalization on the data space. -/
theorem padded_corner {I : Type*} [Fintype I] [DecidableEq I] (α : ℚ) (c : Coefficients)
    (P Q : Matrix I I ℂ) (hα : 0 < α) (h : mass c ≤ α) :
    compress (prepareLift (amplitudes α c)) (select (selectBranches c P Q))
      (prepareLift (amplitudes α c)) = (α : ℂ)⁻¹ • coefficientMatrix c P Q := by
  rw [prepare_select_compress, ← coefficient_sum α c P Q]
  simp only [lcuMatrix, amplitude_weight α c hα h, Finset.smul_sum,
    div_eq_mul_inv, Rat.cast_mul, Rat.cast_inv, smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (weights α c j : ℂ)]

/-- For a listed family, every diagonal block has the same public normalization and
off-diagonal label entries vanish. -/
theorem padded_coherent_corner {J I : Type*} [DecidableEq J] [Fintype I] [DecidableEq I]
    (α : ℚ) (c : J → Coefficients) (P Q : J → Matrix I I ℂ)
    (hα : 0 < α) (h : ∀ j, mass (c j) ≤ α) :
    select (fun j => compress (prepareLift (amplitudes α (c j)))
      (select (selectBranches (c j) (P j) (Q j))) (prepareLift (amplitudes α (c j)))) =
      (α : ℂ)⁻¹ • select (fun j => coefficientMatrix (c j) (P j) (Q j)) := by
  ext ⟨j, i⟩ ⟨k, l⟩
  by_cases hSame : j = k
  · subst k
    simpa [select] using congrArg (fun M : Matrix I I ℂ => M i l)
      (padded_corner α (c j) (P j) (Q j) hα (h j))
  · simp [select, hSame]

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
