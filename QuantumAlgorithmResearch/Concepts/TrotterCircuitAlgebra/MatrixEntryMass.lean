module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section
/-! General matrix/word/finite-sum endpoints extracted from a mixed research
file with complete original hypotheses, constants and signed/empty cases. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterConnectedIsingResearch

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Auxiliary absolute entry mass; the spin error still uses L2 operator norm. -/
def entryMass {I : Type*} [Fintype I] (K : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, |K i j|

variable {I J : Type*} [Fintype I] [Fintype J]

theorem entryMass_nonneg (K : Matrix I I ℝ) : 0 ≤ entryMass K :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem entryMass_sub_le (K L : Matrix I I ℝ) :
    entryMass (K-L) ≤ entryMass K + entryMass L := by
  simp only [entryMass, Matrix.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => abs_sub _ _))

theorem entryMass_smul (c : ℝ) (K : Matrix I I ℝ) :
    entryMass (c • K) = |c| * entryMass K := by
  simp [entryMass, Matrix.smul_apply, abs_mul, Finset.mul_sum]

/-- Separate the shared matrix index before applying a column/row budget. -/
theorem entryMass_mul_le (K B : Matrix I I ℝ) :
    entryMass (K*B) ≤ ∑ k, (∑ i, |K i k|) * (∑ j, |B k j|) := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, |K i k| * |B k j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, abs_mul] using!
        (Finset.abs_sum_le_sum_abs (fun k => K i k * B k j) Finset.univ)
    _ = ∑ i, ∑ k, ∑ j, |K i k| * |B k j| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, |K i k| * |B k j| := Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- A whole family multiplies with its aggregate column budget. -/
theorem sum_entryMass_mul_le (K : J → Matrix I I ℝ) (B : Matrix I I ℝ)
    (C : ℝ) (hcol : ∀ k, ∑ a, ∑ i, |K a i k| ≤ C) :
    ∑ a, entryMass (K a * B) ≤ C * entryMass B := by
  calc
    _ ≤ ∑ a, ∑ k, (∑ i, |K a i k|) * (∑ j, |B k j|) :=
      Finset.sum_le_sum (fun a _ => entryMass_mul_le (K a) B)
    _ = ∑ k, (∑ a, ∑ i, |K a i k|) * (∑ j, |B k j|) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ k, C * (∑ j, |B k j|) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (hcol k)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    _ = _ := by simp only [entryMass, Finset.mul_sum]

/-- Right multiplication uses the aggregate row budget of the same family. -/
theorem sum_entryMass_mul_right_le (K : J → Matrix I I ℝ) (B : Matrix I I ℝ)
    (C : ℝ) (hrow : ∀ k, ∑ a, ∑ j, |K a k j| ≤ C) :
    ∑ a, entryMass (B * K a) ≤ C * entryMass B := by
  calc
    _ ≤ ∑ a, ∑ k, (∑ i, |B i k|) * (∑ j, |K a k j|) :=
      Finset.sum_le_sum (fun a _ => entryMass_mul_le B (K a))
    _ = ∑ k, (∑ a, ∑ j, |K a k j|) * (∑ i, |B i k|) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum, mul_comm]
    _ ≤ ∑ k, C * (∑ i, |B i k|) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (hrow k)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

/-- One summed adjoint step costs twice the aggregate row/column mass. -/
theorem sum_entryMass_comm_le (K : J → Matrix I I ℝ) (B : Matrix I I ℝ)
    (C : ℝ) (hcol : ∀ k, ∑ a, ∑ i, |K a i k| ≤ C)
    (hrow : ∀ k, ∑ a, ∑ j, |K a k j| ≤ C) :
    ∑ a, entryMass (K a * B - B * K a) ≤ 2*C * entryMass B := by
  calc
    _ ≤ ∑ a, (entryMass (K a * B) + entryMass (B * K a)) :=
      Finset.sum_le_sum (fun a _ => entryMass_sub_le _ _)
    _ = (∑ a, entryMass (K a * B)) + ∑ a, entryMass (B * K a) :=
      Finset.sum_add_distrib
    _ ≤ C*entryMass B + C*entryMass B := add_le_add
      (sum_entryMass_mul_le K B C hcol) (sum_entryMass_mul_right_le K B C hrow)
    _ = _ := by ring

end TrotterConnectedIsingResearch
