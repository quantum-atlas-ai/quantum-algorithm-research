module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# Rotated two-mode inverse instances

The right Gram entries, fixed endpoint observation,
and normalized witness of the rotated head and tail block.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

/-- The two columns of a rotated diagonal tail block have the original right Gram matrix. -/
theorem rotatedRightGram (s c z : ℝ) (unitCircle : c ^ 2 + z ^ 2 = 1) :
    c ^ 2 + (-z) ^ 2 = 1 ∧
      c * (z * s) + (-z) * (c * s) = 0 ∧
      (z * s) ^ 2 + (c * s) ^ 2 = s ^ 2 := by
  refine ⟨?_, by ring, ?_⟩
  · simpa only [neg_sq] using unitCircle
  · calc
      (z * s) ^ 2 + (c * s) ^ 2 = (c ^ 2 + z ^ 2) * s ^ 2 := by ring
      _ = s ^ 2 := by rw [unitCircle, one_mul]

/-- The rough endpoint has the same fixed observed vector as the matrix-rotation family. -/
theorem rotatedEndpoint (B s c z a : ℝ)
    (unitCircle : c ^ 2 + z ^ 2 = 1) (tail : s * a = B * z) :
    c * (B * c) + (z * s) * a = B ∧
      (-z) * (B * c) + (c * s) * a = 0 := by
  constructor
  · calc
      c * (B * c) + (z * s) * a = c * (B * c) + z * (s * a) := by ring
      _ = B * (c ^ 2 + z ^ 2) := by rw [tail]; ring
      _ = B := by rw [unitCircle, mul_one]
  · calc
      (-z) * (B * c) + (c * s) * a = (-z) * (B * c) + c * (s * a) := by ring
      _ = 0 := by rw [tail]; ring

/-- The off-diagonal witness separates the rough endpoint from the head-only state. -/
theorem endpointWitness (B h a : ℝ) (BPos : 0 < B)
    (headLower : B / 2 ≤ h) (headUpper : h ≤ B)
    (tailNonneg : 0 ≤ a) (tailUpper : a ≤ B) :
    a / (2 * B) ≤ (2 * h * a) / (h ^ 2 + a ^ 2) := by
  have hPos : 0 < h := by linarith
  have energyPos : 0 < h ^ 2 + a ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hPos 2) (sq_nonneg a)
  have hSq : h ^ 2 ≤ B ^ 2 := by
    simpa only [pow_two] using mul_le_mul headUpper headUpper hPos.le BPos.le
  have aSq : a ^ 2 ≤ B ^ 2 := by
    simpa only [pow_two] using mul_le_mul tailUpper tailUpper tailNonneg BPos.le
  have bound : h ^ 2 + a ^ 2 ≤ (2 * h) * (2 * B) := by
    have hB := mul_le_mul_of_nonneg_right headLower BPos.le
    nlinarith
  apply (div_le_div_iff₀ (by linarith : 0 < 2 * B) energyPos).2
  calc
    a * (h ^ 2 + a ^ 2) ≤ a * ((2 * h) * (2 * B)) :=
      mul_le_mul_of_nonneg_left bound tailNonneg
    _ = (2 * h * a) * (2 * B) := by ring

end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
