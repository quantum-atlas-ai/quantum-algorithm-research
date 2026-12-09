import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AliasData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Explicit mass-coordinate Q1 rotations

The square-root formulae for the interpolation column imply orthogonality and
identify the rotated stiffness symbol. No matrix identity or spectral property
is assumed. The mass-ratio theorem connects the same column to the mass norms
of the original, unnormalized Fourier columns. Both endpoint cosines are kept;
none of these proofs divides by the coarse stiffness symbol.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- The square of the first mass-normalized interpolation coefficient. -/
theorem q1_p_plus_sq (c : ℝ) (h0 : 0 ≤ c) (_h1 : c ≤ 1) :
    q1PPlus c ^ 2 = (1 + c) ^ 2 * (2 + c) / (4 * (1 + 2 * c ^ 2)) := by
  have hD : 0 < 1 + 2 * c ^ 2 := by positivity
  have hA : 0 ≤ (2 + c) / (1 + 2 * c ^ 2) :=
    div_nonneg (by linarith) hD.le
  rw [q1PPlus, mul_pow, Real.sq_sqrt hA]
  field_simp [hD.ne']; ring

/-- The square of the second mass-normalized interpolation coefficient. -/
theorem q1_p_minus_sq (c : ℝ) (_h0 : 0 ≤ c) (h1 : c ≤ 1) :
    q1PMinus c ^ 2 = (1 - c) ^ 2 * (2 - c) / (4 * (1 + 2 * c ^ 2)) := by
  have hD : 0 < 1 + 2 * c ^ 2 := by positivity
  have hA : 0 ≤ (2 - c) / (1 + 2 * c ^ 2) :=
    div_nonneg (by linarith) hD.le
  rw [q1PMinus, mul_pow, Real.sq_sqrt hA]
  field_simp [hD.ne']; ring

/-- The explicit interpolation column has unit Euclidean norm. -/
theorem q1_p_norm_sq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    q1PPlus c ^ 2 + q1PMinus c ^ 2 = 1 := by
  have hD : 0 < 1 + 2 * c ^ 2 := by positivity
  rw [q1_p_plus_sq c h0 h1, q1_p_minus_sq c h0 h1]
  field_simp [hD.ne']; ring

/-- The product retains the sign dictated by the nonnegative square roots. -/
theorem q1_p_product (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    q1PPlus c * q1PMinus c =
      (1 - c ^ 2) * Real.sqrt (4 - c ^ 2) / (4 * (1 + 2 * c ^ 2)) := by
  have hc2 : c ^ 2 ≤ 1 := (sq_le_one_iff₀ h0).2 h1
  have hD : 0 < 1 + 2 * c ^ 2 := by positivity
  have hE : 0 < 4 - c ^ 2 := by linarith
  have hA : 0 ≤ (2 + c) / (1 + 2 * c ^ 2) :=
    div_nonneg (by linarith) hD.le
  have hfrac :
      ((2 + c) / (1 + 2 * c ^ 2)) * ((2 - c) / (1 + 2 * c ^ 2)) =
        (4 - c ^ 2) / (1 + 2 * c ^ 2) ^ 2 := by
    field_simp [hD.ne']; ring
  have hroot :
      Real.sqrt ((2 + c) / (1 + 2 * c ^ 2)) *
          Real.sqrt ((2 - c) / (1 + 2 * c ^ 2)) =
        Real.sqrt (4 - c ^ 2) / (1 + 2 * c ^ 2) := by
    rw [← Real.sqrt_mul hA, hfrac, Real.sqrt_div hE.le, Real.sqrt_sq hD.le]
  calc
    q1PPlus c * q1PMinus c =
        ((1 + c) * (1 - c) / 4) *
          (Real.sqrt ((2 + c) / (1 + 2 * c ^ 2)) *
            Real.sqrt ((2 - c) / (1 + 2 * c ^ 2))) := by
      unfold q1PPlus q1PMinus
      ring
    _ = (1 - c ^ 2) * Real.sqrt (4 - c ^ 2) / (4 * (1 + 2 * c ^ 2)) := by
      rw [hroot]
      field_simp [hD.ne']; ring

/-- The actual explicit coarse/detail matrix is orthogonal on both sides. -/
theorem q1_rotation_orthogonal (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (q1Rotation c).transpose * q1Rotation c = 1 ∧
      q1Rotation c * (q1Rotation c).transpose = 1 := by
  have hn := q1_p_norm_sq c h0 h1
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [q1Rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [hn]

private theorem q1_rotation_entries (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (q1Lambda c * q1PPlus c ^ 2 + q1Lambda (-c) * q1PMinus c ^ 2 =
      3 * (1 - c ^ 2) / (1 + 2 * c ^ 2)) ∧
    ((q1Lambda (-c) - q1Lambda c) * q1PPlus c * q1PMinus c =
      (3 * (1 - c ^ 2) / (1 + 2 * c ^ 2)) * (3 * c / Real.sqrt (4 - c ^ 2))) ∧
    (q1Lambda c * q1PMinus c ^ 2 + q1Lambda (-c) * q1PPlus c ^ 2 =
      12 * (1 + 2 * c ^ 2) / (4 - c ^ 2) +
        (3 * (1 - c ^ 2) / (1 + 2 * c ^ 2)) *
          (3 * c / Real.sqrt (4 - c ^ 2)) ^ 2) := by
  have hc2 : c ^ 2 ≤ 1 := (sq_le_one_iff₀ h0).2 h1
  have hD : 0 < 1 + 2 * c ^ 2 := by positivity
  have hE : 0 < 4 - c ^ 2 := by linarith
  have hp : 2 + c ≠ 0 := by linarith
  have hm : 2 - c ≠ 0 := by linarith
  have hdiff : q1Lambda (-c) - q1Lambda c = 36 * c / (4 - c ^ 2) := by
    simp only [q1Lambda, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [hp, hm, hE.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [q1_p_plus_sq c h0 h1, q1_p_minus_sq c h0 h1]
    simp only [q1Lambda, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [hp, hm, hD.ne']; ring
  · calc
      (q1Lambda (-c) - q1Lambda c) * q1PPlus c * q1PMinus c =
          (36 * c / (4 - c ^ 2)) *
            ((1 - c ^ 2) * Real.sqrt (4 - c ^ 2) / (4 * (1 + 2 * c ^ 2))) := by
        rw [mul_assoc, hdiff, q1_p_product c h0 h1]
      _ = (9 * c * (1 - c ^ 2) / (1 + 2 * c ^ 2)) *
          (Real.sqrt (4 - c ^ 2) / (4 - c ^ 2)) := by
        field_simp [hD.ne', hE.ne']; ring
      _ = (9 * c * (1 - c ^ 2) / (1 + 2 * c ^ 2)) *
          (1 / Real.sqrt (4 - c ^ 2)) := by
        rw [Real.sqrt_div_self']
      _ = (3 * (1 - c ^ 2) / (1 + 2 * c ^ 2)) *
          (3 * c / Real.sqrt (4 - c ^ 2)) := by ring
  · rw [q1_p_minus_sq c h0 h1, q1_p_plus_sq c h0 h1,
      div_pow, Real.sq_sqrt hE.le]
    simp only [q1Lambda, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [hp, hm, hD.ne', hE.ne']; ring

/-- Rotation of the actual diagonal fine symbol yields the stated coarse/detail
entries, including both endpoint cosines and without dividing by `t`. -/
theorem q1_rotation_symbol (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (q1Rotation c).transpose * Matrix.diagonal ![q1Lambda c, q1Lambda (-c)] *
      q1Rotation c = q1RotatedSymbol c := by
  obtain ⟨h00, h01, h11⟩ := q1_rotation_entries c h0 h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q1Rotation, q1RotatedSymbol, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [h00, h01, h11]

/-- Mass normalization of the raw interpolation coefficients gives exactly the
same explicit interpolation column used in the rotation. -/
theorem q1_mass_ratio (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ((1+c)/2) * Real.sqrt ((2+c)/3) / Real.sqrt ((1+2*c^2)/3) = q1PPlus c ∧
      ((1-c)/2) * Real.sqrt ((2-c)/3) / Real.sqrt ((1+2*c^2)/3) = q1PMinus c := by
  have hD : 0 < 1 + 2 * c ^ 2 := by positivity
  have hratio (a : ℝ) (ha : 0 ≤ a) :
      Real.sqrt (a / 3) / Real.sqrt ((1 + 2 * c ^ 2) / 3) =
        Real.sqrt (a / (1 + 2 * c ^ 2)) := by
    rw [← Real.sqrt_div (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 3))]
    congr 1
    field_simp [hD.ne']
  constructor
  · rw [q1PPlus, mul_div_assoc, hratio (2 + c) (by linarith)]
  · rw [q1PMinus, mul_div_assoc, hratio (2 - c) (by linarith)]

end QuantumAlgorithmResearch.RitzQuantumAccess
