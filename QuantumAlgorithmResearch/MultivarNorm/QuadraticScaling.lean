module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticFamilyFilter
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! # Explicit sufficient scaling, without claiming near-optimal normalization -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The scale is strictly positive, including the all-zero polynomial. -/
theorem quadratic_scale_pos (d xy yx : ℚ) : 0 < quadraticScale d xy yx := by
  unfold quadraticScale
  positivity

private theorem quadratic_check_of_bound (d xy yx : ℚ)
    (h : 64 * yx ^ 2 + 256 * xy ^ 2 + d ^ 2 + 1/8 ≤ 1) :
    quadraticCertificateCheck d xy yx = true := decide_eq_true h

/-- Every rational three-term input can be scaled into the executable certificate guard. -/
theorem quadratic_scaled_check (d xy yx : ℚ) :
    let β := quadraticScale d xy yx
    quadraticCertificateCheck (d/β) (xy/β) (yx/β) = true := by
  dsimp only
  generalize hB : quadraticScale d xy yx = B
  have hb : 0 < B := by rw [← hB]; exact quadratic_scale_pos d xy yx
  have hm : 8 * |yx| ≤ B/2 := by
    rw [← hB]
    unfold quadraticScale
    linarith only [abs_nonneg d, abs_nonneg xy, abs_nonneg yx]
  have hl : 16 * |xy| ≤ B/2 := by
    rw [← hB]
    unfold quadraticScale
    linarith only [abs_nonneg d, abs_nonneg xy, abs_nonneg yx]
  have hd : |d| ≤ B/2 := by
    rw [← hB]
    unfold quadraticScale
    linarith only [abs_nonneg d, abs_nonneg xy, abs_nonneg yx]
  have hms := (sq_le_sq₀ (by positivity : (0 : ℚ) ≤ 8 * |yx|)
    (by positivity : (0 : ℚ) ≤ B/2)).2 hm
  have hls := (sq_le_sq₀ (by positivity : (0 : ℚ) ≤ 16 * |xy|)
    (by positivity : (0 : ℚ) ≤ B/2)).2 hl
  have hds := (sq_le_sq₀ (abs_nonneg d) (by positivity : (0 : ℚ) ≤ B/2)).2 hd
  simp only [mul_pow, sq_abs, div_pow] at hms hls hds
  have hsum : 64 * yx ^ 2 + 256 * xy ^ 2 + d ^ 2 ≤ (3/4) * B ^ 2 := by
    nlinarith only [hms, hls, hds]
  have hscaled : 64 * (yx/B) ^ 2 + 256 * (xy/B) ^ 2 + (d/B) ^ 2 + 1/8 ≤ 1 := by
    calc
      _ = (64 * yx ^ 2 + 256 * xy ^ 2 + d ^ 2) / B ^ 2 + 1/8 := by ring
      _ ≤ 3/4 + 1/8 := add_le_add ((div_le_iff₀ (sq_pos_of_pos hb)).2 hsum) (le_refl (1/8 : ℚ))
      _ ≤ 1 := by norm_num
  exact quadratic_check_of_bound (d/B) (xy/B) (yx/B) hscaled

/-- The generated scaled coefficients encode exactly the original polynomial divided by β. -/
theorem quadratic_family_target_scale {S : Type} [Fintype S] [DecidableEq S]
    (d xy yx β : ℚ) (A : Bool → Matrix S S ℂ) :
    quadraticFamilyTarget (d/β) (xy/β) (yx/β) A =
      (β : ℂ)⁻¹ • quadraticFamilyTarget d xy yx A := by
  simp [quadraticFamilyTarget, div_eq_mul_inv, smul_add, smul_smul, mul_comm]

end QuantumAlgorithmResearch.MultivarNorm
