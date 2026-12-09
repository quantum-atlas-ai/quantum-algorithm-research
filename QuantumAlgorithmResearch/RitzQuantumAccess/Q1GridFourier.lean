import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Exact Fourier columns of the assembled periodic Q1 grid

The identities below start with the nodal mass, stiffness, and interpolation
matrices. The eight-node pair has frequencies one and five, so its interpolation
is genuinely coupled after mass normalization. These selected columns do not
constitute a proof of the full-grid Fourier decomposition or quantum access.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- The eighth-root cosine has the exact square used in the grid identities. -/
theorem q1_grid_gamma_sq : q1GridGamma ^ 2 = (1 : ℝ) / 2 := by
  dsimp [q1GridGamma]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem q1_grid_gamma_nonneg : 0 ≤ q1GridGamma := by
  exact div_nonneg (Real.sqrt_nonneg 2) (by norm_num)

theorem q1_grid_gamma_le_one : q1GridGamma ≤ 1 := by
  nlinarith [q1_grid_gamma_sq, q1_grid_gamma_nonneg]

theorem q1_grid_gamma_ne_one : q1GridGamma ≠ 1 := by
  intro h
  have hs := q1_grid_gamma_sq
  rw [h] at hs
  norm_num at hs

/-- The actual eight-node mass matrix on frequency one. -/
theorem q1_grid_mass8_plus :
    q1GridMass 8 *ᵥ q1Wave8Plus =
      ((2 + (q1GridGamma : ℂ)) / 24) • q1Wave8Plus := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [q1GridMass, q1Wave8Plus, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] <;> nlinarith [q1_grid_gamma_sq]

/-- The actual eight-node mass matrix on the frequency-five alias. -/
theorem q1_grid_mass8_minus :
    q1GridMass 8 *ᵥ q1Wave8Minus =
      ((2 - (q1GridGamma : ℂ)) / 24) • q1Wave8Minus := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [q1GridMass, q1Wave8Minus, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] <;> nlinarith [q1_grid_gamma_sq]

/-- The actual eight-node stiffness matrix on frequency one. -/
theorem q1_grid_stiffness8_plus :
    q1GridStiffness 8 *ᵥ q1Wave8Plus =
      (16 * (1 - (q1GridGamma : ℂ))) • q1Wave8Plus := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [q1GridStiffness, q1Wave8Plus, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [q1_grid_gamma_sq]

/-- The actual eight-node stiffness matrix on frequency five. -/
theorem q1_grid_stiffness8_minus :
    q1GridStiffness 8 *ᵥ q1Wave8Minus =
      (16 * (1 + (q1GridGamma : ℂ))) • q1Wave8Minus := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [q1GridStiffness, q1Wave8Minus, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [q1_grid_gamma_sq]

/-- The four-node coarse mass eigenvector. -/
theorem q1_grid_mass4_wave :
    q1GridMass 4 *ᵥ q1Wave4 = (1 / 6 : ℂ) • q1Wave4 := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [q1GridMass, q1Wave4, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

/-- The four-node coarse stiffness eigenvector. -/
theorem q1_grid_stiffness4_wave :
    q1GridStiffness 4 *ᵥ q1Wave4 = (8 : ℂ) • q1Wave4 := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [q1GridStiffness, q1Wave4, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im]

/-- Actual nodal interpolation, rather than an assumed Fourier alias oracle. -/
theorem q1_grid_interpolation8_alias :
    q1GridInterpolation 4 *ᵥ q1Wave4 =
      ((1 + (q1GridGamma : ℂ)) / 2) • q1Wave8Plus +
        ((1 - (q1GridGamma : ℂ)) / 2) • q1Wave8Minus := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [q1GridInterpolation, q1Wave4, q1Wave8Plus, q1Wave8Minus,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    nlinarith [q1_grid_gamma_sq]

/-- Unnormalized Euclidean Gram identities for both fine-grid columns. -/
theorem q1_grid_wave8_gram :
    dotProduct (star q1Wave8Plus) q1Wave8Plus = 8 ∧
      dotProduct (star q1Wave8Minus) q1Wave8Minus = 8 ∧
      dotProduct (star q1Wave8Plus) q1Wave8Minus = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    norm_num [q1Wave8Plus, q1Wave8Minus, dotProduct, Fin.sum_univ_succ,
      Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;> nlinarith [q1_grid_gamma_sq]

/-- The corresponding coarse column has Euclidean norm squared four. -/
theorem q1_grid_wave4_gram : dotProduct (star q1Wave4) q1Wave4 = 4 := by
  apply Complex.ext <;>
    norm_num [q1Wave4, dotProduct, Fin.sum_univ_succ, Pi.star_apply,
      Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]

/-- The explicit plus column is the positive primitive-eighth-root plane wave. -/
theorem q1_grid_wave8_plus_power (j : Fin 8) :
    q1Wave8Plus j =
      ((q1GridGamma : ℂ) + (q1GridGamma : ℂ) * Complex.I) ^ j.val := by
  have h3 : q1GridGamma ^ 3 = q1GridGamma / 2 := by
    calc
      q1GridGamma ^ 3 = q1GridGamma ^ 2 * q1GridGamma := by ring
      _ = q1GridGamma / 2 := by rw [q1_grid_gamma_sq]; ring
  have h4 : q1GridGamma ^ 4 = (1 : ℝ) / 4 := by
    calc
      q1GridGamma ^ 4 = (q1GridGamma ^ 2) ^ 2 := by ring
      _ = (1 : ℝ) / 4 := by rw [q1_grid_gamma_sq]; norm_num
  have h5 : q1GridGamma ^ 5 = q1GridGamma / 4 := by
    calc
      q1GridGamma ^ 5 = q1GridGamma ^ 4 * q1GridGamma := by ring
      _ = q1GridGamma / 4 := by rw [h4]; ring
  have h6 : q1GridGamma ^ 6 = (1 : ℝ) / 8 := by
    calc
      q1GridGamma ^ 6 = (q1GridGamma ^ 2) ^ 3 := by ring
      _ = (1 : ℝ) / 8 := by rw [q1_grid_gamma_sq]; norm_num
  have h7 : q1GridGamma ^ 7 = q1GridGamma / 8 := by
    calc
      q1GridGamma ^ 7 = q1GridGamma ^ 6 * q1GridGamma := by ring
      _ = q1GridGamma / 8 := by rw [h6]; ring
  fin_cases j <;> apply Complex.ext <;>
    norm_num [q1Wave8Plus, pow_succ, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> norm_num [q1_grid_gamma_sq, h3, h4, h5, h6, h7]

/-- The minus column differs on precisely the odd fine-grid nodes. -/
theorem q1_grid_wave8_minus_alias (j : Fin 8) :
    q1Wave8Minus j = (-1 : ℂ) ^ j.val * q1Wave8Plus j := by
  fin_cases j <;>
    norm_num [q1Wave8Minus, q1Wave8Plus] <;> ring

end QuantumAlgorithmResearch.RitzQuantumAccess
