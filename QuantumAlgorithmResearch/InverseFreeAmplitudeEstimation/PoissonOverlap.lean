import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonShift
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Actual finite Gram operators and overlap errors

The inner products use Euclidean Hilbert spaces, including rectangular
changing-dimension maps. The Poisson instance consumes the proved explicit
shift. No adaptive-oracle representation or query lower bound is assumed.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- Move a rectangular matrix across the actual Hilbert inner product. -/
theorem matrix_gram_inner
    {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A B : Matrix O I ℂ) (x y : EuclideanSpace ℂ I) :
    inner ℂ (A.toEuclideanLin x) (B.toEuclideanLin y) =
      inner ℂ x ((A.conjTranspose * B).toEuclideanLin y) := by
  rw [← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- The explicit forward shifts provide the overlap identity, not a premise. -/
theorem poissonForwardShift_inner
    (N : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x y : EuclideanSpace ℂ (Fin (N + 1))) :
    inner ℂ ((poissonForwardShift N (-ρ)).toEuclideanLin x)
      ((poissonForwardShift N ρ).toEuclideanLin y) =
    inner ℂ x y - (2 * (ρ : ℂ) ^ 2) *
      inner ℂ x ((emptyCounterProjector N).toEuclideanLin y) := by
  rw [matrix_gram_inner, poissonForwardShift_cross N ρ hρ0 hρ1]
  simp [Matrix.toEuclideanLin, inner_sub_right, inner_smul_right]

/-- Contractivity is derived from explicit projector identities. -/
theorem matrix_projector_norm_le
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hPid : P * P = P) (hPh : P.conjTranspose = P)
    (y : EuclideanSpace ℂ I) : ‖P.toEuclideanLin y‖ ≤ ‖y‖ := by
  have he : inner ℂ (P.toEuclideanLin y) (P.toEuclideanLin y) =
      inner ℂ y (P.toEuclideanLin y) := by
    rw [matrix_gram_inner, hPh, hPid]
  have hsq : ‖P.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ * ‖P.toEuclideanLin y‖ := by
    calc
      _ = (inner ℂ (P.toEuclideanLin y) (P.toEuclideanLin y)).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = (inner ℂ y (P.toEuclideanLin y)).re := congrArg Complex.re he
      _ ≤ ‖inner ℂ y (P.toEuclideanLin y)‖ := Complex.re_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  nlinarith [norm_nonneg y, norm_nonneg (P.toEuclideanLin y)]

/-- The perturbation estimate follows from the Gram identity and Cauchy--Schwarz. -/
theorem matrix_cross_overlap_error
    {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A B : Matrix O I ℂ) (P : Matrix I I ℂ) (ρ : ℝ)
    (hPid : P * P = P) (hPh : P.conjTranspose = P)
    (hcross : A.conjTranspose * B = (1 : Matrix I I ℂ) - (2 * (ρ : ℂ) ^ 2) • P)
    (x y : EuclideanSpace ℂ I) :
    ‖inner ℂ (A.toEuclideanLin x) (B.toEuclideanLin y) - inner ℂ x y‖ ≤
      2 * ρ ^ 2 * ‖x‖ * ‖y‖ := by
  rw [matrix_gram_inner, hcross]
  have he : inner ℂ x (((1 : Matrix I I ℂ) - (2 * (ρ : ℂ) ^ 2) • P).toEuclideanLin y) -
      inner ℂ x y = -(2 * (ρ : ℂ) ^ 2 * inner ℂ x (P.toEuclideanLin y)) := by
    simp [Matrix.toEuclideanLin, inner_sub_right, inner_smul_right]
  rw [he, norm_neg, norm_mul]
  have hn : ‖(2 : ℂ) * (ρ : ℂ) ^ 2‖ = 2 * ρ ^ 2 := by
    simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn]
  calc
    _ ≤ (2 * ρ ^ 2) * (‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (matrix_projector_norm_le P hPid hPh y) (norm_nonneg x)))
        (by positivity)
    _ = _ := by ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
