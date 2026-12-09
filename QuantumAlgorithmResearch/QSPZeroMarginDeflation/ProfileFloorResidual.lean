module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RootPerturbation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.LaurentPolys.CircleComplement

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! # Profile flooring without changing the original input polynomial

An approximation to the squared profile `H + η` is transported back to the
original `H`, then the boundary factor is multiplied back using the existing
root-perturbation theorem.  The input polynomial and the actual output filter
are unchanged.  The claims are residual and L2 unitarity-defect bounds, not
coherent factor closeness, canonical phase recovery, or an FFT producer.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

/-- A pointwise approximation to a bounded-radius complex reference gives
the corresponding squared-modulus error.  The reference
radius need not be one, as is necessary for a floored profile. -/
theorem squared_norm_error_of_norm_error (a b : ℂ) (K δ : ℝ)
    (hδ : 0 ≤ δ) (ha : ‖a‖ ≤ K) (he : ‖a - b‖ ≤ δ) :
    |‖b‖ ^ 2 - ‖a‖ ^ 2| ≤ 2 * K * δ + δ ^ 2 := by
  have hba : ‖b - a‖ ≤ δ := by
    rw [norm_sub_rev]
    exact he
  have hdiff : |‖b‖ - ‖a‖| ≤ δ := (abs_norm_sub_norm_le b a).trans hba
  have hb : ‖b‖ ≤ K + δ := by
    have hh := norm_le_norm_sub_add b a
    linarith
  rw [sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg b) (norm_nonneg a))]
  rw [mul_comm (‖b‖ + ‖a‖)]
  calc
    |‖b‖ - ‖a‖| * (‖b‖ + ‖a‖) ≤ δ * (‖b‖ + ‖a‖) :=
      mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg b) (norm_nonneg a))
    _ ≤ δ * (2 * K + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ
    _ = 2 * K * δ + δ ^ 2 := by ring

/-- The complete frozen G12 contract: approximation to `H + η` preserves
residual guarantees for the original `P` and the very same output filter.
The zero-floor and zero-bandwidth cases are not excluded. -/
theorem profile_floor_residual :
    ∀ (P R : Polynomial ℂ) (t s : ℂ) (H : ℂ → ℝ) (B ε η ρ : ℝ),
      ‖t‖ = 1 → ‖s‖ = 1 → ‖s - t‖ ≤ ρ →
      0 ≤ B → 0 ≤ ε → 0 ≤ η → 0 ≤ ρ →
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖z - t‖ ^ 2 * H z = 1) →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ H z ∧ H z ≤ B) →
      (∀ z : ℂ, ‖z‖ = 1 → |‖R.eval z‖ ^ 2 - (H z + η)| ≤ ε) →
      ∀ z : ℂ, ‖z‖ = 1 →
        circleResidual P ((X - C s) * R) z ≤ 4 * (ε + η) + 4 * B * ρ ∧
        ‖(circleCompletion P ((X - C s) * R) z)ᴴ *
          circleCompletion P ((X - C s) * R) z - 1‖ ≤ 4 * (ε + η) + 4 * B * ρ := by
  intro P R t s H B ε η ρ ht hs hst hB hε hη hρ hdef hH happ
  have happ' : ∀ z : ℂ, ‖z‖ = 1 → |‖R.eval z‖ ^ 2 - H z| ≤ ε + η := by
    intro z hz
    calc
      |‖R.eval z‖ ^ 2 - H z| = |(‖R.eval z‖ ^ 2 - (H z + η)) + η| := by
        congr 1
        ring
      _ ≤ |‖R.eval z‖ ^ 2 - (H z + η)| + |η| := abs_add_le _ _
      _ = |‖R.eval z‖ ^ 2 - (H z + η)| + η := by rw [abs_of_nonneg hη]
      _ ≤ ε + η := add_le_add (happ z hz) (le_refl η)
  exact root_profile_perturbation P R t s H B (ε + η) ρ
    ht hs hst hB (add_nonneg hε hη) hρ hdef hH happ'

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
