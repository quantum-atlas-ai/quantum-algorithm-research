module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalRelativeColumn

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalRelativeColumn
open scoped Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The entrywise spin-flip estimate for the actual exponential gives a
survival floor and a normalized vector error without division by the
diagonal attenuation. -/
theorem actual_basis_ray_of_spin_majorant {V : Type} [Fintype V] [DecidableEq V]
    (G : Matrix (V → Bool) (V → Bool) ℂ) (T E u : ℝ) (z : V → Bool)
    (hentry : ∀ y, ‖NormedSpace.exp (T • G) y z -
      (if y = z then (Real.exp (-T * E) : ℂ) else 0)‖ ≤
        Real.exp (-T * E) * spinFlipEnvelope u z y)
    (hsmall : Real.sqrt (Real.exp (2 * (Fintype.card V : ℝ) * u ^ 2) - 1) < 1) :
    let K : Matrix (V → Bool) (V → Bool) ℂ := NormedSpace.exp (T • G)
    let d := Real.exp (-T * E)
    let η := Real.sqrt (Real.exp (2 * (Fintype.card V : ℝ) * u ^ 2) - 1)
    d * (1 - η) ≤ ‖stateVector (K *ᵥ Ket z)‖ ∧
    ‖NormedSpace.normalize (stateVector (K *ᵥ Ket z)) - stateVector (Ket z)‖ ≤ 2 * η := by
  dsimp only
  let K : Matrix (V → Bool) (V → Bool) ℂ := NormedSpace.exp (T • G)
  let d := Real.exp (-T * E)
  let η := Real.sqrt (Real.exp (2 * (Fintype.card V : ℝ) * u ^ 2) - 1)
  let y := stateVector (K *ᵥ Ket z)
  let x := (d : ℂ) • stateVector (Ket z)
  change d * (1 - η) ≤ ‖y‖ ∧
    ‖NormedSpace.normalize y - stateVector (Ket z)‖ ≤ 2 * η
  have hd : 0 < d := Real.exp_pos _
  have hunit : ‖stateVector (Ket z)‖ = 1 :=
    (normalized_iff_stateVector_norm _).mp (normalized_ket z)
  have hx : ‖x‖ = d := by
    simp only [x, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, hunit, mul_one]
  have herr : ‖y - x‖ ≤ d * η := relative_column_norm_le K u d hd.le z hentry
  have hgap : d * η < ‖x‖ := by
    rw [hx]
    exact mul_lt_of_lt_one_right hd hsmall
  have hnorm := (normalize_error_of_gap herr hgap).2
  have hxNorm : NormedSpace.normalize x = stateVector (Ket z) := by
    change NormedSpace.normalize (d • stateVector (Ket z)) = _
    rw [NormedSpace.normalize_smul_of_pos hd]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one hunit
  have hcancel : 2 * (d * η) / d = 2 * η := by field_simp [hd.ne']
  constructor
  · have ht := (norm_sub_norm_le x y).trans (by simpa only [norm_sub_rev] using herr)
    rw [hx] at ht
    linarith [mul_sub d 1 η]
  · simpa only [hx, hxNorm, hcancel] using hnorm

/-- The finite-time adjoint bound for a post-source modification controls
the normalized outputs of the actual exponential on any nonzero input. -/
theorem actual_exponential_postsource_stability {I : Type} [Fintype I] [DecidableEq I]
    (G W : Matrix I I ℂ) (T δ : ℝ) (hδ : δ < 1) (ψ : QState I) (hψ : ψ ≠ 0)
    (htransport : ‖NormedSpace.exp (T • G) * (W - 1) *
      NormedSpace.exp ((-T) • G)‖ ≤ δ) :
    let K : Matrix I I ℂ := NormedSpace.exp (T • G)
    let x := stateVector (K *ᵥ ψ)
    let y := stateVector (K *ᵥ (W *ᵥ ψ))
    (1 - δ) * ‖x‖ ≤ ‖y‖ ∧
    ‖NormedSpace.normalize y - NormedSpace.normalize x‖ ≤ 2 * δ := by
  dsimp only
  let K : Matrix I I ℂ := NormedSpace.exp (T • G)
  let J : Matrix I I ℂ := NormedSpace.exp ((-T) • G)
  have hJK : J * K = 1 := by
    dsimp only [J, K]
    rw [neg_smul, ← Matrix.exp_add_of_commute _ _ ((Commute.refl (T • G)).neg_left),
      neg_add_cancel, NormedSpace.exp_zero]
  have hx : stateVector (K *ᵥ ψ) ≠ 0 := by
    intro hz
    have hz' := (stateVector_eq_zero_iff _).mp hz
    apply hψ
    calc
      ψ = J *ᵥ (K *ᵥ ψ) := by rw [Matrix.mulVec_mulVec, hJK, Matrix.one_mulVec]
      _ = 0 := by rw [hz', Matrix.mulVec_zero]
  have hA : (K * (W - 1) * J) * K = K * (W - 1) := by
    rw [Matrix.mul_assoc (K * (W - 1)), hJK, Matrix.mul_one]
  exact normalized_postsource_of_relative_transport (K * (W - 1) * J) K W δ hδ
    htransport hA ψ hx

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
