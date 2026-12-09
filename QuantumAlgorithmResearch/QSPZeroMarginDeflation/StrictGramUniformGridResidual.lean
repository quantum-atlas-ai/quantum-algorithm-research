import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramUniformGrid
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! The exact original complement turns a uniform approximation into the same
circle residual and induced-2-norm completion defect. No positive floor is used. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem residual_from_uniform (p x y : ℂ) (e : ℝ)
    (he : 0 ≤ e) (hid : ‖p‖^2+‖y‖^2=1) (herr : ‖x-y‖≤e) :
    |‖p‖^2+‖x‖^2-1| ≤ e*(2+e) := by
  have habs : |‖x‖-‖y‖| ≤ e := (abs_norm_sub_norm_le x y).trans herr
  have hy : ‖y‖ ≤ 1 := by nlinarith only [hid, norm_nonneg y, sq_nonneg ‖p‖]
  have hd : ‖x‖-‖y‖ ≤ e := (le_abs_self _).trans habs
  have hsum : ‖x‖+‖y‖ ≤ 2+e := by linarith only [hy,hd]
  have heq : ‖p‖^2+‖x‖^2-1 = (‖x‖-‖y‖)*(‖x‖+‖y‖) := by nlinarith only [hid]
  rw [heq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  exact mul_le_mul habs hsum (add_nonneg (norm_nonneg x) (norm_nonneg y)) he

/-- G486: same original-input, zero-floor returned polynomial over the whole circle. -/
theorem strict_gram_uniform_grid_residual : ∀ (d u t : ℕ) (p : Fin (d + 1) → ℂ), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  let k := strictGramUniformGrid d u t
  let out := strictGramUniformOutput p u t
  2 ^ k ≤ 1048576 * (d + 1) * (4 * (d + 1).size + u + t + 7) * 2 ^ ((u + 2) / 2) ∧
  out.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual (generalFloorInput p) out z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput p) out z)ᴴ * circleCompletion (generalFloorInput p) out z - 1‖ ≤
      1 / (2 : ℝ) ^ t) := by
  intro d u t p hd hP
  obtain ⟨Q,_hQd,_hQre,_hQim,_hQclosed,hQcircle,hall⟩ :=
    strict_gram_uniform_grid_common_factor d u p hd hP
  have hout := hall t
  have hg := strict_gram_uniform_grid_size d u t
  let e := 1/(2 : ℝ)^(t+2)
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have he1 : e ≤ 1 :=
    (div_le_one (by positivity : 0 < (2 : ℝ)^(t+2))).mpr (one_le_pow₀ (by norm_num))
  have heq : 4*e = 1/(2 : ℝ)^t := by
    dsimp only [e]
    rw [pow_add]
    norm_num
    ring
  have hbudget : e*(2+e) ≤ 1/(2 : ℝ)^t := by
    rw [← heq]
    nlinarith only [he,he1]
  refine ⟨hg.2.2,hout.1,?_⟩
  intro z hz
  have hb := residual_from_uniform ((generalFloorInput p).eval z)
    ((strictGramUniformOutput p u t).eval z) (Q.eval z) e he (hQcircle z hz) (hout.2 z hz)
  have hres : circleResidual (generalFloorInput p) (strictGramUniformOutput p u t) z ≤ 1/(2 : ℝ)^t :=
    hb.trans hbudget
  exact ⟨hres,(circleCompletion_unitarity_defect_eq_residual _ _ _).trans_le hres⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
