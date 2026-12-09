import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierOutput
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramUniformGrid
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! One canonical factor precedes all target precisions. Both the analytic
and finite-arithmetic errors concern the same actual zero-floor polynomial. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

theorem strict_finite_output_input (d u t : ℕ) (input : GaussianDyadicInput d) :
    gaussianArrayInput (strictFiniteOutput d u t input) =
      (strictFiniteFourierRun d (strictGramUniformGrid d u (t+2)) u (t+(d+1).size+4) input).output :=
  gaussian_array_input_materialize d _

private theorem arithmetic_budget (d k t : ℕ) :
    (d+1:ℕ)/(2:ℝ)^(t+(d+1).size+4+k) ≤ 1/(2:ℝ)^(t+4) := by
  have hsize : ((d+1:ℕ):ℝ) ≤ (2:ℝ)^(d+1).size := by exact_mod_cast (Nat.lt_size_self (d+1)).le
  have hm := mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ (2:ℝ)^(t+4))
  have hp : (2:ℝ)^(t+4)*(2:ℝ)^(d+1).size ≤ (2:ℝ)^(t+(d+1).size+4+k) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hm,hp]

/-- G503: actual finite arrays uniformly approximate one common canonical Q. -/
theorem strict_finite_common_factor : ∀ (d u : ℕ) (input : GaussianDyadicInput d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧ 0<(Q.eval 0).re ∧ (Q.eval 0).im=0 ∧
    (∀ z : ℂ, ‖z‖≤1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖^2+‖Q.eval z‖^2=1) ∧
    (∀ t : ℕ, (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (strictFiniteOutput d u t input)))).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode
        (gaussianArrayInput (strictFiniteOutput d u t input)))).eval z - Q.eval z‖ ≤ 1/(2:ℝ)^(t+2))) := by
  intro d u input hd hP
  obtain ⟨Q,hQd,hQre,hQim,hQclosed,hQcircle,hall⟩ :=
    strict_gram_uniform_grid_common_factor d u (gaussianDyadicDecode input) hd hP
  refine ⟨Q,hQd,hQre,hQim,hQclosed,hQcircle,?_⟩
  intro t
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  have hg := strict_gram_uniform_grid_size d u (t+2)
  have hfit : d+1 ≤ 2^k := by have h := hg.2.1; change 2*d<2^k at h; omega
  have hc := strict_finite_output_error d k u v input hfit hP
  rw [strict_finite_output_input]
  refine ⟨hc.1,?_⟩
  intro z hz
  have hnum := (hc.2.2 z hz).trans (arithmetic_budget d k t)
  have hana : ‖(generalFloorOutput (gaussianDyadicDecode input) 0 k).eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(t+4) := by
    simpa only [strictGramUniformOutput,show t+2+2=t+4 by omega] using (hall (t+2)).2 z hz
  have htri := dist_triangle
    ((generalFloorInput (gaussianDyadicDecode (strictFiniteFourierRun d k u v input).output)).eval z)
    ((generalFloorOutput (gaussianDyadicDecode input) 0 k).eval z) (Q.eval z)
  simp only [dist_eq_norm] at htri
  have heq : 1/(2:ℝ)^(t+2) = 4*(1/(2:ℝ)^(t+4)) := by
    rw [show t+4=(t+2)+2 by omega,pow_add]
    norm_num
    ring
  change _ ≤ 1/(2:ℝ)^(t+2)
  rw [heq]
  linarith [show 0 ≤ 1/(2:ℝ)^(t+4) by positivity]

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

/-- G504: this explicit finite output has the original all-circle residual. -/
theorem strict_finite_residual : ∀ (d u t : ℕ) (input : GaussianDyadicInput d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let k := strictGramUniformGrid d u (t+2)
  let a := strictFiniteOutput d u t input
  let p := generalFloorInput (gaussianDyadicDecode input)
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  2^k ≤ 1048576*(d+1)*(4*(d+1).size+u+t+9)*2^((u+2)/2) ∧
  a.coefficients.toArray.size = d+1 ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖=1 → circleResidual p q z ≤ 1/(2:ℝ)^t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1/(2:ℝ)^t) := by
  intro d u t input hd hP
  obtain ⟨Q,_hQd,_hQre,_hQim,_hQclosed,hQcircle,hall⟩ := strict_finite_common_factor d u input hd hP
  have hout := hall t
  have hg := strict_gram_uniform_grid_size d u (t+2)
  have hN : 2^(strictGramUniformGrid d u (t+2)) ≤
      1048576*(d+1)*(4*(d+1).size+u+t+9)*2^((u+2)/2) := by
    simpa only [show 4*(d+1).size+u+(t+2)+7=4*(d+1).size+u+t+9 by omega] using hg.2.2
  refine ⟨hN,(strictFiniteOutput d u t input).coefficients.size_toArray,hout.1,?_⟩
  intro z hz
  let e := 1/(2:ℝ)^(t+2)
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have he1 : e ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have heq : 4*e=1/(2:ℝ)^t := by dsimp only [e]; rw [pow_add]; norm_num; ring
  have hbudget : e*(2+e) ≤ 1/(2:ℝ)^t := by rw [← heq]; nlinarith only [he,he1]
  have hb := residual_from_uniform ((generalFloorInput (gaussianDyadicDecode input)).eval z)
    ((generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (strictFiniteOutput d u t input)))).eval z)
    (Q.eval z) e he (hQcircle z hz) (hout.2 z hz)
  have hres := hb.trans hbudget
  exact ⟨hres,(circleCompletion_unitarity_defect_eq_residual _ _ _).trans_le hres⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
