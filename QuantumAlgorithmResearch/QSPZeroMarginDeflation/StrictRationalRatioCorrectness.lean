import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalRatioModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeEndpoint
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! A denominator actually constructed by guarded finite arithmetic gives
uniform rational approximation, not merely a finite list of close coefficients. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_rational_ratio_polynomial_eq (d u t : ℕ) (input : GaussianDyadicArray d) :
    strictRationalRatioPolynomial d u t input=strictRootSafePolynomial d u (t+strictRootSafeGuard u) input := by
  dsimp only [strictRationalRatioPolynomial,strictRationalRatioRun,strictRootSafePolynomial]
  rw [strict_root_safe_target_value]

theorem strict_rational_ratio_inverse_bound (g t : ℕ) (x y : ℂ)
    (hx : 1/(2:ℝ)^g≤‖x‖) (hy : y≠0)
    (he : ‖x/y-1‖≤1/(2:ℝ)^(t+g+1)) :
    ‖y⁻¹-x⁻¹‖≤1/(2:ℝ)^(t+1) := by
  have hb : 0<(1/(2:ℝ)^g) := by positivity
  have hx0 : x≠0 := norm_pos_iff.mp (lt_of_lt_of_le hb hx)
  have hid : y⁻¹-x⁻¹=(x/y-1)/x := by field_simp
  rw [hid,norm_div]
  calc
    _ ≤ (1/(2:ℝ)^(t+g+1))/(1/(2:ℝ)^g) :=
      (div_le_div_of_nonneg_right he (norm_nonneg x)).trans
        (div_le_div_of_nonneg_left (by positivity) hb hx)
    _ = _ := by
      rw [show t+g+1=(t+1)+g by omega,pow_add]
      field_simp

theorem strict_rational_ratio_mul_error (p x y : ℂ) (e : ℝ)
    (hp : ‖p‖≤1) (he : ‖y⁻¹-x⁻¹‖≤e) : ‖p/y-p/x‖≤e := by
  rw [div_eq_mul_inv,div_eq_mul_inv,←mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg p)).trans
    (mul_le_of_le_one_left ((norm_nonneg _).trans he) hp)

/-- G542: the finite denominator's inverse and whole rational function converge uniformly. -/
theorem strict_rational_ratio_common_factor : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
    ∀ t : ℕ, let q := strictRationalRatioPolynomial d u t input
      q.natDegree≤d ∧ 0<(q.eval 0).re ∧
      (∀ z : ℂ, ‖z‖≤1 → q.eval z≠0 ∧
        ‖(q.eval z)⁻¹-(Q.eval z)⁻¹‖≤1/(2:ℝ)^(t+1) ∧
        ‖P.eval z/q.eval z-P.eval z/Q.eval z‖≤1/(2:ℝ)^t) := by
  intro d u input hd hP
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  obtain ⟨Q,hspec,hall⟩ := strict_root_safe_common_factor d u input hd hP
  have hbase : ∀ z : ℂ, ‖z‖≤1 → 1/(2:ℝ)^(strictRootSafeGuard u)≤‖Q.eval z‖ :=
    strict_root_safe_disk_lower u P Q hP hspec.2.2.2.1 hspec.2.2.2.2
  have hPdisk : ∀ z : ℂ, ‖z‖≤1 → ‖P.eval z‖≤1 :=
    canonicalComplement_polynomial_disk_bound P 1 (fun z hz =>
      (hP z hz).trans (sub_le_self _ (by positivity)))
  refine ⟨Q,hspec,?_⟩
  intro t
  rw [strict_rational_ratio_polynomial_eq]
  have h := hall (t+strictRootSafeGuard u)
  refine ⟨h.1,h.2.1,?_⟩
  intro z hz
  have hc := h.2.2 z hz
  have hi := strict_rational_ratio_inverse_bound (strictRootSafeGuard u) t
    (Q.eval z) ((strictRootSafePolynomial d u (t+strictRootSafeGuard u) input).eval z)
    (hbase z hz) hc.2.2.1 hc.2.2.2.2.1
  have hsmall : 1/(2:ℝ)^(t+1)≤1/(2:ℝ)^t := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  exact ⟨hc.2.2.1,hi,(strict_rational_ratio_mul_error _ _ _ _ (hPdisk z hz) hi).trans hsmall⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
