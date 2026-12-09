import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeCorrectness
import Mathlib.Analysis.Analytic.Polynomial
set_option backward.isDefEq.respectTransparency false
/-! The principal logarithm here is a proof-side relative branch certificate.
It is not a new executed transcendental call or a claim about QSP phase factors. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G540: one reference and a controlled relative log for every actual output. -/
theorem strict_root_safe_log_certificate : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec d (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))) Q ∧
    ∀ t : ℕ, let q := strictRootSafePolynomial d u t input
      AnalyticOnNhd ℂ (fun z => Complex.log (q.eval z/Q.eval z)) {z : ℂ | ‖z‖≤1} ∧
      (∀ z : ℂ, ‖z‖≤1 → ‖Complex.log (q.eval z/Q.eval z)‖≤1/(2:ℝ)^(t+1)) := by
  intro d u input hd hP
  obtain ⟨Q,hspec,hall⟩ := strict_root_safe_common_factor d u input hd hP
  refine ⟨Q,hspec,?_⟩
  intro t
  let q := strictRootSafePolynomial d u t input
  let E : ℝ := 1/(2:ℝ)^(t+2)
  have hE : E≤1/4 := by
    have hpow : (4:ℝ)≤2^(t+2) := by
      calc
        (4:ℝ) = (2:ℝ)^2 := by norm_num
        _ ≤ 2^(t+2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have hrel (z : ℂ) (hz : ‖z‖≤1) : ‖q.eval z/Q.eval z-1‖≤E :=
    ((hall t).2.2 z hz).2.2.2.1
  have hre (z : ℂ) (hz : ‖z‖≤1) : 0<(q.eval z/Q.eval z).re := by
    have ha := (Complex.abs_re_le_norm (q.eval z/Q.eval z-1)).trans (hrel z hz)
    simp only [Complex.sub_re,Complex.one_re] at ha
    have hh := (abs_le.mp ha).1
    linarith
  refine ⟨?_,?_⟩
  · intro z hz
    have hqa : AnalyticAt ℂ (fun w => q.eval w) z :=
      AnalyticOnNhd.eval_polynomial q z (Set.mem_univ z)
    have hQa : AnalyticAt ℂ (fun w => Q.eval w) z :=
      AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z)
    exact (hqa.div hQa (hspec.2.2.2.1 z hz)).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hre z hz)))
  · intro z hz
    have hh := Complex.norm_log_one_add_half_le_self
      ((hrel z hz).trans (by linarith : E≤1/2))
    rw [add_sub_cancel] at hh
    have hquant : 2*E=1/(2:ℝ)^(t+1) := by
      dsimp only [E]
      rw [show t+2=(t+1)+1 by omega,pow_succ]
      field_simp
    change ‖Complex.log (q.eval z/Q.eval z)‖≤1/(2:ℝ)^(t+1)
    rw [←hquant]
    have he0 : 0≤E := by dsimp [E]; positivity
    nlinarith [hrel z hz]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
