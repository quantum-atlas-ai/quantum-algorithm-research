import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioFourier
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTAlias
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGridBudget
set_option backward.isDefEq.respectTransparency false
/-! The fixed pure-Nat grid pays both true signed Fourier alias and actual
finite arithmetic error. The analysis factor is fixed before all targets. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem ratio_analytic_budget (M : ℝ) (hM : 0 < M) (u t : ℕ) :
    3*(32*M/(1/(2:ℝ)^(u+1)))*((1/(2:ℝ)^(t+u+10))/(2*M)) ≤ (1/4:ℝ)/(2:ℝ)^t := by
  calc
    _ = (3/32:ℝ)/(2:ℝ)^t := by
      rw [show t+u+10=t+(u+1)+9 by omega,pow_add,pow_add]
      norm_num
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem strict_finite_ratio_grid_size (d u t : ℕ) :
    1 ≤ strictFiniteRatioGrid d u t ∧ 2*d < 2^strictFiniteRatioGrid d u t ∧
    2^strictFiniteRatioGrid d u t ≤ 1048576*(d+1)*(3*(d+1).size+2*u+t+15)*2^((u+2)/2) := by
  simpa only [strictFiniteRatioGrid,show 3*(d+1).size+u+(t+u+10)+5=3*(d+1).size+2*u+t+15 by omega]
    using strict_gram_dyadic_grid_size d u (t+u+10)

/-- G515: genuine finite array and the actual ratio Fourier coefficients. -/
theorem strict_finite_ratio_endpoint (d u : ℕ) (input : GaussianDyadicInput d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) :
    ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode input) R ∧
    ∀ t : ℕ, let k := strictFiniteRatioGrid d u t
    let a := strictFiniteRatioOutput d u t input
    1 ≤ k ∧ 2*d < 2^k ∧
    2^k ≤ 1048576*(d+1)*(3*(d+1).size+2*u+t+15)*2^((u+2)/2) ∧
    a.coefficients.toArray.size = d+1 ∧
    (∀ j : Fin (d+1), ‖gaussianScalarDecode a.precision a.coefficients[j.val]-
      strictRatioFFTFourier (gaussianDyadicDecode input) R (j.val:ℤ)‖ ≤ 1/(2:ℝ)^t) := by
  let p := gaussianDyadicDecode input
  let δ := 1/(2:ℝ)^(u+1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hδle : δ ≤ 1/(2:ℝ)^u := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ u))
  have hstrict : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-δ :=
    fun z hz => (hP z hz).trans (sub_le_sub_left hδle 1)
  have hp1 : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1 :=
    fun z hz => (hstrict z hz).trans (sub_le_self 1 hδ.le)
  obtain ⟨R,hRd,hRre,hRim,hRzero,hRcircle,hRexp,_hdecay⟩ :=
    strict_gram_outer_certificate d p δ hd hδ hδ1 hstrict
  have hspec : strictRatioOuterSpec p R := ⟨hRd,hRre,hRim,hRzero,hRcircle,hRexp⟩
  refine ⟨R,hspec,?_⟩
  intro t
  let k := strictFiniteRatioGrid d u t
  let M := generalFloorScale p
  let τ := (1/(2:ℝ)^(t+u+10))/(2*M)
  let a := strictFiniteRatioOutput d u t input
  have hg := strict_finite_ratio_grid_size d u t
  have hfit : d+1 ≤ 2^k := by have h := hg.2.1; change 2*d<2^k at h; omega
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hε : 1/(2:ℝ)^(t+u+10) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτhalf : τ ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*M)).mpr
    nlinarith only [hε,hM2]
  have hb : strictRatioFFTErrorBound d M δ k ≤ τ :=
    (strict_gram_dyadic_grid_budget d u (t+u+10) p hd hp1).2
  have hcoeff := strict_ratio_fft_accuracy_certificate d k p δ τ R hd hδ hδ1 hstrict hspec
    hg.1 hg.2.1 hτ hτhalf hb
  have hana : 3*strictRatioFFTNormBound p δ*τ ≤ (1/4:ℝ)/(2:ℝ)^t :=
    ratio_analytic_budget M hM u t
  refine ⟨hg.1,hg.2.1,hg.2.2,a.coefficients.size_toArray,?_⟩
  intro j
  have hfinite := strict_finite_ratio_fourier_error d k u (t+2) input hfit hP (Fin.ofNat (2^k) j.val)
  have hn : ‖gaussianScalarDecode a.precision a.coefficients[j.val]-
      (strictRatioFFTExecutionRun p k).coefficients (Fin.ofNat (2^k) j.val)‖ ≤ 1/(2:ℝ)^(t+2+k) := by
    simpa only [a,strictFiniteRatioOutput,strictFiniteRatioRun,Vector.getElem_ofFn] using hfinite
  have hsmall : 1/(2:ℝ)^(t+2+k) ≤ (1/4:ℝ)/(2:ℝ)^t := by
    calc
      _ ≤ 1/(2:ℝ)^(t+2) := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = _ := by rw [pow_add]; norm_num; ring
  have ht := dist_triangle (gaussianScalarDecode a.precision a.coefficients[j.val])
    ((strictRatioFFTExecutionRun p k).coefficients (Fin.ofNat (2^k) j.val))
    (strictRatioFFTFourier p R (j.val:ℤ))
  simp only [dist_eq_norm] at ht
  have h1 := hn.trans hsmall
  have h2 := (hcoeff j).trans hana
  change ‖gaussianScalarDecode a.precision a.coefficients[j.val]-strictRatioFFTFourier p R (j.val:ℤ)‖ ≤ 1/(2:ℝ)^t
  calc
    _ ≤ _ := ht
    _ ≤ (1/4:ℝ)/(2:ℝ)^t+(1/4:ℝ)/(2:ℝ)^t := add_le_add h1 h2
    _ = (1/2:ℝ)/(2:ℝ)^t := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
