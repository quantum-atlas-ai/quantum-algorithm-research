import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceCauchy
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators
local instance : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
theorem rhw_finite_source_actual_ratio_uniform_bound (d u : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖≤1-1/(2:ℝ)^u) :
    ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentFunction d β R z‖≤(2:ℝ)^u := by
  intro z hz
  let p := ‖(generalFloorInput β).eval z‖
  let q := ‖(rhwSuffixReferenceFactor β R).eval z‖
  let M := (2:ℝ)^u
  let η := 1/M
  have hM : 1≤M := one_le_pow₀ (by norm_num)
  have hMpos : 0<M := by positivity
  have hη : 0<η := by dsimp only [η]; positivity
  have hη1 : η≤1 := (div_le_one hMpos).2 hM
  have hprod : M*η=1 := by dsimp only [η]; field_simp
  have hp0 : 0≤p := norm_nonneg _
  have hq0 : 0≤q := norm_nonneg _
  have hpl : p≤1-η := hp z hz
  have hpsq : p^2≤(1-η)^2 := pow_le_pow_left₀ hp0 hpl 2
  have hηsq : η^2≤η := by nlinarith
  have hunit : q^2+p^2=1 := (rhw_original_reference_pair_certificate d β R hR).2.2.2.2.2 z hz
  have hq : η≤q := by nlinarith
  have hqpos : 0<q := hη.trans_le hq
  have hr : ‖strictRatioLaurentFunction d β R z‖=p/q := by
    have he := congrArg norm (rhw_reference_actual_laurent_ratio_conjugate d β R z hz)
    simpa only [Complex.norm_conj,norm_div,norm_mul,norm_pow,hz,one_pow,one_mul] using he
  rw [hr]
  apply (div_le_iff₀ hqpos).2
  nlinarith


theorem rhw_finite_source_actual_true_fourier_uniform_bound (d u : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖≤1-1/(2:ℝ)^u) :
    ∀ n : ℤ, ‖strictRatioLaurentFourier d β R n‖≤(2:ℝ)^u := by
  intro n
  unfold strictRatioLaurentFourier fourierCoeff
  have he := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ:=@AddCircle.haarAddCircle (2*Real.pi) inferInstance) (C:=(2:ℝ)^u)
    (f:=fun θ : AddCircle (2*Real.pi) => fourier (-n) θ • strictRatioLaurentFunction d β R (θ.toCircle:ℂ))
    (Filter.Eventually.of_forall (fun θ => by
      rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
      exact rhw_finite_source_actual_ratio_uniform_bound d u β R hR hp _ (Circle.norm_coe _)))
  simpa using he


theorem rhw_finite_source_actual_derived_coefficients_uniform_bound (d u : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖≤1-1/(2:ℝ)^u) :
    ∀ j : Fin (d+1), |rhwCanonicalGaugeCoefficients d β R j|≤(2:ℝ)^u := by
  intro j
  exact (Complex.abs_im_le_norm _).trans (rhw_finite_source_actual_true_fourier_uniform_bound d u β R hR hp j.val)


/-- Complete original frozen G592. -/
theorem rhw_original_margin_coefficient_certificate : ∀ (d u : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖≤1-1/(2:ℝ)^u) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentFunction d β R z‖≤(2:ℝ)^u) ∧
  (∀ n : ℤ, ‖strictRatioLaurentFourier d β R n‖≤(2:ℝ)^u) ∧
  (∀ j : Fin (d+1), |rhwCanonicalGaugeCoefficients d β R j|≤(2:ℝ)^u) := by
  intro d u β R hR hp
  exact ⟨rhw_finite_source_actual_ratio_uniform_bound d u β R hR hp,
    rhw_finite_source_actual_true_fourier_uniform_bound d u β R hR hp,
    rhw_finite_source_actual_derived_coefficients_uniform_bound d u β R hR hp⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
