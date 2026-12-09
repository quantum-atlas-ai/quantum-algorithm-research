import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWCanonicalGaugeFourier
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTLaurent
set_option backward.isDefEq.respectTransparency false
/-! The actual Laurent character identifies true Fourier reference coordinates.
Their derived real vector feeds the existing actual mathematical Hankel solve;
this does not implement a finite-bit inverse or identify the maximal phase. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped ComplexConjugate
local instance : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩

theorem rhw_gauge_laurent_fourier_shift (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) (n : ℤ) :
    strictRatioLaurentFourier d β R n=strictRatioFFTFourier β R (n+d) := by
  unfold strictRatioLaurentFourier strictRatioFFTFourier fourierCoeff
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with θ
  simp only [strictRatioLaurentFunction,smul_eq_mul]
  have hz : (θ.toCircle:ℂ)^(-(d:ℤ))=fourier (-(d:ℤ)) θ := by
    rw [fourier_apply,AddCircle.toCircle_zsmul,Circle.coe_zpow]
  rw [hz,←mul_assoc,←fourier_add,neg_add]

theorem rhw_gauge_true_laurent_fourier_imaginary (d : ℕ) (β : Fin (2*d+1) → ℂ)
    (hp : ∀ i, (β i).re=0)
    (hstrict : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1)
    (R : Polynomial ℂ) (hR : strictRatioOuterSpec β R) (n : ℕ) :
    (strictRatioLaurentFourier d β R (n:ℤ)).re=0 := by
  have hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖<1 := by
    intro z hz
    have h := hstrict z hz
    simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using h
  rw [rhw_gauge_laurent_fourier_shift]
  simpa only [Nat.cast_add] using rhw_gauge_true_ratio_fourier_imaginary β hp hP R hR (n+d)

/-- Complete original frozen G574. -/
theorem rhw_true_laurent_reference_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  let c := rhwCanonicalGaugeCoefficients d β R
  (∀ j : Fin (d+1), (strictRatioLaurentFourier d β R (j.val:ℤ)).re=0 ∧
    strictRatioLaurentFourier d β R (j.val:ℤ)=Complex.I*(c j:ℂ)) ∧
  (∀ k : ℕ, k≤d →
    rhwHankelSystem d k c (rhwHankelSolution d k c)=rhwHankelUnit d k ∧
    0<rhwHankelA d k c ∧ 1/(rhwHankelCondition d c)^2≤rhwHankelA d k c ∧
    rhwHankelA d k c≤1 ∧ |rhwHankelB d k c|≤1) := by
  intro d β R hp hstrict hR
  let c := rhwCanonicalGaugeCoefficients d β R
  refine ⟨?_,?_⟩
  · intro j
    have hr := rhw_gauge_true_laurent_fourier_imaginary d β hp hstrict R hR j.val
    refine ⟨hr,?_⟩
    apply Complex.ext
    · simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,mul_zero,sub_zero] using hr
    · simp only [rhwCanonicalGaugeCoefficients,Complex.mul_im,Complex.I_re,
        Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add]
  · intro k _hk
    have hs := (rhw_hankel_solve_certificate d k c).2.2.2 (rhwHankelUnit d k)
    have hb := rhw_hankel_denominator_certificate d k c
    exact ⟨hs.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2.1,hb.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
