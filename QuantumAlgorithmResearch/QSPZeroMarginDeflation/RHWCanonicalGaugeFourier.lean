module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWCanonicalGaugeReflection
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound
/-! Genuine ratio Fourier reality follows from the same original P/R reflection.
No unknown Fourier purity or finite DFT identity is assumed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped ComplexConjugate
theorem rhw_gauge_same_ratio_reflection {d : ℕ} (p : Fin (d+1) → ℂ)
    (hp : ∀ i, (p i).re=0)
    (hstrict : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1)
    (R : Polynomial ℂ) (hR : strictRatioOuterSpec p R) (z : ℂ) (hz : ‖z‖=1) :
    strictRatioFFTFunction p R z⁻¹ = -conj (strictRatioFFTFunction p R z) := by
  have hm : R.map (starRingEnd ℂ)=R := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_map]
    exact Complex.conj_eq_iff_im.mpr (rhw_gauge_same_factor_coefficients_real p hp hstrict R hR n)
  have hP : (generalFloorInput p).eval z⁻¹ = -conj ((generalFloorInput p).eval z) := by
    rw [Complex.inv_eq_conj hz,rhw_gauge_original_polynomial_reflection p hp z]
  have hrc : conj (R.eval z⁻¹)=R.eval z := by
    have h := rhw_gauge_same_factor_reflection p hp hstrict R hR z⁻¹ (by simp [hz])
    have he : conj z⁻¹=z := by rw [Complex.inv_eq_conj hz,Complex.conj_conj]
    rw [he] at h
    exact h.symm
  simp only [strictRatioFFTFunction,hm,inv_inv]
  rw [map_div₀,map_mul,Complex.conj_ofReal,hrc,hP]
  exact neg_div _ _

theorem rhw_gauge_average_imaginary_of_antireflection (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, ‖z‖=1 → conj (f z)= -f z⁻¹) :
    (Real.circleAverage f 0 1).re=0 := by
  have he : conj (Real.circleAverage f 0 1)= -Real.circleAverage f 0 1 := by
    calc
      _ = Real.circleAverage (fun z => conj (f z)) 0 1 := (rhw_gauge_average_conj f).symm
      _ = Real.circleAverage (fun z => -f z⁻¹) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        exact hf z (by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz)
      _ = -Real.circleAverage (fun z => f z⁻¹) 0 1 := by simp [Real.circleAverage]
      _ = _ := by rw [Real.circleAverage_zero_one_congr_inv]
  have hr := congrArg Complex.re he
  simp only [Complex.conj_re,Complex.neg_re] at hr
  linarith only [hr]

theorem rhw_gauge_true_ratio_fourier_imaginary {d : ℕ} (p : Fin (d+1) → ℂ)
    (hp : ∀ i, (p i).re=0)
    (hstrict : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1)
    (R : Polynomial ℂ) (hR : strictRatioOuterSpec p R) (n : ℕ) :
    (strictRatioFFTFourier p R (n:ℤ)).re=0 := by
  unfold strictRatioFFTFourier
  rw [Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT.canonicalComplement_fourierCoeff_eq_circleAverage]
  apply rhw_gauge_average_imaginary_of_antireflection
  intro z hz
  have hr : conj (strictRatioFFTFunction p R z)= -strictRatioFFTFunction p R z⁻¹ := by
    simpa only [neg_neg] using (congrArg Neg.neg (rhw_gauge_same_ratio_reflection p hp hstrict R hR z hz)).symm
  rw [map_mul,map_zpow₀,← Complex.inv_eq_conj hz,hr]
  ring

/-- Complete original frozen G573. -/
theorem rhw_true_ratio_fourier_reality_certificate : ∀ (d : ℕ) (p : Fin (d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (d+1), (p i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1) →
  strictRatioOuterSpec p R →
  (∀ z : ℂ, ‖z‖=1 → strictRatioFFTFunction p R z⁻¹= -conj (strictRatioFFTFunction p R z)) ∧
  (∀ n : ℕ, (strictRatioFFTFourier p R (n:ℤ)).re=0) := by
  intro d p R hp hstrict hR
  exact ⟨fun z hz => rhw_gauge_same_ratio_reflection p hp hstrict R hR z hz,
    rhw_gauge_true_ratio_fourier_imaginary p hp hstrict R hR⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
