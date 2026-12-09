import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioEndpoint
set_option backward.isDefEq.respectTransparency false
/-! Laurent output is a finite slice of the same returned coefficient array.
The Fourier shift concerns the actual infinite ratio expansion, not polynomial
DFT exactness or a separately computed ideal denominator. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem finite_ratio_laurent_fourier_shift (d : ℕ) (β : Fin (2 * d + 1) → ℂ)
    (R : Polynomial ℂ) (n : ℤ) :
    strictRatioLaurentFourier d β R n = strictRatioFFTFourier β R (n + d) := by
  unfold strictRatioLaurentFourier strictRatioFFTFourier fourierCoeff
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with θ
  simp only [strictRatioLaurentFunction, smul_eq_mul]
  have hz : (θ.toCircle : ℂ) ^ (-(d : ℤ)) = fourier (-(d : ℤ)) θ := by
    rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
  rw [hz, ← mul_assoc, ← fourier_add]
  congr 2
  ring

/-- G516: actual finite b/a coefficients, from the same shifted fourth array. -/
theorem strict_finite_ratio_laurent_endpoint (d u : ℕ) (input : GaussianDyadicInput (2*d))
    (hd : 0 < d)
    (hB : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d (gaussianDyadicDecode input) z‖ ≤ 1-1/(2:ℝ)^u) :
    ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode input) R ∧
    ∀ t : ℕ, let k := strictFiniteRatioGrid (2*d) u t
    let a := strictFiniteRatioLaurentOutput d u t input
    4*d < 2^k ∧
    2^k ≤ 1048576*(2*d+1)*(3*(2*d+1).size+2*u+t+15)*2^((u+2)/2) ∧
    a.coefficients.toArray.size = d+1 ∧
    (∀ j : Fin (d+1), ‖gaussianScalarDecode a.precision a.coefficients[j.val] -
      strictRatioLaurentFourier d (gaussianDyadicDecode input) R (j.val:ℤ)‖ ≤ 1/(2:ℝ)^t) := by
  have hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u := by
    intro z hz
    simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using hB z hz
  obtain ⟨R,hspec,htargets⟩ := strict_finite_ratio_endpoint (2*d) u input (by omega) hP
  refine ⟨R,hspec,?_⟩
  intro t
  have hc := htargets t
  refine ⟨by have h := hc.2.1; omega,hc.2.2.1,(strictFiniteRatioLaurentOutput d u t input).coefficients.size_toArray,?_⟩
  intro l
  let j : Fin (2*d+1) := ⟨l.val+d,by have := l.isLt; omega⟩
  have hh := hc.2.2.2.2 j
  rw [finite_ratio_laurent_fourier_shift]
  simpa only [strictFiniteRatioLaurentOutput,Vector.getElem_ofFn,j,Nat.cast_add] using hh

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
