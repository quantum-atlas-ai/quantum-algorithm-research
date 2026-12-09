import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioErasure
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioBits
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G532: the original R is derived once; every actual paid output uses it. -/
theorem paid_finite_ratio_common_factor : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode (gaussianArrayInput input)) R ∧
  ∀ t : ℕ,
    let r := paidFiniteRatioRun d u t input
    let A := paidFiniteRatioA d u t
    r.output.precision≤16*A ∧ r.output.coefficients.toArray.size=d+1 ∧
    gaussianArrayPayload r.output≤64*(d+1)*A ∧
    (∀ j : Fin (d+1), r.output.coefficients[j.val].1.natAbs.size≤r.output.precision+2*u+4 ∧
      r.output.coefficients[j.val].2.natAbs.size≤r.output.precision+2*u+4) ∧
    (∀ j : Fin (d+1), ‖gaussianScalarDecode r.output.precision r.output.coefficients[j.val]-
      strictRatioFFTFourier (gaussianDyadicDecode (gaussianArrayInput input)) R (j.val:ℤ)‖≤1/(2:ℝ)^t) := by
  intro d u input hd hP
  obtain ⟨R,hR,hall⟩ := strict_finite_ratio_endpoint d u (gaussianArrayInput input) hd hP
  refine ⟨R,hR,?_⟩
  intro t
  let k := strictFiniteRatioGrid d u t
  let a := strictFiniteRatioOutput d u t (gaussianArrayInput input)
  have h := hall t
  have he := paid_finite_ratio_array_erasure d u t input
  have hp := strict_finite_ratio_payload d u t (gaussianArrayInput input) hP
  have hfit : d+1≤2^k := by
    have hg : 2*d<2^k := h.2.1
    omega
  have hb : ∀ j : Fin (d+1), a.coefficients[j.val].1.natAbs.size≤a.precision+2*u+4 ∧
      a.coefficients[j.val].2.natAbs.size≤a.precision+2*u+4 :=
    strict_finite_ratio_output_bits d k u (t+2) (gaussianArrayInput input) hfit hP
  dsimp only [a] at hb
  rw [← he] at h hp hb
  refine ⟨?_,h.2.2.2.1,?_,hb,h.2.2.2.2⟩
  · dsimp only [paidFiniteRatioA]
    nlinarith only [hp.1]
  · dsimp only [paidFiniteRatioA]
    nlinarith only [hp.2.2]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
