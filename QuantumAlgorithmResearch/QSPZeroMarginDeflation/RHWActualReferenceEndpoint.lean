import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceHankel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelEndpoint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem rhw_actual_same_reference_angle (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ j : Fin (2*d+1), (β j).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) :
    rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)=
      Real.arctan (rhwSuffixReferenceGamma d k β R).im := by
  have hh := rhw_actual_reference_hankel_certificate d β R hp hs hR k hk
  have hn := rhw_actual_suffix_normalization_certificate d β R hp hs hR k hk
  rw [rhwHankelAngle,hh.2.2.1,hh.2.2.2.1,hn.2.2.2.2.2.2.1]

/-- Complete G588: actual Gamma target, not an assumed source phase identity. -/
theorem rhw_actual_reference_finite_data_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  let c := rhwCanonicalGaugeCoefficients d β R
  (∀ k : ℕ, k≤d → rhwHankelAngle d k c=Real.arctan (rhwSuffixReferenceGamma d k β R).im) ∧
  (∀ (u s : ℕ) (input : GaussianDyadicArray d),
    (∀ j : Fin (d+1), |c j|≤(2:ℝ)^u) →
    (∀ j : Fin (d+1), ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
      Complex.I*(c j:ℂ)‖≤1/(2:ℝ)^(rhwHankelTarget d u s)) →
    let p := rhwHankelProjection d input
    let c' := rhwHankelDecoded p.output
    p.output.precision=input.precision ∧
    (∀ j : Fin (d+1), c' j=rhwHankelDecoded input j ∧
      (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
    p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
    ∀ k : ℕ, k≤d →
      rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
      0<rhwHankelA d k c' ∧
      |rhwHankelAngle d k c'-Real.arctan (rhwSuffixReferenceGamma d k β R).im|≤1/(2:ℝ)^s) := by
  intro d β R hp hs hR
  let c := rhwCanonicalGaugeCoefficients d β R
  have ha := rhw_actual_same_reference_angle d β R hp hs hR
  refine ⟨ha,?_⟩
  intro u s input hc herr
  have he := rhw_hankel_finite_data_endpoint d u s c input hc herr
  refine ⟨he.1,he.2.1,he.2.2.1,?_⟩
  intro k hk
  have ht := he.2.2.2 k hk
  refine ⟨ht.1,ht.2.1,?_⟩
  rw [←ha k hk]
  exact ht.2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
