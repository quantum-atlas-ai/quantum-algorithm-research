import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceWords
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceCoefficients
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceAngles
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioEndpoint
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Complete original G595: one real original-input reference before all t/k. -/
theorem rhw_original_chebyshev_reference_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let input := rhwFiniteChebyshevInput d b w
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    (∀ j : Fin (d+1), |rhwCanonicalGaugeCoefficients d β R j|≤(2:ℝ)^u) ∧
    (rhwSuffixReferenceGammas d β R).reverse=rhwSuffixReferenceGammas d β R ∧
    nlftSU2 ((rhwActualNLFTAngles d β R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
      (rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
    (∀ t : ℕ, let r := paidFiniteRatioRun (2*d) u t input
      r.entries.length=19 ∧
      r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload input)^2+
        2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
      (∀ j : Fin (2*d+1), ‖gaussianScalarDecode r.output.precision r.output.coefficients[j.val]-
        strictRatioFFTFourier β R (j.val:ℤ)‖≤1/(2:ℝ)^t)) ∧
    (∀ k : ℕ, k≤d →
      rhwHankelSystem d k (rhwCanonicalGaugeCoefficients d β R) (rhwActualReferenceVector d k β R)=rhwHankelUnit d k ∧
      rhwActualReferenceVector d k β R=rhwHankelSolution d k (rhwCanonicalGaugeCoefficients d β R) ∧
      rhwHankelA d k (rhwCanonicalGaugeCoefficients d β R)=(rhwSuffixReferenceScale d k β R)^2 ∧
      0<rhwHankelA d k (rhwCanonicalGaugeCoefficients d β R) ∧
      rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)=(rhwActualNLFTAngles d β R).getD (d+k) 0 ∧
      (rhwSuffixReferenceGammas d β R).getD (d-k) 0=Complex.I*
        (Real.tan (rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)):ℂ)) := by
  intro d b u w hd hB
  let input := rhwFiniteChebyshevInput d b w
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  have hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u :=
    rhw_finite_source_finite_original_promise d b u w hB
  obtain ⟨R,hR,hall⟩ := paid_finite_ratio_common_factor (2*d) u input (by omega) hp
  have heq : gaussianDyadicDecode (gaussianArrayInput input)=β := rhw_finite_source_finite_array_decode d b w
  have hspec : strictRatioOuterSpec β R := by rw [←heq]; exact hR
  have hpβ : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖≤1-1/(2:ℝ)^u := by
    intro z hz
    rw [←heq]
    exact hp z hz
  have him : ∀ i : Fin (2*d+1), (β i).re=0 := rhw_finite_source_original_beta_pure_imaginary d a
  have hpal : ∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i := rhw_finite_source_original_beta_palindrome d a
  have hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1 := by
    intro z hz
    have hb := rhw_finite_source_original_circle_bound d a (1-1/(2:ℝ)^u) hB z hz
    have hu : (0:ℝ)<1/(2:ℝ)^u := by positivity
    linarith
  have hc := (rhw_original_margin_coefficient_certificate d u β R hspec hpβ).2.2
  have hgs := rhw_actual_palindromic_reference_certificate d β R him hs hspec hpal
  have has := rhw_actual_nlft_atan_parameter_certificate d β R him hs hspec
  refine ⟨R,hspec,hc,hgs.1,has.2.2.2.1,?_,?_⟩
  · intro t
    have hf := paid_finite_ratio_scan_bound (2*d) u t input (by omega) hp
    refine ⟨hf.1,hf.2.2,?_⟩
    intro j
    have he := (hall t).2.2.2.2 j
    simpa only [heq] using he
  · intro k hk
    have hv := rhw_actual_reference_hankel_certificate d β R him hs hspec k hk
    have hg := hgs.2 k hk
    exact ⟨hv.1,hv.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2,(has.2.2.2.2.1 k hk).symm,hg.1.trans hg.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
