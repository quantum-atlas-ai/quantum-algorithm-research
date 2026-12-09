import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceReverse
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceInput
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceEndpoint
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators
theorem rhw_finite_source_original_input_palindrome_reflect (d : ℕ) (β : Fin (2*d+1) → ℂ)
    (hp : ∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i) :
    (QuantumAlgorithmResearch.QSPZeroMarginDeflation.generalFloorInput β).reflect (2*d)=
      QuantumAlgorithmResearch.QSPZeroMarginDeflation.generalFloorInput β := by
  ext n
  rw [coeff_reflect]
  by_cases hn : n≤2*d
  · rw [revAt_le hn]
    simp only [QuantumAlgorithmResearch.QSPZeroMarginDeflation.generalFloorInput,
      Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_coeff,
      dif_pos (by omega : 2*d-n<2*d+1),dif_pos (by omega : n<2*d+1)]
    exact hp ⟨n,by omega⟩
  · rw [revAt_eq_self_of_lt (by omega : 2*d<n)]


theorem rhw_finite_source_actual_original_palindrome_gammas_reverse (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ i : Fin (2*d+1), (β i).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖QuantumAlgorithmResearch.QSPZeroMarginDeflation.strictRatioLaurentInput d β z‖<1)
    (hR : QuantumAlgorithmResearch.QSPZeroMarginDeflation.strictRatioOuterSpec β R)
    (hpal : ∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i) :
    (QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGammas d β R).reverse=
      QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGammas d β R := by
  let Q := QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceFactor β R
  let P := QuantumAlgorithmResearch.QSPZeroMarginDeflation.generalFloorInput β
  let gs := QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGammas d β R
  have hpur := QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhw_suffix_original_pair_purity d β R hp hs hR
  have hQ : Q.map (starRingEnd ℂ)=Q := by
    ext n
    rw [coeff_map]
    apply Complex.ext
    · rfl
    · change -(Q.coeff n).im=(Q.coeff n).im
      rw [hpur.1 n]
      ring
  have hr := QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhw_original_reference_run_certificate d β R hR
  have he : nlftSU2 gs=(Q,P) := hr.2.1
  have hl : gs.length=2*d+1 := hr.1
  apply nlftSU2_injective (by simp)
  rw [rhw_finite_source_finite_nlft_reverse,he,hl]
  simp only [Nat.add_sub_cancel]
  rw [hQ,rhw_finite_source_original_input_palindrome_reflect d β hpal]

theorem rhw_finite_source_actual_original_palindrome_signed_index (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ i : Fin (2*d+1), (β i).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖QuantumAlgorithmResearch.QSPZeroMarginDeflation.strictRatioLaurentInput d β z‖<1)
    (hR : QuantumAlgorithmResearch.QSPZeroMarginDeflation.strictRatioOuterSpec β R)
    (hpal : ∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i) (k : ℕ) (hk : k≤d) :
    (QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGammas d β R).getD (d-k) 0=
      QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGamma d k β R := by
  let gs := QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGammas d β R
  have hr : gs.reverse=gs := rhw_finite_source_actual_original_palindrome_gammas_reverse d β R hp hs hR hpal
  have hl : gs.length=2*d+1 := QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhw_suffix_gamma_length d β R
  have hi : d-k<gs.length := by rw [hl]; omega
  have he : gs.reverse.getD (d-k) 0=gs.getD (d+k) 0 := by
    rw [List.getD_reverse (d-k) hi,hl]
    congr 1
    omega
  rw [hr] at he
  simpa only [gs,rhwSuffixReferenceGamma] using he

theorem rhw_finite_source_actual_gamma_tan_hankel_angle (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ i : Fin (2*d+1), (β i).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖QuantumAlgorithmResearch.QSPZeroMarginDeflation.strictRatioLaurentInput d β z‖<1)
    (hR : QuantumAlgorithmResearch.QSPZeroMarginDeflation.strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) :
    QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGamma d k β R=
      Complex.I*(Real.tan (QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwHankelAngle d k
        (QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwCanonicalGaugeCoefficients d β R)):ℂ) := by
  let gs := QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGammas d β R
  let g := QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhwSuffixReferenceGamma d k β R
  have hb : d+k<gs.length := by
    rw [QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhw_suffix_gamma_length]
    omega
  have hm : g∈gs := by
    change gs.getD (d+k) 0∈gs
    rw [List.getD_eq_getElem gs 0 hb]
    exact List.getElem_mem hb
  have hg : g.re=0 :=
    (QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhw_original_reference_purity_certificate d β R hp hs hR).1 g hm
  have he : g=Complex.I*(g.im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hg]
  rw [QuantumAlgorithmResearch.QSPZeroMarginDeflation.rhw_actual_same_reference_angle d β R hp hs hR k hk,
    Real.tan_arctan]
  exact he


/-- Complete original frozen G593. -/
theorem rhw_actual_palindromic_reference_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  (∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i) →
  (rhwSuffixReferenceGammas d β R).reverse=rhwSuffixReferenceGammas d β R ∧
  (∀ k : ℕ, k≤d →
    (rhwSuffixReferenceGammas d β R).getD (d-k) 0=rhwSuffixReferenceGamma d k β R ∧
    rhwSuffixReferenceGamma d k β R=Complex.I*
      (Real.tan (rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)):ℂ)) := by
  intro d β R hp hs hR hpal
  exact ⟨rhw_finite_source_actual_original_palindrome_gammas_reverse d β R hp hs hR hpal,
    fun k hk => ⟨rhw_finite_source_actual_original_palindrome_signed_index d β R hp hs hR hpal k hk,
      rhw_finite_source_actual_gamma_tan_hankel_angle d β R hp hs hR k hk⟩⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
