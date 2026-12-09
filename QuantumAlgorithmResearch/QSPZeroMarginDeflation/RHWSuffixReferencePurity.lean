import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWSuffixReferencePair
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped ComplexConjugate
theorem rhw_suffix_strip_step_purity (A B : Polynomial ℂ)
    (hA : ∀ n : ℕ, (A.coeff n).im=0) (hB : ∀ n : ℕ, (B.coeff n).re=0) :
    (Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripStepSU2 A B).1.re=0 ∧
    (∀ n : ℕ, ((Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripStepSU2 A B).2.1.coeff n).im=0) ∧
    (∀ n : ℕ, ((Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripStepSU2 A B).2.2.coeff n).re=0) := by
  have hg : (B.coeff 0/A.coeff 0).re=0 := by simp [Complex.div_re,hB 0,hA 0]
  refine ⟨hg,?_,?_⟩
  · intro n
    simp [Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripStepSU2,coeff_smul,smul_eq_mul,Complex.mul_im,
      Complex.mul_re,Complex.div_re,hA,hB]
  · intro n
    simp [Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripStepSU2,coeff_smul,smul_eq_mul,coeff_divX,
      Complex.mul_im,Complex.mul_re,Complex.div_re,hA,hB]

theorem rhw_suffix_strip_gammas_imaginary (A B : Polynomial ℂ) (n : ℕ)
    (hA : ∀ i : ℕ, (A.coeff i).im=0) (hB : ∀ i : ℕ, (B.coeff i).re=0) :
    ∀ γ∈(Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripSU2 A B n).gammas, γ.re=0 := by
  induction n generalizing A B with
  | zero => simp [Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripSU2]
  | succ n ih =>
    have hs := rhw_suffix_strip_step_purity A B hA hB
    intro γ hγ
    change γ∈(Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripStepSU2 A B).1::
      (Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripSU2 (Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripStepSU2 A B).2.1
        (Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripStepSU2 A B).2.2 n).gammas at hγ
    rcases List.mem_cons.mp hγ with he | ht
    · simpa only [he] using hs.1
    · exact ih _ _ hs.2.1 hs.2.2 γ ht


theorem rhw_suffix_strip_state_purity (A B : Polynomial ℂ) (n : ℕ)
    (hA : ∀ i : ℕ, (A.coeff i).im=0) (hB : ∀ i : ℕ, (B.coeff i).re=0) :
    (∀ i : ℕ, ((layerStripSU2 A B n).finalA.coeff i).im=0) ∧
    (∀ i : ℕ, ((layerStripSU2 A B n).finalB.coeff i).re=0) := by
  induction n generalizing A B with
  | zero => exact ⟨hA,hB⟩
  | succ n ih =>
    have hs := rhw_suffix_strip_step_purity A B hA hB
    exact ih _ _ hs.2.1 hs.2.2

theorem rhw_suffix_original_pair_purity (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ i, (β i).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1)
    (hR : strictRatioOuterSpec β R) :
    (∀ i : ℕ, ((rhwSuffixReferenceFactor β R).coeff i).im=0) ∧
    (∀ i : ℕ, ((generalFloorInput β).coeff i).re=0) := by
  have hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖<1 := by
    intro z hz
    simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using hs z hz
  constructor
  · intro i
    simp only [rhwSuffixReferenceFactor,coeff_C_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      rhw_gauge_same_factor_coefficients_real β hp hP R hR i,mul_zero,zero_mul,add_zero]
  · intro i
    simp only [generalFloorInput,laurentCoefficientPolynomial_coeff]
    split_ifs with hi
    · exact hp _
    · rfl

/-- Complete original frozen G577. -/
theorem rhw_original_reference_purity_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  (∀ γ∈rhwSuffixReferenceGammas d β R, γ.re=0) ∧
  (∀ m : ℕ, let r := layerStripSU2 (rhwSuffixReferenceFactor β R) (generalFloorInput β) m
    (∀ i : ℕ, (r.finalA.coeff i).im=0) ∧ (∀ i : ℕ, (r.finalB.coeff i).re=0)) := by
  intro d β R hp hs hR
  have hi := rhw_suffix_original_pair_purity d β R hp hs hR
  exact ⟨rhw_suffix_strip_gammas_imaginary _ _ (2*d+1) hi.1 hi.2,
    fun m => rhw_suffix_strip_state_purity _ _ m hi.1 hi.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
