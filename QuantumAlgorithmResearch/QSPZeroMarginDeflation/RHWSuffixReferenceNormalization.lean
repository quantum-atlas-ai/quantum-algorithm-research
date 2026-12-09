import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWSuffixReferenceSupport
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped ComplexConjugate

theorem rhw_suffix_drop_head (gs : List ℂ) (j : ℕ) :
    (gs.drop j).headD 0=gs.getD j 0 := by
  induction gs generalizing j with
  | nil => simp
  | cons g gs ih => cases j <;> simp_all

/-- Complete original frozen G579. No suffix or quotient identity is supplied. -/
theorem rhw_actual_suffix_normalization_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  let gs := rhwSuffixReferenceGammas d β R
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  let a := rhwSuffixReferenceA d k β R
  let b := rhwSuffixReferenceB d k β R
  let γ := rhwSuffixReferenceGamma d k β R
  d+k<gs.length ∧ (gs.drop (d+k)).headD 0=γ ∧
  S.2.coeff 0/S.1.coeff 0=γ ∧ 0<α ∧ a 0=α^2 ∧ 0<a 0 ∧ b 0/a 0=γ.im ∧
  (∀ i : Fin (d-k+1),
    (α:ℂ)*conj (S.1.coeff i.val)=(a i:ℂ) ∧
    (α:ℂ)*S.2.coeff i.val=Complex.I*(b i:ℂ)) := by
  intro d β R hp hs hR k hk
  let gs := rhwSuffixReferenceGammas d β R
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  let γ := rhwSuffixReferenceGamma d k β R
  have ht := rhw_actual_suffix_support_certificate d β R hp hs hR k hk
  have hlen : (gs.drop (d+k)).length=d-k+1 := ht.1
  have hb : d+k<gs.length := by
    dsimp only [gs]
    rw [rhw_suffix_gamma_length]
    omega
  have hh : (gs.drop (d+k)).headD 0=γ := rhw_suffix_drop_head gs (d+k)
  have hread : S.2.coeff 0/S.1.coeff 0=γ := by
    change (nlftSU2 (gs.drop (d+k))).2.coeff 0/(nlftSU2 (gs.drop (d+k))).1.coeff 0=γ
    calc
      _ = (gs.drop (d+k)).headD 0 := by
        cases he : gs.drop (d+k) with
        | nil => rw [he] at hlen; simp at hlen
        | cons g rest => exact rhw_suffix_nlft_head g rest
      _ = γ := hh
  have hα : 0<α := ht.2.2.2.2.1
  have ha0 : rhwSuffixReferenceA d k β R 0=α^2 := by
    change α*α=α^2
    ring
  have hapos : 0<rhwSuffixReferenceA d k β R 0 := by
    rw [ha0]
    exact pow_pos hα 2
  have hS0 : S.1.coeff 0=(α:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using ht.2.2.2.1
  have hSn : S.1.coeff 0≠0 := by
    rw [hS0]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
  have hm : γ*S.1.coeff 0=S.2.coeff 0 := by
    rw [←hread]
    exact div_mul_cancel₀ _ hSn
  rw [hS0] at hm
  have hmi := congrArg Complex.im hm
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add] at hmi
  have hratio : rhwSuffixReferenceB d k β R 0/rhwSuffixReferenceA d k β R 0=γ.im := by
    change (α*(S.2.coeff 0).im)/(α*α)=γ.im
    apply (div_eq_iff (mul_ne_zero (ne_of_gt hα) (ne_of_gt hα))).mpr
    rw [←hmi]
    ring
  refine ⟨hb,hh,hread,hα,ha0,hapos,hratio,?_⟩
  intro i
  have hi := ht.2.2.2.2.2.1 i.val
  have hAi : (S.1.coeff i.val).im=0 := hi.1
  have hBi : (S.2.coeff i.val).re=0 := hi.2
  constructor
  · change (α:ℂ)*conj (S.1.coeff i.val)=((α*(S.1.coeff i.val).re:ℝ):ℂ)
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hAi]
  · change (α:ℂ)*S.2.coeff i.val=Complex.I*((α*(S.2.coeff i.val).im:ℝ):ℂ)
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hBi]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
