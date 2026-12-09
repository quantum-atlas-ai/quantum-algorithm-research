import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWSuffixReferencePurity
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
import Qatlib.Papers.RydbergMaxCut26.RatioBounds.Hypergeometric
open Qatlib.Papers.RydbergMaxCut26.RatioBounds.Hypergeom
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped ComplexConjugate
theorem rhw_suffix_nlft_origin_positive (gs : List ℂ) :
    ((nlftSU2 gs).1.coeff 0).im=0 ∧ 0<((nlftSU2 gs).1.coeff 0).re := by
  rw [nlftSU2_fst_coeff_zero]
  simp only [Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨trivial,?_⟩
  apply List.prod_pos
  intro x hx
  obtain ⟨g,_hg,rfl⟩ := List.mem_map.mp hx
  exact inv_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg g)))

theorem rhw_suffix_nlft_head (g : ℂ) (gs : List ℂ) :
    (nlftSU2 (g::gs)).2.coeff 0/(nlftSU2 (g::gs)).1.coeff 0=g := by
  let c : ℝ := (Real.sqrt (1+Complex.normSq g))⁻¹
  have hc : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (inv_pos.mpr
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg g)))))
  have hA : (nlftSU2 gs).1.coeff 0≠0 := by
    intro h
    have hh := (rhw_suffix_nlft_origin_positive gs).2
    rw [h,Complex.zero_re] at hh
    exact (lt_irrefl _ hh)
  change ((c:ℂ) • (X*(nlftSU2 gs).2+g • (nlftSU2 gs).1)).coeff 0 /
    ((c:ℂ) • ((nlftSU2 gs).1-conj g • (X*(nlftSU2 gs).2))).coeff 0=g
  simp only [coeff_smul,coeff_add,coeff_sub,smul_eq_mul]
  have hX : (X*(nlftSU2 gs).2).coeff 0=0 := by simp
  rw [hX,mul_zero,sub_zero,zero_add]
  rw [mul_comm g,←mul_assoc]
  exact mul_div_cancel_left₀ g (mul_ne_zero hc hA)

theorem rhw_suffix_gamma_length (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) :
    (rhwSuffixReferenceGammas d β R).length=2*d+1 :=
  layerStripSU2_gammas_length _ _ _

theorem rhw_suffix_nlft_purity (gs : List ℂ) (hg : ∀ g∈gs, g.re=0) :
    (∀ i : ℕ, ((nlftSU2 gs).1.coeff i).im=0) ∧
    (∀ i : ℕ, ((nlftSU2 gs).2.coeff i).re=0) := by
  induction gs with
  | nil =>
    constructor
    · intro i
      change ((1:Polynomial ℂ).coeff i).im=0
      rw [Polynomial.coeff_one]
      split_ifs <;> rfl
    · simp [nlftSU2]
  | cons g rest ih =>
    have hgr : g.re=0 := hg g (by simp)
    have hr := ih (fun a ha => hg a (by simp [ha]))
    have hX : ∀ i : ℕ, ((X*(nlftSU2 rest).2).coeff i).re=0 := by
      intro i
      cases i with
      | zero => simp
      | succ i => simpa only [coeff_X_mul] using hr.2 i
    constructor
    · intro i
      simp [nlftSU2,coeff_smul,smul_eq_mul,Complex.mul_im,Complex.mul_re,hgr,hr.1 i,hX i]
    · intro i
      simp [nlftSU2,coeff_smul,smul_eq_mul,Complex.mul_im,Complex.mul_re,hgr,hr.1 i,hX i]

/-- Complete original frozen G578. -/
theorem rhw_actual_suffix_support_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  let gs := (rhwSuffixReferenceGammas d β R).drop (d+k)
  let S := rhwSuffixReferenceTail d k β R
  gs.length=d-k+1 ∧ S.1.natDegree≤d-k ∧ S.2.natDegree≤d-k ∧
  (S.1.coeff 0).im=0 ∧ 0<(S.1.coeff 0).re ∧
  (∀ i : ℕ, (S.1.coeff i).im=0 ∧ (S.2.coeff i).re=0) ∧
  S.1*conjRevN (d-k) S.1+S.2*conjRevN (d-k) S.2=X^(d-k) ∧
  (∀ z : ℂ, ‖z‖=1 → ‖S.1.eval z‖^2+‖S.2.eval z‖^2=1) := by
  intro d β R hp hs hR k hk
  let gs := (rhwSuffixReferenceGammas d β R).drop (d+k)
  have hlen : gs.length=d-k+1 := by
    dsimp only [gs]
    rw [List.length_drop,rhw_suffix_gamma_length]
    omega
  have hg : ∀ g∈gs, g.re=0 := by
    intro g hm
    exact (rhw_original_reference_purity_certificate d β R hp hs hR).1 g (List.mem_of_mem_drop hm)
  have ho := rhw_suffix_nlft_origin_positive gs
  have hi := rhw_suffix_nlft_purity gs hg
  refine ⟨hlen,?_,?_,ho.1,ho.2,fun i => ⟨hi.1 i,hi.2 i⟩,?_,?_⟩
  · change (nlftSU2 gs).1.natDegree ≤ d-k
    simpa only [hlen,Nat.add_sub_cancel] using nlftSU2_fst_natDegree_le gs
  · change (nlftSU2 gs).2.natDegree ≤ d-k
    simpa only [hlen,Nat.add_sub_cancel] using nlftSU2_snd_natDegree_le gs
  · change (nlftSU2 gs).1*conjRevN (d-k) (nlftSU2 gs).1+
      (nlftSU2 gs).2*conjRevN (d-k) (nlftSU2 gs).2=X^(d-k)
    simpa only [hlen,Nat.add_sub_cancel] using nlftSU2_identity gs
  · intro z hz
    change ‖(nlftSU2 gs).1.eval z‖^2+‖(nlftSU2 gs).2.eval z‖^2=1
    simpa only [Complex.normSq_eq_norm_sq] using nlftSU2_circle_norm gs z hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
