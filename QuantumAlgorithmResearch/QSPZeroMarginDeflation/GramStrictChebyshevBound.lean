module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramStrictChebyshevModel
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false

/-! Proof-only scaling transports the sharp bound; all endpoint profiles still
use the original input and zero floor. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

theorem gram_strict_cheb_scale_eval (d : ℕ) (p : Fin (d+1) → ℂ) (B : ℝ) (z : ℂ) :
    (generalFloorInput (fun i => (B:ℂ)*p i)).eval z = (B:ℂ)*(generalFloorInput p).eval z := by
  simp only [generalFloorInput,laurentCoefficientPolynomial_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gram_strict_cheb_scale_gram (d : ℕ) (p : Fin (d+1) → ℂ) (B : ℝ) (z : ℂ) :
    gramCauchyLaurent (generalFloorInput (fun i => (B:ℂ)*p i)) z =
      ((B^2:ℝ):ℂ)*gramCauchyLaurent (generalFloorInput p) z := by
  unfold gramCauchyLaurent
  rw [gram_strict_cheb_scale_eval,gram_strict_cheb_scale_eval,star_mul]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem gram_strict_cheb_bound (d : ℕ) (p : Fin (d+1) → ℂ) (B : ℝ) (hB : 0<B)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ B) (ζ : ℂ) (hζ : ζ ≠ 0) :
    (gramCauchyLaurent (generalFloorInput p) ζ).re ≤ B^2*(1+Real.cosh ((d:ℝ)*Real.log ‖ζ‖))/2 := by
  let q := fun i : Fin (d+1) => ((B⁻¹:ℝ):ℂ)*p i
  have hq : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput q).eval z‖ ≤ 1 := by
    intro z hz
    rw [gram_strict_cheb_scale_eval,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    exact (mul_le_mul_of_nonneg_left (hP z hz) (inv_nonneg.mpr hB.le)).trans_eq (inv_mul_cancel₀ hB.ne')
  have h := gram_chebyshev_actual_bound d q hq ζ hζ
  have he : B^2*(gramCauchyLaurent (generalFloorInput q) ζ).re =
      (gramCauchyLaurent (generalFloorInput p) ζ).re := by
    rw [gram_strict_cheb_scale_gram,Complex.re_ofReal_mul]
    field_simp
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg B)
  rw [he] at hh
  exact hh.trans_eq (by ring)

/-- Effective floor is proof-only; it identifies arcosh and arsinh widths. -/
theorem gram_strict_cheb_parameters (d : ℕ) (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    let B := 1-δ
    let E := (B⁻¹)^2-1
    0<B ∧ B<1 ∧ 0<E ∧
    gramStrictChebyshevWidth d δ = gramChebyshevWidth d E ∧ B^2*(1+E)=1 := by
  let B := 1-δ
  let E := (B⁻¹)^2-1
  have hB : 0<B := by dsimp only [B]; linarith
  have hB1 : B<1 := by dsimp only [B]; linarith
  have hi : 1<B⁻¹ := (one_lt_inv₀ hB).mpr hB1
  have hE : 0<E := by dsimp only [E]; nlinarith
  have hident : B^2*(1+E)=1 := by dsimp only [E]; field_simp; ring
  have he : Real.arsinh (Real.sqrt E) = Real.arcosh B⁻¹ := by
    rw [show Real.sqrt E = Real.sinh (Real.arcosh B⁻¹) from (Real.sinh_arcosh hi.le).symm,Real.arsinh_sinh]
  exact ⟨hB,hB1,hE,by unfold gramStrictChebyshevWidth gramChebyshevWidth; rw [he],hident⟩

theorem gram_strict_cheb_positive (d : ℕ) (p : Fin (d+1) → ℂ) (δ : ℝ)
    (hd : 0<d) (hδ : 0<δ) (hδ1 : δ<1)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-δ)
    (ζ : ℂ) (hζ : ζ ∈ gramStrictChebyshevDomain d δ) :
    0<(gramCauchyAnnulusProfile p 0 ζ).re := by
  let B := 1-δ
  let E := (B⁻¹)^2-1
  have hp := gram_strict_cheb_parameters d δ hδ hδ1
  have hwidth : gramStrictChebyshevWidth d δ = gramChebyshevWidth d E := hp.2.2.2.1
  have ht : |Real.log ‖ζ‖| < gramChebyshevWidth d E := hwidth ▸ hζ.2
  have hc := gram_chebyshev_cosh_lt d E (Real.log ‖ζ‖) hd hp.2.2.1 ht
  have h := gram_strict_cheb_bound d p B hp.1 hP ζ hζ.1
  have hm := mul_lt_mul_of_pos_left hc (sq_pos_of_pos hp.1)
  have hi : B^2*(1+E)=1 := hp.2.2.2.2
  rw [gram_chebyshev_profile_re d p 0 ζ hζ.1]
  apply div_pos (by nlinarith only [h,hm,hi])
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (general_floor_scale_two_le p)

/-- G526: original zero-floor strict-margin profile on the exact open annulus. -/
theorem gram_strict_cheb_certificate (d : ℕ) (p : Fin (d+1) → ℂ) (δ : ℝ)
    (hd : 0<d) (hδ : 0<δ) (hδ1 : δ<1)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-δ) :
    (∀ ζ : ℂ, ζ ≠ 0 → (gramCauchyLaurent (generalFloorInput p) ζ).re ≤
      (1-δ)^2*(1+Real.cosh ((d:ℝ)*Real.log ‖ζ‖))/2) ∧
    (∀ ζ ∈ gramStrictChebyshevDomain d δ, 0<(gramCauchyAnnulusProfile p 0 ζ).re ∧
      gramCauchyAnnulusProfile p 0 ζ ≠ 0) ∧
    AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ))
      (gramStrictChebyshevDomain d δ) := by
  have hp := gram_strict_cheb_positive d p δ hd hδ hδ1 hP
  refine ⟨gram_strict_cheb_bound d p (1-δ) (by linarith) hP,?_,?_⟩
  · intro ζ hζ
    refine ⟨hp ζ hζ,?_⟩
    intro he
    have hh := hp ζ hζ
    rw [he,Complex.zero_re] at hh
    exact (lt_irrefl 0) hh
  · intro ζ hζ
    have ha : AnalyticAt ℂ (gramCauchyAnnulusProfile p 0) ζ :=
      complex_laurent_analyticAt (generalFloorProfile p 0) hζ.1
    exact ha.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hp ζ hζ)))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
