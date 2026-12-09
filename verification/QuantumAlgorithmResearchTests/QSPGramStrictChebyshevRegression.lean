import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramStrictChebyshevUnit
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramStrictChebyshevRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G526: independent complete frozen literal.
example : ∀ (d : ℕ) (p : Fin (d+1) → ℂ) (δ : ℝ),
  0<d → 0<δ → δ<1 →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-δ) →
  (∀ ζ : ℂ, ζ ≠ 0 → (gramCauchyLaurent (generalFloorInput p) ζ).re ≤
    (1-δ)^2*(1+Real.cosh ((d:ℝ)*Real.log ‖ζ‖))/2) ∧
  (∀ ζ ∈ gramStrictChebyshevDomain d δ, 0<(gramCauchyAnnulusProfile p 0 ζ).re ∧
    gramCauchyAnnulusProfile p 0 ζ ≠ 0) ∧
  AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ))
    (gramStrictChebyshevDomain d δ) :=
  gram_strict_cheb_certificate
#print axioms gram_strict_cheb_certificate

-- G527: independent complete frozen literal.
example : ∀ (d : ℕ) (δ : ℝ), 0<d → 0<δ → δ<1 →
  let p := gramStrictChebyshevFamily d δ
  let r := Real.exp (gramStrictChebyshevWidth d δ)
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-δ) ∧
  1<r ∧
  gramCauchyAnnulusProfile p 0 (r:ℂ) = 0 ∧
  gramCauchyAnnulusProfile p 0 ((r:ℂ)⁻¹) = 0 ∧
  (∀ ρ : ℝ, ((∀ q : Fin (d+1) → ℂ,
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput q).eval z‖ ≤ 1-δ) →
    ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| < ρ →
      0<(gramCauchyAnnulusProfile q 0 ζ).re) ↔ ρ ≤ gramStrictChebyshevWidth d δ)) :=
  gram_strict_cheb_optimal_certificate
#print axioms gram_strict_cheb_optimal_certificate

-- G528: independent complete frozen literal.
example : ∀ (d : ℕ) (p : Fin (d+1) → ℂ),
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-(1:ℝ)) →
  (∀ i : Fin (d+1), p i=0) ∧
  (∀ ζ : ℂ, gramCauchyAnnulusProfile p 0 ζ = (1/2:ℂ)) ∧
  AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ)) Set.univ :=
  gram_strict_cheb_unit_margin
#print axioms gram_strict_cheb_unit_margin

-- A genuine nonconstant input at strict margin one half attains a zero-floor zero.
example : gramCauchyAnnulusProfile (gramStrictChebyshevFamily 1 (1/2)) 0
    (Real.exp (gramStrictChebyshevWidth 1 (1/2)):ℂ) = 0 :=
  (gram_strict_cheb_zeros 1 (1/2) (by decide) (by norm_num) (by norm_num)).2.1
-- At unit margin the origin is included, not merely the punctured plane.
example (d : ℕ) : gramCauchyAnnulusProfile (fun _ : Fin (d+1) => 0) 0 0 = (1/2:ℂ) := by
  have hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (fun _ : Fin (d+1) => 0)).eval z‖ ≤ 1-(1:ℝ) := by
    intro z _
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]
  exact (gram_strict_cheb_unit_margin d _ hp).2.1 0
-- Exact boundary zeros exclude changing OPEN to CLOSED at the maximal width.
example (d : ℕ) (δ : ℝ) (hd : 0<d) (hδ : 0<δ) (hδ1 : δ<1) :
    ¬ (∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| ≤ gramStrictChebyshevWidth d δ →
      0<(gramCauchyAnnulusProfile (gramStrictChebyshevFamily d δ) 0 ζ).re) := by
  intro hall
  have hz := gram_strict_cheb_zeros d δ hd hδ hδ1
  have hw : 0<gramStrictChebyshevWidth d δ := Real.one_lt_exp_iff.mp hz.1
  have hr : (Real.exp (gramStrictChebyshevWidth d δ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hlog : |Real.log ‖(Real.exp (gramStrictChebyshevWidth d δ):ℂ)‖| ≤ gramStrictChebyshevWidth d δ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp,abs_of_pos hw]
  have hh := hall _ hr hlog
  rw [hz.2.1,Complex.zero_re] at hh
  exact (lt_irrefl 0) hh
end Qatlib.Tests.QSPGramStrictChebyshevRegression
