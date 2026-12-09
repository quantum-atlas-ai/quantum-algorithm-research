import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramChebyshevAnnulusOptimal
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramChebyshevAnnulusRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G520: independent complete literal of the frozen contract.
example : ∀ (d : ℕ) (c : Fin (d+1) → ℂ) (z : ℂ), ‖z‖=1 →
  (gramChebyshevPolynomial c z).degree ≤ d ∧
  (∀ θ : ℝ, (gramChebyshevPolynomial c z).eval (Real.cos θ) =
    ((complexLaurentEval c (Complex.exp ((θ:ℂ)*Complex.I)*z)).re +
      (complexLaurentEval c (Complex.exp ((-θ:ℂ)*Complex.I)*z)).re)/2) ∧
  (∀ t : ℝ, (gramChebyshevPolynomial c z).eval (Real.cosh t) =
    (complexLaurentEval c ((Real.exp t:ℂ)*z)).re) :=
  gram_chebyshev_representation
#print axioms gram_chebyshev_representation

-- G521: independent complete literal of the frozen contract.
example : ∀ (d : ℕ) (p : Fin (d+1) → ℂ),
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  ∀ ζ : ℂ, ζ ≠ 0 →
    (gramCauchyLaurent (generalFloorInput p) ζ).re ≤
      (1+Real.cosh ((d:ℝ)*Real.log ‖ζ‖))/2 :=
  gram_chebyshev_actual_bound
#print axioms gram_chebyshev_actual_bound

-- G522: independent complete literal of the frozen contract.
example : ∀ (d : ℕ) (p : Fin (d+1) → ℂ) (η : ℝ),
  0<d → 0<η →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| ≤ gramChebyshevWidth d (η/2) →
    η/(2*generalFloorScale p) ≤ (gramCauchyAnnulusProfile p η ζ).re :=
  gram_chebyshev_closed_budget
#print axioms gram_chebyshev_closed_budget

-- G523: independent complete literal of the frozen contract.
example : ∀ (d : ℕ) (p : Fin (d+1) → ℂ) (η : ℝ),
  0<d → 0<η →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  (∀ ζ ∈ gramChebyshevDomain d η, 0<(gramCauchyAnnulusProfile p η ζ).re ∧
    gramCauchyAnnulusProfile p η ζ ≠ 0) ∧
  AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p η ζ))
    (gramChebyshevDomain d η) :=
  gram_chebyshev_open_certificate
#print axioms gram_chebyshev_open_certificate

-- G524: independent complete literal of the frozen contract.
example : ∀ (d : ℕ) (η : ℝ), 0<d → 0<η →
  let r := Real.exp (gramChebyshevWidth d η)
  1<r ∧ Real.log r = gramChebyshevWidth d η ∧
  gramCauchyAnnulusProfile (gramSharpCoefficients d) η (r:ℂ) = 0 ∧
  gramCauchyAnnulusProfile (gramSharpCoefficients d) η ((r:ℂ)⁻¹) = 0 :=
  gram_chebyshev_boundary_zeros
#print axioms gram_chebyshev_boundary_zeros

-- G525: independent complete literal of the frozen contract.
example : ∀ (d : ℕ) (η ρ : ℝ), 0<d → 0<η →
  ((∀ p : Fin (d+1) → ℂ,
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| < ρ →
      0<(gramCauchyAnnulusProfile p η ζ).re) ↔ ρ ≤ gramChebyshevWidth d η) :=
  gram_chebyshev_maximal_open
#print axioms gram_chebyshev_maximal_open

-- Every positive floor, not only the small-floor domain of R80.
example (d : ℕ) (hd : 0<d) :
    gramCauchyAnnulusProfile (gramSharpCoefficients d) 2
      (Real.exp (gramChebyshevWidth d 2):ℂ) = 0 :=
  (gram_chebyshev_boundary_zeros d 2 hd (by norm_num)).2.2.1
-- A strictly larger half-width fails on an actual original valid input.
example (d : ℕ) (η : ℝ) (hd : 0<d) (hη : 0<η) :
    ¬ (∀ p : Fin (d+1) → ℂ,
      (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
      ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| < gramChebyshevWidth d η+1 →
        0<(gramCauchyAnnulusProfile p η ζ).re) := by
  rw [gram_chebyshev_maximal_open d η (gramChebyshevWidth d η+1) hd hη]
  linarith
-- Zero bandwidth is included in the generic representation.
example (c : Fin 1 → ℂ) (t : ℝ) :
    (gramChebyshevPolynomial c 1).eval (Real.cosh t) =
      (complexLaurentEval c (Real.exp t:ℂ)).re := by
  simpa only [mul_one] using gram_chebyshev_cosh 0 c 1 (by norm_num) t
end Qatlib.Tests.QSPGramChebyshevAnnulusRegression
