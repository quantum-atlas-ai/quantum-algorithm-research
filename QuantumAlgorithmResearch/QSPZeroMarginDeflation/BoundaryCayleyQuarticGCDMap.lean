module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Real.Basic

/-! Rational-to-real base change preserves the degree of the exact Euclidean
source/derivative gcd. No individual real root needs a rationality certificate. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Exact gcd degree is unchanged by the injective rational coefficient map. -/
theorem boundary_cayley_quartic_gcd_map_natDegree (T : Polynomial ℚ) :
    (EuclideanDomain.gcd (T.map (Rat.castHom ℝ))
      (T.map (Rat.castHom ℝ)).derivative).natDegree =
      (EuclideanDomain.gcd T T.derivative).natDegree := by
  classical
  rw [derivative_map, gcd_map]
  exact natDegree_map_eq_of_injective (Rat.castHom ℝ).injective _

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
