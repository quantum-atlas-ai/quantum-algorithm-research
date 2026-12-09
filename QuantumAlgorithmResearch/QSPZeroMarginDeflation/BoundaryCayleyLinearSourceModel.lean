import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatContact
set_option backward.isDefEq.respectTransparency false
/-! A mathematical ORIGINAL-source promise for the unchanged executable locator.
The gcd below is only specification-side: it is not a runtime input, backend,
certificate oracle, or a cost observer. The program remains List/Rat Euclid. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

noncomputable def boundaryCayleySourceGCD (p : BoundaryCayleyInput) : Polynomial ℚ := by
  classical
  exact EuclideanDomain.gcd (boundaryCayleyRatSourcePolynomial p)
    (boundaryCayleyRatSourcePolynomial p).derivative

/-- This promise neither assumes an actual return nor supplies a root. No
whole-circle bound is needed for existence; it is needed for ALL-contact uniqueness. -/
def boundaryCayleyLinearSourcePromise (p : BoundaryCayleyInput) : Prop :=
  0 < p.denominator ∧ 0 < (boundaryCayleyDefect p).c4 ∧
    (boundaryCayleySourceGCD p).natDegree = 1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
