module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Exact conversion of the original three dyadic coefficient pairs. The
observers below measure explicit output words, not execution or peak space.
The contact promise is used only in proofs, never as an executable oracle. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def boundaryCayleyFromDyadic (a : GaussianDyadicArray 2) : BoundaryCayleyInput :=
  ⟨a.coefficients[0].1, a.coefficients[0].2,
    a.coefficients[1].1, a.coefficients[1].2,
    a.coefficients[2].1, a.coefficients[2].2, 2^a.precision⟩

def boundaryCayleyDyadicMagnitudes (a : GaussianDyadicArray 2) : List ℕ :=
  [a.coefficients[0].1.natAbs, a.coefficients[0].2.natAbs,
   a.coefficients[1].1.natAbs, a.coefficients[1].2.natAbs,
   a.coefficients[2].1.natAbs, a.coefficients[2].2.natAbs]

def boundaryCayleyDyadicMass (a : GaussianDyadicArray 2) : ℕ :=
  (boundaryCayleyDyadicMagnitudes a).sum

def boundaryCayleyDyadicNumeratorBits (a : GaussianDyadicArray 2) : ℕ :=
  ((boundaryCayleyDyadicMagnitudes a).map Nat.size).sum

/-- Six signs, six numerator magnitudes and an explicit unsigned denominator.
Headers, allocation, computation and peak lifetime are NOT measured here. -/
def boundaryCayleyExplicitInputBits (p : BoundaryCayleyInput) : ℕ :=
  p.denominator.size + p.aRe.natAbs.size + p.aIm.natAbs.size +
    p.bRe.natAbs.size + p.bIm.natAbs.size + p.cRe.natAbs.size + p.cIm.natAbs.size + 6

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
