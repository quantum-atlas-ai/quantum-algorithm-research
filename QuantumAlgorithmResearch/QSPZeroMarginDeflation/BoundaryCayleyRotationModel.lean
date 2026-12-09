import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleModel
set_option backward.isDefEq.respectTransparency false
/-! Actual integer rotation and denominator-cleared DYADIC output. The program
reads only original integer input and precision; no mathematical gcd, complex
root/canonical choice, real sqrt, or proof is an executable input. Reference,
pullback and gamma below are mathematical observers, not runtime primitives. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Exact coefficient rotation P'(z)=P(eta*z), with no amplitude reduction. -/
def boundaryCayleyRotateInput (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult) :
    BoundaryCayleyInput :=
  let A := r.etaRe
  let B := r.etaIm
  let E : ℤ := r.etaDen
  ⟨p.aRe*E^2, p.aIm*E^2,
    (p.bRe*A-p.bIm*B)*E, (p.bRe*B+p.bIm*A)*E,
    p.cRe*(A^2-B^2)-p.cIm*(2*A*B),
    p.cRe*(2*A*B)+p.cIm*(A^2-B^2), p.denominator*r.etaDen^2⟩

def boundaryCayleyRotationShift (r : BoundaryCayleyContactResult) (s : ℕ) : ℕ :=
  s + 2*r.etaDen.size + 4

def boundaryCayleyRotationQuotient (r : BoundaryCayleyContactResult) (s : ℕ) : ℕ :=
  2^(boundaryCayleyRotationShift r s) / r.etaDen^2

/-- An exact INTEGER matrix, not coefficientwise rounding. A single shared
quotient makes the common numerator divisible by every degree<=2 denominator. -/
def boundaryCayleyClearRotateAt (r : BoundaryCayleyContactResult)
    (a : GaussianDyadicArray 2) (shift quotient : ℕ) : GaussianDyadicArray 2 :=
  let A := r.etaRe
  let B := r.etaIm
  let E : ℤ := r.etaDen
  let h : ℤ := quotient
  ⟨a.precision+shift,#v[
    (E^2*h*a.coefficients[0].1, E^2*h*a.coefficients[0].2),
    (E*h*(A*a.coefficients[1].1+B*a.coefficients[1].2),
      E*h*(A*a.coefficients[1].2-B*a.coefficients[1].1)),
    (h*((A^2-B^2)*a.coefficients[2].1+(2*A*B)*a.coefficients[2].2),
      h*((A^2-B^2)*a.coefficients[2].2-(2*A*B)*a.coefficients[2].1))]⟩

def boundaryCayleyClearRotate (r : BoundaryCayleyContactResult)
    (a : GaussianDyadicArray 2) (s : ℕ) : GaussianDyadicArray 2 :=
  boundaryCayleyClearRotateAt r a (boundaryCayleyRotationShift r s)
    (boundaryCayleyRotationQuotient r s)

structure BoundaryCayleyRotationResult where
  contact : BoundaryCayleyContactResult
  rotated : BoundaryCayleyKnownPoleResult
  shift : ℕ
  quotient : ℕ
  output : GaussianDyadicArray 2
  deriving Repr, DecidableEq

/-- The actual two-stage finite producer. The power and quotient are shared
between the stored trace and output matrix; no result polynomial is synthesized
from a noncomputable canonical comparison. -/
def boundaryCayleyRotationRun (p : BoundaryCayleyInput) (s : ℕ) :
    Option BoundaryCayleyRotationResult :=
  match boundaryCayleyContactRun p with
  | none => none
  | some r =>
    match boundaryCayleyKnownPoleRun (boundaryCayleyRotateInput p r) (s+2) with
    | none => none
    | some k =>
      let shift := boundaryCayleyRotationShift r s
      let quotient := 2^shift / r.etaDen^2
      let output := boundaryCayleyClearRotateAt r (boundaryCayleyKnownPoleOutput k) shift quotient
      some ⟨r,k,shift,quotient,output⟩

/-- Mathematical comparison only; never returned instead of an actual array. -/
noncomputable def boundaryCayleyRotationPullback (r : BoundaryCayleyContactResult)
    (Q : Polynomial ℂ) : Polynomial ℂ :=
  Q.comp (C (star (boundaryCayleyContactPoint r))*X)

noncomputable def boundaryCayleyRotationGamma (r : BoundaryCayleyContactResult) (s : ℕ) : ℝ :=
  ((r.etaDen^2 * boundaryCayleyRotationQuotient r s : ℕ) : ℝ) /
    (2:ℝ)^(boundaryCayleyRotationShift r s)

/-- One UNSCALED source-only comparison, fixed before all target precisions.
Only the approximate finite output is multiplied by the near-one gamma. -/
noncomputable def boundaryCayleyRotationReference (p : BoundaryCayleyInput) : Polynomial ℂ :=
  match boundaryCayleyContactRun p with
  | none => 0
  | some r => boundaryCayleyRotationPullback r
      (boundaryCayleyKnownPoleReference (boundaryCayleyRotateInput p r))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
