module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Exact integer recognition of a quadratic whole boundary block.
The executable output contains integer coefficients and a positive rational
squared scale, not a list of (possibly irrational) roots. Real square roots
below are mathematical interpretations, not finite dyadic execution. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Numerators of a degree-at-most-two complex polynomial and a shared denominator. -/
structure BoundaryCayleyInput where
  aRe : ℤ
  aIm : ℤ
  bRe : ℤ
  bIm : ℤ
  cRe : ℤ
  cIm : ℤ
  denominator : ℕ
  deriving Repr, DecidableEq

structure BoundaryCayleyQuartic where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  deriving Repr, DecidableEq

structure BoundaryCayleyBlock where
  u : ℤ
  v : ℤ
  w : ℤ
  deriving Repr, DecidableEq

/-- Coefficients of D²(t²+1)² minus the squared norm of the actual
homogenized input numerator, with z=(t-i)/(t+i). -/
def boundaryCayleyDefect (p : BoundaryCayleyInput) : BoundaryCayleyQuartic :=
  let r2 := p.aRe + p.bRe + p.cRe
  let r1 := 2 * (p.cIm - p.aIm)
  let r0 := -p.aRe + p.bRe - p.cRe
  let i2 := p.aIm + p.bIm + p.cIm
  let i1 := 2 * (p.aRe - p.cRe)
  let i0 := -p.aIm + p.bIm - p.cIm
  let dd := (p.denominator : ℤ)^2
  ⟨dd-r0^2-i0^2, -2*(r1*r0+i1*i0),
    2*dd-r1^2-i1^2-2*(r2*r0+i2*i0),
    -2*(r2*r1+i2*i1), dd-r2^2-i2^2⟩

def boundaryCayleyCandidate (q : BoundaryCayleyQuartic) : BoundaryCayleyBlock :=
  ⟨8*q.c4^2, 4*q.c4*q.c3, 4*q.c4*q.c2-q.c3^2⟩

/-- Exact tests: a positive quartic square with real quadratic roots.
A=0 (including a boundary root at the Cayley pole z=1) is not accepted. -/
def boundaryCayleySquareTest (q : BoundaryCayleyQuartic) : Prop :=
  0 < q.c4 ∧
  8*q.c4^2*q.c1 = q.c3*(4*q.c4*q.c2-q.c3^2) ∧
  64*q.c4^3*q.c0 = (4*q.c4*q.c2-q.c3^2)^2 ∧
  0 ≤ 3*q.c3^2-8*q.c4*q.c2

instance (q : BoundaryCayleyQuartic) : Decidable (boundaryCayleySquareTest q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def boundaryCayleySquare? (q : BoundaryCayleyQuartic) : Option BoundaryCayleyBlock :=
  if boundaryCayleySquareTest q then some (boundaryCayleyCandidate q) else none

/-- Root-free finite integer producer. Denominator validity is checked internally. -/
def boundaryCayleyRecognize (p : BoundaryCayleyInput) : Option BoundaryCayleyBlock :=
  if 0 < p.denominator then boundaryCayleySquare? (boundaryCayleyDefect p) else none

def boundaryCayleyOriginSq (b : BoundaryCayleyBlock) : ℤ :=
  (b.w-b.u)^2+b.v^2

/-- Coefficients of H times the conjugate of its constant coefficient.
Division by originSq is the normalized rational block F(0)=1. -/
def boundaryCayleyNormalizedWords (b : BoundaryCayleyBlock) : List (ℤ × ℤ) :=
  [(boundaryCayleyOriginSq b, 0),
   (-2*(b.u+b.w)*(b.w-b.u), 2*(b.u+b.w)*b.v),
   ((b.w-b.u)^2-b.v^2, -2*(b.w-b.u)*b.v)]

noncomputable section

def boundaryCayleyQuarticPolynomial (q : BoundaryCayleyQuartic) : Polynomial ℤ :=
  C q.c0 + C q.c1*X + C q.c2*X^2 + C q.c3*X^3 + C q.c4*X^4

def boundaryCayleyQuadratic (b : BoundaryCayleyBlock) : Polynomial ℤ :=
  C b.w + C b.v*X + C b.u*X^2

def boundaryCayleyInputPolynomial (p : BoundaryCayleyInput) : Polynomial ℂ :=
  C ((p.denominator : ℂ)⁻¹) *
    (C ((p.aRe : ℂ)+(p.aIm : ℂ)*Complex.I) +
     C ((p.bRe : ℂ)+(p.bIm : ℂ)*Complex.I)*X +
     C ((p.cRe : ℂ)+(p.cIm : ℂ)*Complex.I)*X^2)

/-- Reverse homogeneous Cayley transform of the recovered entire quadratic. -/
def boundaryCayleyReverse (b : BoundaryCayleyBlock) : Polynomial ℂ :=
  C ((b.w-b.u : ℤ) + (b.v : ℂ)*Complex.I) -
    C ((2*(b.u+b.w) : ℤ) : ℂ)*X +
    C ((b.w-b.u : ℤ) - (b.v : ℂ)*Complex.I)*X^2

def boundaryCayleyNormalized (b : BoundaryCayleyBlock) : Polynomial ℂ :=
  C (((b.w-b.u : ℤ) + (b.v : ℂ)*Complex.I)⁻¹) * boundaryCayleyReverse b

/-- Squared scale only. No executable real sqrt or root oracle is used. -/
def boundaryCayleyScaleSq (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock) : ℝ :=
  ((boundaryCayleyDefect p).c4 : ℝ) * (boundaryCayleyOriginSq b : ℝ) /
    (16*(p.denominator : ℝ)^2*(b.u : ℝ)^2)

/-- Algebraic interpretation of the finite block and rational squared scale. -/
def boundaryCayleyComplement (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock) : Polynomial ℂ :=
  C (Real.sqrt (boundaryCayleyScaleSq p b) : ℂ) * boundaryCayleyNormalized b

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
