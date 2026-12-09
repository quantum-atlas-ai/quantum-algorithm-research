module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Nonzero whole-boundary branches at the omitted Cayley point. The new
packet has its own positive n/d: the old u²-based scale is NOT used at u=0.
Fully saturated zero-complement and nonsquare mixed branches are rejected. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

inductive BoundaryCayleyPoleKind where
  | quadratic
  | constant
  deriving Repr, DecidableEq

structure BoundaryCayleyPolePacket where
  kind : BoundaryCayleyPoleKind
  block : BoundaryCayleyBlock
  numerator : ℕ
  denominator : ℕ
  deriving Repr, DecidableEq

def boundaryCayleyPoleQuadraticPacket (p : BoundaryCayleyInput) : BoundaryCayleyPolePacket :=
  let q := boundaryCayleyDefect p
  let b : BoundaryCayleyBlock := ⟨0,2*q.c2,q.c1⟩
  ⟨.quadratic,b,1,64*q.c2.toNat*p.denominator^2*(boundaryCayleyOriginSq b).toNat⟩

def boundaryCayleyPoleConstantPacket (p : BoundaryCayleyInput) : BoundaryCayleyPolePacket :=
  ⟨.constant,⟨0,0,1⟩,(boundaryCayleyDefect p).c0.toNat,16*p.denominator^2⟩

/-- Exact integer tests. In the quadratic branch c0=c1=0 is permitted. -/
def boundaryCayleyPoleRecognize (p : BoundaryCayleyInput) : Option BoundaryCayleyPolePacket :=
  let q := boundaryCayleyDefect p
  if 0 < p.denominator ∧ q.c4 = 0 ∧ q.c3 = 0 then
    if 0 < q.c2 ∧ q.c1^2 = 4*q.c2*q.c0 then
      some (boundaryCayleyPoleQuadraticPacket p)
    else if q.c2 = 0 ∧ q.c1 = 0 ∧ 0 < q.c0 then
      some (boundaryCayleyPoleConstantPacket p)
    else none
  else none

structure BoundaryCayleyPoleFiniteResult where
  packet : BoundaryCayleyPolePacket
  root : BoundaryCayleySqrtResult
  output : GaussianDyadicArray 2
  deriving Repr, DecidableEq

def boundaryCayleyPoleFiniteBuild (a : BoundaryCayleyPolePacket) (s : ℕ) :
    BoundaryCayleyPoleFiniteResult :=
  let root := boundaryCayleySqrtRun a.numerator a.denominator s
  let words := (boundaryCayleyIntegerWords a.block).map
    (fun w => ((root.word : ℤ)*w.1,(root.word : ℤ)*w.2))
  ⟨a,root,⟨root.precision,words⟩⟩

def boundaryCayleyPoleFiniteRun (p : BoundaryCayleyInput) (s : ℕ) :
    Option BoundaryCayleyPoleFiniteResult :=
  match boundaryCayleyPoleRecognize p with
  | none => none
  | some a => some (boundaryCayleyPoleFiniteBuild a s)

/-- Mathematical root of the linear factor; not executed or requested by the producer. -/
noncomputable def boundaryCayleyPoleRoot (b : BoundaryCayleyBlock) : ℂ :=
  ((b.w : ℂ)+(b.v : ℂ)*Complex.I)/((b.w : ℂ)-(b.v : ℂ)*Complex.I)

/-- New positive comparison; NEVER the old zero u²-based complement. -/
noncomputable def boundaryCayleyPoleComplement (a : BoundaryCayleyPolePacket) : Polynomial ℂ :=
  Polynomial.C (Real.sqrt ((a.numerator : ℝ)/(a.denominator : ℝ)) : ℂ) *
    boundaryCayleyWordPolynomial a.block

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
