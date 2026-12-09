module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Exact synthetic division and multiplicity extraction at a supplied rational
point. Only integer arithmetic and equality tests execute. Coefficients remain
in ascending order; denominator scaling is explicit and no GCD is used.
A nominal-length fuel terminates repeated division, including leading zeros.
This does not locate unknown roots or assert a bit-complexity bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure BoundaryDeflationDivision where
  quotient : BoundaryReinsertionPacket
  remainder : GaussianDyadicScalar
  deriving Repr, DecidableEq

/-- The remainder uses the same denominator as the quotient. -/
def boundaryDeflationRaw (r : GaussianIntegerFraction) :
    List GaussianDyadicScalar → BoundaryDeflationDivision
  | [] => ⟨⟨1,[]⟩,(0,0)⟩
  | [c] => ⟨⟨1,[]⟩,c⟩
  | c :: b :: cs =>
    let p := boundaryDeflationRaw r (b :: cs)
    let D := r.denominator * p.quotient.denominator
    let q := gaussianIntegerScale r.denominator p.remainder ::
      p.quotient.coefficients.map (gaussianIntegerScale r.denominator)
    let v := gaussianScalarAdd (gaussianIntegerScale D c)
      (gaussianIntegerMul r.numerator p.remainder)
    ⟨⟨D,q⟩,v⟩

def boundaryDeflationDivide (a : BoundaryReinsertionPacket) (r : GaussianIntegerFraction) :
    BoundaryDeflationDivision :=
  let p := boundaryDeflationRaw r a.coefficients
  ⟨⟨a.denominator * p.quotient.denominator,p.quotient.coefficients⟩,p.remainder⟩

def boundaryDeflationZero (a : BoundaryReinsertionPacket) : Bool :=
  a.coefficients.all (fun c => c == (0,0))

structure BoundaryDeflationResult where
  residue : BoundaryReinsertionPacket
  removed : ℕ
  zeroInput : Bool
  deriving Repr, DecidableEq

/-- Division is accepted only after exact integer remainder zero. -/
def boundaryDeflationLoop (r : GaussianIntegerFraction) :
    ℕ → BoundaryReinsertionPacket → BoundaryDeflationResult
  | 0,a => ⟨a,0,false⟩
  | n+1,a =>
    let q := boundaryDeflationDivide a r
    if q.remainder = (0,0) ∧ 1 < a.coefficients.length then
      let t := boundaryDeflationLoop r n q.quotient
      ⟨t.residue,t.removed+1,false⟩
    else ⟨a,0,false⟩

/-- The zero polynomial is explicitly reported, not assigned a root count. -/
def boundaryDeflationExtract (a : BoundaryReinsertionPacket) (r : GaussianIntegerFraction) :
    BoundaryDeflationResult :=
  if boundaryDeflationZero a then ⟨a,0,true⟩
  else boundaryDeflationLoop r a.coefficients.length a

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
