import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PiBinaryPrecomputeData
set_option backward.isDefEq.respectTransparency false
/-! Actual finite signed bit and wire-index description emission.
The declared scan model prices bit extraction, counters, signs and copied
pointer words. Host runtime/instrumentation and full DAG factory assembly
are separate; no mathematical word label is executed to obtain output bits. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

structure Q1LiteralBitsRun where
  value : List Bool
  charge : ℕ
structure Q1LiteralPointerRun where
  value : List ℕ
  charge : ℕ
structure Q1AngleLiteralDescriptorRun where
  magnitudeWidth : ℕ
  divWidth : ℕ
  numerator : List ℕ
  denominator : List ℕ
  charge : ℕ

def q1LiteralBitsAux : ℕ → ℕ → Bool → Q1LiteralBitsRun
  | 0,n,s => ⟨[s],4*(n.size+1)+32⟩
  | w+1,n,s =>
    let r := q1LiteralBitsAux w (n/2) s
    ⟨decide (n%2=1)::r.value,r.charge+4*(n.size+1)+16*(w.size+1)+32⟩
def q1LiteralBits (w : ℕ) (z : ℤ) : Q1LiteralBitsRun :=
  let r := q1LiteralBitsAux w z.natAbs (decide (z<0))
  ⟨r.value,r.charge+16*(z.natAbs.size+1)+32⟩
def q1LiteralBitsChargeBound (w : ℕ) (z : ℤ) : ℕ := 64*(w+z.natAbs.size+8)^2

def q1LiteralPointers (zeroWire oneWire w : ℕ) (z : ℤ) : Q1LiteralPointerRun :=
  let r := q1LiteralBits w z
  let perItem := 16*(zeroWire.size+oneWire.size+2)+16*(w.size+1)+32
  let setup := 16*(zeroWire.size+oneWire.size+w.size+4)
  ⟨r.value.map (fun b => if b then oneWire else zeroWire),r.charge+r.value.length*perItem+setup⟩
def q1LiteralPointersChargeBound (zeroWire oneWire w : ℕ) (z : ℤ) : ℕ :=
  4096*(w+z.natAbs.size+zeroWire.size+oneWire.size+16)^2

def q1AngleLiteralDescriptor (N n q : ℕ) : Q1AngleLiteralDescriptorRun :=
  let p := q1AngleLiteralBinaryPrecompute N q
  let w := max (max p.numerator.natAbs.size p.denominator.size) n+1
  let R := w+w+q
  let num := q1LiteralPointers n (n+1) w p.numerator
  let den := q1LiteralPointers n (n+1) R (p.denominator:ℤ)
  let setup := q1PiBinaryPrimitiveCharge [(N:ℤ),(n:ℤ),(q:ℤ),p.numerator,
    (p.denominator:ℤ),(w:ℤ),(R:ℤ),((n+1:ℕ):ℤ)]
  ⟨w,R,num.value,den.value,p.charge+num.charge+den.charge+setup⟩
def q1AngleLiteralDescriptorChargeBound (N n q : ℕ) : ℕ :=
  1099511627776*(q+N.size+n+16)^5

end QuantumAlgorithmResearch.RitzQuantumAccess
