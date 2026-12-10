module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarData
public import Mathlib.Data.Nat.Size
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! # Finite integer packets for the already certified scalar gates -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Three signed numerators share one positive denominator on valid inputs. -/
structure BinomialScalarPacket where
  x : ℤ
  y : ℤ
  r : ℤ
  den : ℤ
  deriving DecidableEq, Repr

def BinomialScalarPacket.decode (p : BinomialScalarPacket) : ℚ × ℚ × ℚ :=
  ((p.x : ℚ)/p.den, (p.y : ℚ)/p.den, (p.r : ℚ)/p.den)

/-- Magnitude bits plus one sign bit per signed numerator. -/
def BinomialScalarPacket.bits (p : BinomialScalarPacket) : ℕ :=
  p.x.natAbs.size+p.y.natAbs.size+p.r.natAbs.size+p.den.natAbs.size+3

def binomialCommonInput (A B : ℤ) (D : ℕ) : ℚ × ℚ :=
  ((A : ℚ)/(D : ℚ), (B : ℚ)/(D : ℚ))

def binomialPacketRoot (A B : ℤ) (D N : ℕ) : ℕ :=
  Nat.sqrt ⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊

/-- The denominator is intentionally unreduced, making the storage bound explicit. -/
def binomialIntegerPacket (A B : ℤ) (D N : ℕ) : BinomialScalarPacket :=
  let k : ℤ := binomialPacketRoot A B D N
  let v : ℤ := (N+k)*D
  let w : ℤ := (A^2+B^2)*N^2
  ⟨2*(N+k)*A*N*D, 2*(N+k)*B*N*D, v^2-w, v^2+w⟩

/-- Every Gaussian-rational pair has a canonical common-denominator input. -/
def binomialRationalPacket (c : ℚ × ℚ) (N : ℕ) : BinomialScalarPacket :=
  binomialIntegerPacket (c.1.num*c.2.den) (c.2.num*c.1.den) (c.1.den*c.2.den) N

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- One executed bit trial; the square is saved rather than recomputed in the trace. -/
structure BinomialSqrtTrial where
  bit : ℕ
  candidate : ℕ
  square : ℕ
  deriving DecidableEq, Repr

/-- Descending binary trials, with explicit halving and no square-root primitive. -/
def binomialSqrtRun (n : ℕ) : ℕ → ℕ → ℕ → ℕ × List BinomialSqrtTrial
  | 0, a, _ => (a, [])
  | k+1, a, p =>
    let b := p/2
    let c := a+b
    let s := c*c
    let r := binomialSqrtRun n k (if s ≤ n then c else a) b
    (r.1, ⟨b,c,s⟩ :: r.2)

/-- One initial binary shift, followed by exactly size(n) actual trials. -/
def binomialBinarySqrt (n : ℕ) : ℕ × List BinomialSqrtTrial :=
  binomialSqrtRun n n.size 0 (1 <<< n.size)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- An integer packet together with the binary root execution that produced it. -/
def binomialIntegerPacketBinary (A B : ℤ) (D N : ℕ) : BinomialScalarPacket × List BinomialSqrtTrial :=
  let run := binomialBinarySqrt
    ⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊
  let k : ℤ := run.1
  let v : ℤ := (N+k)*D
  let w : ℤ := (A^2+B^2)*N^2
  (⟨2*(N+k)*A*N*D, 2*(N+k)*B*N*D, v^2-w, v^2+w⟩, run.2)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm






/-- Only multiplication Boolean gates are charged; conversion and all other operations are separate. -/
def binomialSqrtRunBitSquares (n : ℕ) : ℕ → ℕ → ℕ → (ℕ × List BinomialSqrtTrial) × ℕ
  | 0, a, _ => ((a,[]),0)
  | k+1, a, p =>
    let b := p/2
    let c := a+b
    let m := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul c.bits c.bits
    let s := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue m.1
    let r := binomialSqrtRunBitSquares n k (if s ≤ n then c else a) b
    ((r.1.1,⟨b,c,s⟩::r.1.2),m.2+r.2)

def binomialBinarySqrtBitSquares (n : ℕ) : (ℕ × List BinomialSqrtTrial) × ℕ :=
  binomialSqrtRunBitSquares n n.size 0 (1 <<< n.size)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm





end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Addition, square and comparison are Boolean-computed; halving/conversion remain separate. -/
def binomialSqrtRunBitArithmetic (n : ℕ) : ℕ → ℕ → ℕ → (ℕ × List BinomialSqrtTrial) × ℕ
  | 0, a, _ => ((a,[]),0)
  | k+1, a, p =>
    let b := p/2
    let add := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatAdd a b
    let c := add.1
    let mul := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul c.bits c.bits
    let s := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue mul.1
    let cmp := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatLE s n
    let r := binomialSqrtRunBitArithmetic n k (if cmp.1 then c else a) b
    ((r.1.1,⟨b,c,s⟩::r.1.2),add.2+mul.2+cmp.2+r.2)

def binomialBinarySqrtBitArithmetic (n : ℕ) : (ℕ × List BinomialSqrtTrial) × ℕ :=
  binomialSqrtRunBitArithmetic n n.size 0 (1 <<< n.size)

/-- Reconstruct the saved accumulator as candidate-bit; w is the root input width. -/
def BinomialSqrtTrial.arithmeticGates (w : ℕ) (t : BinomialSqrtTrial) : ℕ :=
  5*max (t.candidate-t.bit).size t.bit.size+11*t.candidate.size^2+
    5*max t.square.size w

end QuantumAlgorithmResearch.MultivarNorm
