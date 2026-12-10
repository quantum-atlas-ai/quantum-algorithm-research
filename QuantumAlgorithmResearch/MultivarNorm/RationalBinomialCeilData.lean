module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDivisionData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! # Boolean ceilings and shared grid generation

Remainder OR-reduction and both increments are charged, rather than using Nat.ceil.
Rational preprocessing, sign tests, conversions and list/control costs remain separate.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm


/-- Quotient plus the actual nonzero-remainder flag; nonpositive values are clipped to zero. -/
def binomialRatCeilBits (q : ℚ) : List Bool × ℕ :=
  if q.num ≤ 0 then ([],0) else
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod q.den.bits q.num.natAbs.bits
    let nz := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny r.remainder
    let a := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd (max r.quotient.length 1) r.quotient [nz.1] false
    (a.1,r.gates+nz.2+a.2)

/-- The second increment supplies the strictly positive grid, without decoding in between. -/
def binomialRatGridCeil (q : ℚ) : ℕ × ℕ :=
  let c := binomialRatCeilBits q
  let a := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd (max c.1.length 1) c.1 [true] false
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a.1,c.2+a.2)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- A supplied source grid is shared by the two norm roots and the amplitude root. -/
def binomialComplexUpperAtGrid (c : ℚ × ℚ) (N : ℕ) :
    (ℚ × List BinomialSqrtTrial) × (ℕ × ℕ) :=
  let s := rationalBinomialComplexSize c
  let r := binomialSqrtDownDivided (rationalBinomialComplexSquare c/s^2) N
  ((s*(r.1.1+1/(N : ℚ)),r.1.2),r.2)

/-- All three scalar packets use the very same supplied precision grid. -/
def binomialProgramAtGrid (t : ℚ) (d u : ℚ × ℚ) (M : ℕ) :
    (BinomialProgramPacket × List (List BinomialSqrtTrial)) × (ℕ × ℕ) :=
  let U := binomialRationalPacketDivided u M
  let A := binomialRationalPacketDivided (binomialRationalCoupling t d) M
  let T := binomialRationalPacketDivided (t,0) M
  ((⟨M,U.1.1,A.1.1,T.1.1,binomialGradeEnabled t u 0,binomialGradeEnabled t u 1⟩,
    [U.1.2,A.1.2,T.1.2]),(U.2.1+A.2.1+T.2.1,U.2.2+A.2.2+T.2.2))

/-- Only two grids are computed. Their bill is separate from the six floor/root bills. -/
def binomialTargetPacketGridded (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) × (ℕ × (ℕ × ℕ)) :=
  let ε := rationalBinomialComplexSlack τ
  let N := binomialRatGridCeil (4*(1+ε)/ε)
  let M := binomialRatGridCeil (12/η^2)
  let D := binomialComplexUpperAtGrid d N.1
  let Z := binomialComplexUpperAtGrid z N.1
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownDivided (1-|D.1.1|/β) N.1
  let a := 2*β*T.1.1^2
  let P := binomialProgramAtGrid T.1.1 (d.1/β,d.2/β) (z.1/a,z.2/a) M.1
  ((⟨β,P.1.1⟩,[D.1.2,Z.1.2,T.1.2]++P.1.2),
    (N.2+M.2,(D.2.1+Z.2.1+T.2.1+P.2.1,D.2.2+Z.2.2+T.2.2+P.2.2)))

end QuantumAlgorithmResearch.MultivarNorm
