module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialProgramPacketData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! # Boolean long division supplying rational floor and root input

Values are computed by Boolean comparison and complemented addition, not Nat.div.
Gate counts exclude representation conversion, list/control work and rational preprocessing.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm



/-- The canonical rational denominator is positive; negative values retain Nat.floor's zero cutoff. -/
def binomialRatFloorDivided (q : ℚ) : ℕ × ℕ :=
  if q.num < 0 then (0,0) else
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod q.den.bits q.num.natAbs.bits
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.quotient,r.gates)

/-- The Boolean division output actually supplies the register root, with separate component bills. -/
def binomialSqrtDownDivided (q : ℚ) (N : ℕ) : (ℚ × List BinomialSqrtTrial) × (ℕ × ℕ) :=
  let f := binomialRatFloorDivided (q*(N : ℚ)^2)
  let r := binomialRegisterRoot f.1
  (((r.1.1 : ℚ)/N,r.1.2),(f.2,r.2))

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Root values and traces are paired with separate division and root gate bills. -/
def binomialFloorRootDivided (p : ℚ) : (ℕ × List BinomialSqrtTrial) × (ℕ × ℕ) :=
  let f := binomialRatFloorDivided p
  let r := binomialRegisterRoot f.1
  (r.1,(f.2,r.2))

def binomialComplexUpperDivided (c : ℚ × ℚ) (ε : ℚ) :
    (ℚ × List BinomialSqrtTrial) × (ℕ × ℕ) :=
  let s := rationalBinomialComplexSize c
  let N := rationalBinomialGrid ε
  let r := binomialSqrtDownDivided (rationalBinomialComplexSquare c/s^2) N
  ((s*(r.1.1+1/(N : ℚ)),r.1.2),r.2)

def binomialIntegerPacketDivided (A B : ℤ) (D N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × (ℕ × ℕ) :=
  let r := binomialFloorRootDivided
    ((1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2)
  let k : ℤ := r.1.1
  let v : ℤ := (N+k)*D
  let w : ℤ := (A^2+B^2)*N^2
  ((⟨2*(N+k)*A*N*D,2*(N+k)*B*N*D,v^2-w,v^2+w⟩,r.1.2),r.2)

def binomialRationalPacketDivided (c : ℚ × ℚ) (N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × (ℕ × ℕ) :=
  binomialIntegerPacketDivided (c.1.num*c.2.den) (c.2.num*c.1.den) (c.1.den*c.2.den) N

def binomialProgramPacketDivided (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    (BinomialProgramPacket × List (List BinomialSqrtTrial)) × (ℕ × ℕ) :=
  let N := binomialScalarPrecisionGrid η
  let U := binomialRationalPacketDivided u N
  let A := binomialRationalPacketDivided (binomialRationalCoupling t d) N
  let T := binomialRationalPacketDivided (t,0) N
  ((⟨N,U.1.1,A.1.1,T.1.1,binomialGradeEnabled t u 0,binomialGradeEnabled t u 1⟩,
    [U.1.2,A.1.2,T.1.2]),(U.2.1+A.2.1+T.2.1,U.2.2+A.2.2+T.2.2))

/-- Six root-input floors now use Boolean division; ceil grids and rational arithmetic are unchanged. -/
def binomialTargetPacketDivided (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) × (ℕ × ℕ) :=
  let ε := rationalBinomialComplexSlack τ
  let D := binomialComplexUpperDivided d ε
  let Z := binomialComplexUpperDivided z ε
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownDivided (1-|D.1.1|/β) (rationalBinomialGrid ε)
  let a := 2*β*T.1.1^2
  let P := binomialProgramPacketDivided T.1.1 (d.1/β,d.2/β) (z.1/a,z.2/a) η
  ((⟨β,P.1.1⟩,[D.1.2,Z.1.2,T.1.2]++P.1.2),
    (D.2.1+Z.2.1+T.2.1+P.2.1,D.2.2+Z.2.2+T.2.2+P.2.2))

end QuantumAlgorithmResearch.MultivarNorm
