module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialParameterData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # Actual arithmetic inside the three scalar packets

Integer products and sums reuse the existing Boolean implementations. The original
unreduced four-integer output is retained. Representation and control remain separate.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

def binomialIntMulBits (a b : ℤ) : ℤ × ℕ :=
  let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul a.natAbs.bits b.natAbs.bits
  let s := Bool.xor (decide (a < 0)) (decide (b < 0))
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.1),r.2+1)

def binomialIntAddBits (a b : ℤ) : ℤ × ℕ :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits (decide (a < 0)) (decide (b < 0)) a.natAbs.bits b.natAbs.bits

def binomialIntSubBits (a b : ℤ) : ℤ × ℕ := binomialIntAddBits a (-b)

/-- The common-denominator packet remains unreduced; every integer operation is executed. -/
def binomialScalarAssemblyComputed (A B D N k : ℤ) : BinomialScalarPacket × ℕ :=
  let s := binomialIntAddBits N k
  let v := binomialIntMulBits s.1 D
  let nn := binomialIntMulBits N N
  let aa := binomialIntMulBits A A
  let bb := binomialIntMulBits B B
  let sq := binomialIntAddBits aa.1 bb.1
  let w := binomialIntMulBits sq.1 nn.1
  let vv := binomialIntMulBits v.1 v.1
  let two := binomialIntMulBits 2 s.1
  let ax := binomialIntMulBits two.1 A
  let an := binomialIntMulBits ax.1 N
  let x := binomialIntMulBits an.1 D
  let bx := binomialIntMulBits two.1 B
  let bn := binomialIntMulBits bx.1 N
  let y := binomialIntMulBits bn.1 D
  let r := binomialIntSubBits vv.1 w.1
  let den := binomialIntAddBits vv.1 w.1
  (⟨x.1,y.1,r.1,den.1⟩,
    s.2+v.2+nn.2+aa.2+bb.2+sq.2+w.2+vv.2+two.2+ax.2+an.2+x.2+bx.2+bn.2+y.2+r.2+den.2)

/-- Six rational operations form the defect input; raw cross-products supply the original integers. -/
def binomialScalarPacketComputed (c : ℚ × ℚ) (N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × (ℕ × (ℕ × ℕ)) :=
  let a := binomialIntMulBits c.1.num (c.2.den : ℤ)
  let b := binomialIntMulBits c.2.num (c.1.den : ℤ)
  let d := binomialIntMulBits (c.1.den : ℤ) (c.2.den : ℤ)
  let xx := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits c.1 c.1
  let yy := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits c.2 c.2
  let sq := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits xx.1 yy.1
  let defect := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits 1 sq.1
  let nn := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (N : ℚ) (N : ℚ)
  let p := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits defect.1 nn.1
  let f := binomialRatFloorDivided p.1
  let k := binomialRegisterRoot f.1
  let out := binomialScalarAssemblyComputed a.1 b.1 d.1 (N : ℤ) (k.1.1 : ℤ)
  ((out.1,k.1.2),(a.2+b.2+d.2+xx.2+yy.2+sq.2+defect.2+nn.2+p.2+out.2,(f.2,k.2)))

def binomialScalarOpGateCap (W : ℕ) : ℕ :=
  2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W+4*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W+16*(11*W^2+1)+4*(11*W+1)

/-- Three numerator scans, then one OR and one AND supply both actual grade flags. -/
def binomialGradesComputed (t : ℚ) (u : ℚ × ℚ) : (Bool × Bool) × ℕ :=
  let a := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny t.num.natAbs.bits
  let b := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny u.1.num.natAbs.bits
  let c := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny u.2.num.natAbs.bits
  ((a.1,Bool.and a.1 (Bool.or b.1 c.1)),a.2+b.2+c.2+2)

def binomialProgramComputed (p : BinomialParameterValues) (M : ℕ) :
    (BinomialProgramPacket × List (List BinomialSqrtTrial)) × (ℕ × (ℕ × ℕ)) :=
  let U := binomialScalarPacketComputed p.internal M
  let A := binomialScalarPacketComputed p.coupling M
  let T := binomialScalarPacketComputed (p.amplitude,0) M
  let g := binomialGradesComputed p.amplitude p.internal
  ((⟨M,U.1.1,A.1.1,T.1.1,g.1.1,g.1.2⟩,[U.1.2,A.1.2,T.1.2]),
    (U.2.1+A.2.1+T.2.1+g.2,(U.2.2.1+A.2.2.1+T.2.2.1,U.2.2.2+A.2.2.2+T.2.2.2)))

def binomialProgramOpGateCap (h n : ℕ) : ℕ :=
  3*binomialScalarOpGateCap (64+48*(2*h+n+1))+3*h+2

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Packet interiors and grade flags now also feed the actual final record. -/
def binomialTargetPacketArithmetic (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) ×
      (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))) :=
  let C := binomialSourcePreprocessed τ
  let M := binomialPrecisionPreprocessed η
  let D := binomialComplexUpperComputed d C.1.2
  let Z := binomialComplexUpperComputed z C.1.2
  let V := binomialParametersComputed d z D.1.1 Z.1.1 C.1.1 C.1.2
  let P := binomialProgramComputed V.1.1 M.1
  ((⟨V.1.1.beta,P.1.1⟩,[D.1.2,Z.1.2,V.1.2]++P.1.2),
    (P.2.1,(V.2.1,(D.2.1+Z.2.1,(C.2.1,(M.2.1,(C.2.2+M.2.2,
      (D.2.2.1+Z.2.2.1+V.2.2.1+P.2.2.1,D.2.2.2+Z.2.2.2+V.2.2.2+P.2.2.2))))))))

def binomialArithmeticTotalGateCap (L : ℕ) : ℕ :=
  binomialProgramOpGateCap (1454+492*L) (5+2*L)+binomialParameterTotalGateCap L

end QuantumAlgorithmResearch.MultivarNorm
