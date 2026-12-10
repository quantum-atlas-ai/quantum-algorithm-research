module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialAddData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # Actual rational arithmetic around each coefficient norm root

The computed floor input and root quotient feed the enclosure. Absolute-value
sign handling, conversions and list/machine overhead remain separate.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Three additions and nine multiplications/divisions, excluding the old floor/root bills. -/
def binomialNormOpGateCap (W : ℕ) : ℕ :=
  3*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W+9*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W

/-- All rational operations in the norm enclosure use the charged arithmetic backend. -/
def binomialComplexUpperComputed (c : ℚ × ℚ) (N : ℕ) :
    (ℚ × List BinomialSqrtTrial) × (ℕ × (ℕ × ℕ)) :=
  let s := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits |c.1| |c.2|
  let x := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits c.1 c.1
  let y := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits c.2 c.2
  let sq := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits x.1 y.1
  let ss := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits s.1 s.1
  let q := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits sq.1 ss.1
  let nn := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (N : ℚ) (N : ℚ)
  let p := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits q.1 nn.1
  let f := binomialRatFloorDivided p.1
  let r := binomialRegisterRoot f.1
  let lo := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits (r.1.1 : ℚ) (N : ℚ)
  let inv := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits 1 (N : ℚ)
  let up := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits lo.1 inv.1
  let v := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits s.1 up.1
  ((v.1,r.1.2),(s.2+x.2+y.2+sq.2+ss.2+q.2+nn.2+p.2+lo.2+inv.2+up.2+v.2,(f.2,r.2)))

/-- The two computed enclosures actually supply the complete target; old bills stay separate. -/
def binomialTargetPacketNormComputed (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) ×
      (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) :=
  let C := binomialSourcePreprocessed τ
  let ε := C.1.1
  let N := C.1.2
  let M := binomialPrecisionPreprocessed η
  let D := binomialComplexUpperComputed d N
  let Z := binomialComplexUpperComputed z N
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownDivided (1-|D.1.1|/β) N
  let a := 2*β*T.1.1^2
  let P := binomialProgramAtGrid T.1.1 (d.1/β,d.2/β) (z.1/a,z.2/a) M.1
  ((⟨β,P.1.1⟩,[D.1.2,Z.1.2,T.1.2]++P.1.2),
    (D.2.1+Z.2.1,(C.2.1,(M.2.1,(C.2.2+M.2.2,
      (D.2.2.1+Z.2.2.1+T.2.1+P.2.1,D.2.2.2+Z.2.2.2+T.2.2+P.2.2))))))

end QuantumAlgorithmResearch.MultivarNorm
