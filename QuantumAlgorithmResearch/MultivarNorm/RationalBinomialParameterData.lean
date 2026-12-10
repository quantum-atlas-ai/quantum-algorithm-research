module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNormData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # Actual scalar-parameter preparation before the three packets

The already computed coefficient enclosures supply beta and the amplitude root.
Coupling is computed here and consumed directly, not recomputed inside the packet program.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

structure BinomialParameterValues where
  beta : ℚ
  amplitude : ℚ
  diagonal : ℚ × ℚ
  internal : ℚ × ℚ
  coupling : ℚ × ℚ
  deriving DecidableEq, Repr

def BinomialParameterValues.heightBits (p : BinomialParameterValues) : ℕ :=
  max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.beta).size (max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.amplitude).size
    (max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.diagonal.1).size (max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.diagonal.2).size
      (max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.internal.1).size (max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.internal.2).size
        (max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.coupling.1).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.coupling.2).size))))))

/-- Specification only: the same pure values used by the previous target producer. -/
def binomialParameterReference (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ) : BinomialParameterValues :=
  let β := rationalBinomialScale D Z ε
  let t := (binomialSqrtDownDivided (1-|D|/β) N).1.1
  let δ := (d.1/β,d.2/β)
  ⟨β,t,δ,(z.1/(2*β*t^2),z.2/(2*β*t^2)),binomialRationalCoupling t δ⟩

/-- Four additions/subtractions and fifteen multiplications/divisions. -/
def binomialParameterOpGateCap (W : ℕ) : ℕ :=
  4*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W+15*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W

def binomialParametersComputed (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ) :
    (BinomialParameterValues × List BinomialSqrtTrial) × (ℕ × (ℕ × ℕ)) :=
  let e := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits 1 ε
  let h := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits |Z| 2
  let s := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits |D| h.1
  let β := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits e.1 s.1
  let a := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits |D| β.1
  let q := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits 1 a.1
  let nn := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (N : ℚ) (N : ℚ)
  let p := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits q.1 nn.1
  let f := binomialRatFloorDivided p.1
  let r := binomialRegisterRoot f.1
  let t := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits (r.1.1 : ℚ) (N : ℚ)
  let tt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits t.1 t.1
  let b := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits 2 β.1
  let v := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits b.1 tt.1
  let d1 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d.1 β.1
  let d2 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d.2 β.1
  let u1 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits z.1 v.1
  let u2 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits z.2 v.1
  let defect := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits 1 tt.1
  let c1 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d1.1 defect.1
  let c2 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d2.1 defect.1
  ((⟨β.1,t.1,(d1.1,d2.1),(u1.1,u2.1),(c1.1,c2.1)⟩,r.1.2),
    (e.2+h.2+s.2+β.2+a.2+q.2+nn.2+p.2+t.2+tt.2+b.2+v.2+
      d1.2+d2.2+u1.2+u2.2+defect.2+c1.2+c2.2,(f.2,r.2)))

/-- Scalar packets consume the supplied coupling, rather than forming a new rational quotient. -/
def binomialProgramFromParameters (p : BinomialParameterValues) (M : ℕ) :
    (BinomialProgramPacket × List (List BinomialSqrtTrial)) × (ℕ × ℕ) :=
  let U := binomialRationalPacketDivided p.internal M
  let A := binomialRationalPacketDivided p.coupling M
  let T := binomialRationalPacketDivided (p.amplitude,0) M
  ((⟨M,U.1.1,A.1.1,T.1.1,binomialGradeEnabled p.amplitude p.internal 0,
    binomialGradeEnabled p.amplitude p.internal 1⟩,[U.1.2,A.1.2,T.1.2]),
    (U.2.1+A.2.1+T.2.1,U.2.2+A.2.2+T.2.2))

/-- All scalar inputs, including coupling, come from this charged parameter run. -/
def binomialTargetPacketParametersComputed (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) ×
      (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))) :=
  let C := binomialSourcePreprocessed τ
  let M := binomialPrecisionPreprocessed η
  let D := binomialComplexUpperComputed d C.1.2
  let Z := binomialComplexUpperComputed z C.1.2
  let V := binomialParametersComputed d z D.1.1 Z.1.1 C.1.1 C.1.2
  let P := binomialProgramFromParameters V.1.1 M.1
  ((⟨V.1.1.beta,P.1.1⟩,[D.1.2,Z.1.2,V.1.2]++P.1.2),
    (V.2.1,(D.2.1+Z.2.1,(C.2.1,(M.2.1,(C.2.2+M.2.2,
      (D.2.2.1+Z.2.2.1+V.2.2.1+P.2.1,D.2.2.2+Z.2.2.2+V.2.2.2+P.2.2)))))))

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- All seven currently charged components; scalar-packet interiors and machine costs remain separate. -/
def binomialParameterTotalGateCap (L : ℕ) : ℕ :=
  let J := 15+4*L
  let K := 2141+800*L
  let S := 126+36*L
  binomialParameterOpGateCap (1454+492*L)+2*binomialNormOpGateCap (108+36*L)+
    binomialSourceOpGateCap J+2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+
      (44*J^2+24*J+10)+132*K^2+S*(11*(2*S+1)^2+20*(2*S+1))

end QuantumAlgorithmResearch.MultivarNorm
