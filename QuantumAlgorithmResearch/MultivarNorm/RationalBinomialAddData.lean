module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSignedData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # Signed bit-list sums and actual rational addition

Sign XOR, magnitude comparison and the selected adder/subtractor are charged.
Representation conversion, sign-tag reads, branches and allocation remain separate.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm




end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

def binomialSourceOpGateCap (J : ℕ) : ℕ :=
  2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap J+4*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap J

/-- Six charged rational operations supply both slack and the shared source grid. -/
def binomialSourcePreprocessed (τ : ℚ) : (ℚ × ℕ) × (ℕ × ℕ) :=
  let a := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits 1 τ
  let b := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits 4 a.1
  let ε := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits τ b.1
  let c := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits 1 ε.1
  let d := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits 4 c.1
  let q := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d.1 ε.1
  let N := binomialRatGridCeil q.1
  ((ε.1,N.1),(a.2+b.2+ε.2+c.2+d.2+q.2,N.2))

/-- Actual slack and grid values are shared; all four earlier cost fields remain separate. -/
def binomialTargetPacketSourcePreprocessed (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) :=
  let C := binomialSourcePreprocessed τ
  let ε := C.1.1
  let N := C.1.2
  let M := binomialPrecisionPreprocessed η
  let D := binomialComplexUpperAtGrid d N
  let Z := binomialComplexUpperAtGrid z N
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownDivided (1-|D.1.1|/β) N
  let a := 2*β*T.1.1^2
  let P := binomialProgramAtGrid T.1.1 (d.1/β,d.2/β) (z.1/a,z.2/a) M.1
  ((⟨β,P.1.1⟩,[D.1.2,Z.1.2,T.1.2]++P.1.2),
    (C.2.1,(M.2.1,(C.2.2+M.2.2,(D.2.1+Z.2.1+T.2.1+P.2.1,D.2.2+Z.2.2+T.2.2+P.2.2)))))

end QuantumAlgorithmResearch.MultivarNorm
