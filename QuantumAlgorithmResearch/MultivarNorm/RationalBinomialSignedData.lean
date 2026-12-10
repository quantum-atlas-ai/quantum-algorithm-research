module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialReduction
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # Signed normalization and costed rational products

Magnitudes are computed by Boolean multiplication and the existing Boolean gcd.
Sign-tag reads, conversion, record assembly and machine control remain separate.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm





end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The precision ratio is formed by the charged signed arithmetic, not native Rat products. -/
def binomialPrecisionPreprocessed (η : ℚ) : ℕ × (ℕ × ℕ) :=
  let sq := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits η η
  let ratio := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits 12 sq.1
  let grid := binomialRatGridCeil ratio.1
  (grid.1,(sq.2+ratio.2,grid.2))

/-- New preprocessing is separate from the unchanged grid, floor and root bills. -/
def binomialTargetPacketPreprocessed (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) × (ℕ × (ℕ × (ℕ × ℕ))) :=
  let ε := rationalBinomialComplexSlack τ
  let N := binomialRatGridCeil (4*(1+ε)/ε)
  let M := binomialPrecisionPreprocessed η
  let D := binomialComplexUpperAtGrid d N.1
  let Z := binomialComplexUpperAtGrid z N.1
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownDivided (1-|D.1.1|/β) N.1
  let a := 2*β*T.1.1^2
  let P := binomialProgramAtGrid T.1.1 (d.1/β,d.2/β) (z.1/a,z.2/a) M.1
  ((⟨β,P.1.1⟩,[D.1.2,Z.1.2,T.1.2]++P.1.2),
    (M.2.1,(N.2+M.2.2,(D.2.1+Z.2.1+T.2.1+P.2.1,D.2.2+Z.2.2+T.2.2+P.2.2))))

end QuantumAlgorithmResearch.MultivarNorm
