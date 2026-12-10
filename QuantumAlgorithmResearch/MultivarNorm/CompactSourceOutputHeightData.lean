module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourcePlanHeightData

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Binary exponent for the actual factor, from original metric width and request width. -/
def compactSourceFactorBinaryExponent (m B E : ℕ) : ℕ :=
  let w := B.size
  let GS := 40*(m+m+2)^3
  let U := GS*w
  let V := GS*compactMetricPairHeightExponent m*w
  let J := 108*(m^2+1)*w
  let Y := 216*(E+J+2)
  let W := Y+1+V
  let R := 12*(U+V+3*W+2)
  120*(m+1)*(R+w+1)

/-- Width of the actual source-factor accuracy request, without supplied output data. -/
def compactSourceOutputRequestExponent (b k r D B : ℕ) (ε : ℚ) :=
  12*(compactSourcePlanToleranceExponent b k r D B ε+b*(b*r)*r+2)

/-- Original-input binary exponent for every actual Khat and stacked Qhat entry. -/
def compactSourceOutputFactorExponent (b k r D B : ℕ) (ε : ℚ) :=
  compactSourceFactorBinaryExponent (b*r) B
    (compactSourceOutputRequestExponent b k r D B ε)

/-- Original-input binary exponent for every entry of the actual numeric grade packet. -/
def compactSourceOutputPacketExponent (b k r D B : ℕ) (ε : ℚ) :=
  120*(r+1)*(compactSourceOutputFactorExponent b k r D B ε+
    compactSourcePlanCoefficientExponent b k r D B ε+1)

end QuantumAlgorithmResearch.MultivarNorm
