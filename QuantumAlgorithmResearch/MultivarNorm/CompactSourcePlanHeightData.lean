module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceGradeHeightData
/-! # Polynomial field-width caps for the actual complete grade evaluation plan

The original certificate/residual height cap and the requested tolerance's
canonical rational width determine every cap. No output width is supplied.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

def compactSourcePlanHalfDenBitCap (ε : ℚ) := 12*((compactRationalHeight ε).size+1)+1

def compactSourcePlanRootPrecisionCap (b k r D B : ℕ) (ε : ℚ) :=
  compactSourcePlanHalfDenBitCap ε+compactSourceGradeNormHeightExponent b k r D*B.size

def compactSourcePlanCoefficientExponent (b k r D B : ℕ) (ε : ℚ) :=
  12*(compactSourceGradeCoordHeightExponent b k r D*B.size+
    compactSourceGradeNormHeightExponent b k r D*B.size+3*compactSourcePlanRootPrecisionCap b k r D B ε+2)

def compactSourcePlanGuardExponent (b k r D B : ℕ) (ε : ℚ) :=
  compactSourcePlanCoefficientExponent b k r D B ε*108*(D*r^2+1)

def compactSourcePlanToleranceExponent (b k r D B : ℕ) (ε : ℚ) :=
  4320*((compactRationalHeight ε).size+compactSourcePlanGuardExponent b k r D B ε+2)


end QuantumAlgorithmResearch.MultivarNorm
