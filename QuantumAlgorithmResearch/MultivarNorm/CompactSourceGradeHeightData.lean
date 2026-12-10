module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailHeightData
public import QuantumAlgorithmResearch.MultivarNorm.CompactScalarHeightData
public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceGradesData
/-! # Ordinary-input widths and positive-root precision caps for actual source grades -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

def compactGradeHeightGSExponent (r : ℕ) := 40*(r+r+2)^3

def compactGradeHeightInputExponent (k r D : ℕ) := 1+compactTailHeightExponent k r D

def compactGradeHeightCoordExponent (k r D : ℕ) :=
  compactGradeHeightInputExponent k r D*(compactGradeHeightGSExponent r*compactGradeHeightGSExponent r)

def compactSourceGradeCoordHeightExponent (b k r D : ℕ) := 6*(b+1)*compactGradeHeightCoordExponent k r D

def compactSourceGradeNormHeightExponent (b k r D : ℕ) :=
  compactSourceGradeCoordHeightExponent b k r D*compactMetricPairHeightExponent r

end QuantumAlgorithmResearch.MultivarNorm
