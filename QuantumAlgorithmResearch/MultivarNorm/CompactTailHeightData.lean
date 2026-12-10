module

public import QuantumAlgorithmResearch.MultivarNorm.CompactCoordinateHeightData
/-! # Original-input polynomial height caps for actual saved tail tables -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

def compactTailHeightExponent (k r D : ℕ) : ℕ := 3*D*(4*(r+k*r^2)+k+2*r+6)
def compactTailHeightCap (k r D B : ℕ) : ℕ := B^(compactTailHeightExponent k r D)
def compactTailBitCap (k r D B : ℕ) : ℕ := compactTailHeightExponent k r D*B.size+1

end QuantumAlgorithmResearch.MultivarNorm
