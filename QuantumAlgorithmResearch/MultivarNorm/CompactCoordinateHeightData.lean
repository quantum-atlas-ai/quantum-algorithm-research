module

public import QuantumAlgorithmResearch.MultivarNorm.CompactOriginalMetricData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Heights and polynomial width caps for actual rational coordinate tables

Height is the maximum canonical numerator magnitude and positive denominator of
the real and imaginary parts. The caps depend only on the original input height
and dimensions, not on selected pivots, eigenvalue gaps or previous output widths.
-/
namespace QuantumAlgorithmResearch.MultivarNorm


def compactRationalHeight (q : ℚ) : ℕ := max q.num.natAbs q.den

def compactGaussianHeight (z : GaussianRational) : ℕ := max (compactRationalHeight z.re) (compactRationalHeight z.im)

def compactMetricCoordinateHeightCap (r c B : ℕ) : ℕ := B^(40*(r+c+2)^3)
def compactMetricCoordinateBitCap (r c B : ℕ) : ℕ := 40*(r+c+2)^3*B.size+1

end QuantumAlgorithmResearch.MultivarNorm
