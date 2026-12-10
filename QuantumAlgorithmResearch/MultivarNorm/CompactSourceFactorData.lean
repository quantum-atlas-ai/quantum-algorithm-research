module

public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeEvaluationData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Rational tables approximating a factor of an original PSD certificate

Orthogonalize the standard coordinates in the original rational metric. Scale
active columns by certified rational root upper approximations, multiply their
adjoints by the original metric, and retain zero rows for inactive pivots. The
program takes only the metric and a requested error; no complex Gram factor
or supplied approximation is an input.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def compactSourceFactorBasis {r : ℕ} (G : GaussianRationalTable r) : Vector (CompactMetricVector r) r :=
  compactMetricOrthogonalRun G (compactMetricColumns (gaussianRationalTable 1)) r

def compactSourceFactorTable {r : ℕ} (G : GaussianRationalTable r) (ε : ℚ) : GaussianRationalTable r :=
  let us := compactSourceFactorBasis G
  let η := ε/(compactMetricCoordinateGuard G+1)
  let vs := compactMetricApproxColumns G η us
  Vector.ofFn (fun i : Fin r => Vector.ofFn (fun j : Fin r =>
    ∑ t : Fin r, star vs[i][t]*G[t][j]))

end QuantumAlgorithmResearch.MultivarNorm
