module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceFactorData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Source-certificate grade tables without supplied numerical factors

The original T is laid out by finProdFinEquiv. Compute its block trace,
prepare all grade coefficients and their common tolerance, produce a rational
factor at a stricter computed precision, stack its entries, then evaluate the
actual packet. Every input to this program is rational or finite combinatorial
data. The exact stacked factor defines only the mathematical target.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def compactCertificateFactorStackTable (b r : ℕ) (K : GaussianRationalTable (b*r)) : Vector (CompactMetricVector r) (b*(b*r)) :=
  Vector.ofFn (fun i : Fin (b*(b*r)) =>
    let am := (finProdFinEquiv : Fin b × Fin (b*r) ≃ Fin (b*(b*r))).symm i
    Vector.ofFn (fun t : Fin r => K[am.2][finProdFinEquiv (am.1,t)]))

noncomputable def compactCertificateFactorStack (b r : ℕ) (K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ) :
    Matrix (Fin (b*(b*r))) (Fin r) ℂ :=
  fun i t => let am := (finProdFinEquiv : Fin b × Fin (b*r) ≃ Fin (b*(b*r))).symm i
    K am.2 (finProdFinEquiv (am.1,t))

def compactCertificateTraceMetric (b r : ℕ) (T : GaussianRationalTable (b*r)) : GaussianRationalTable r :=
  Vector.ofFn (fun s : Fin r => Vector.ofFn (fun t : Fin r =>
    ∑ a : Fin b, T[finProdFinEquiv (a,s)][finProdFinEquiv (a,t)]))

def compactSourceGradeQhat {k r : ℕ} (b : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)) (D : ℕ) (ε : ℚ) :
    Vector (CompactMetricVector r) (b*(b*r)) :=
  let P := compactGradeEvalPlan v A (compactCertificateTraceMetric b r T) D ε
  compactCertificateFactorStackTable b r (compactSourceFactorTable T (P.tolerance/((b*(b*r)*r : ℕ)+1)))

def compactSourceGradeTables {k r : ℕ} (b : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)) (D : ℕ) (ε : ℚ) :=
  compactGradeEvaluate (compactGradeEvalPlan v A (compactCertificateTraceMetric b r T) D ε)
    (compactSourceGradeQhat b v A T D ε)

end QuantumAlgorithmResearch.MultivarNorm
