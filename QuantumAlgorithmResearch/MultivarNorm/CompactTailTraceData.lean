module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailProgramData
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailHeightData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Scalar values of the stored tail step

These definitions expose the exact adjoint, left-product and term tables in
`compactTailStepTable`. The property includes every partial summation subset.
It concerns canonical Gaussian-rational values, not integer-operation traces,
machine work, or live memory.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def compactTailStepAdjTables {k r : ℕ} (A : Vector (GaussianRationalTable r) k) :=
  Vector.ofFn (fun j : Fin k =>
    gaussianRationalTable ((gaussianRationalTableMatrix A[j])ᴴ))

def compactTailStepLeftTables {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :=
  Vector.ofFn (fun j : Fin k => gaussianRationalTable
    (gaussianRationalTableMatrix A[j]*gaussianRationalTableMatrix Y))

def compactTailStepTermTables {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :=
  Vector.ofFn (fun j : Fin k => gaussianRationalTable
    (gaussianRationalTableMatrix (compactTailStepLeftTables A Y)[j]*
      gaussianRationalTableMatrix (compactTailStepAdjTables A)[j]))

/-- Every multiplication result, stored entry and summation subset of the two
matrix products and final letter sum used by the existing tail-step program. -/
def CompactTailStepScalarProperty {k r : ℕ}
    (A : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (P : GaussianRational → Prop) : Prop :=
  (∀ j : Fin k, ∀ i l : Fin r, P (compactTailStepAdjTables A)[j][i][l]) ∧
  (∀ j : Fin k, ∀ i l h : Fin r, P (A[j][i][h]*Y[h][l])) ∧
  (∀ j : Fin k, ∀ i l : Fin r, ∀ S : Finset (Fin r),
    P (∑ h ∈ S, A[j][i][h]*Y[h][l])) ∧
  (∀ j : Fin k, ∀ i l h : Fin r,
    P ((compactTailStepLeftTables A Y)[j][i][h]*
      (compactTailStepAdjTables A)[j][h][l])) ∧
  (∀ j : Fin k, ∀ i l : Fin r, ∀ S : Finset (Fin r),
    P (∑ h ∈ S, (compactTailStepLeftTables A Y)[j][i][h]*
      (compactTailStepAdjTables A)[j][h][l])) ∧
  (∀ i l : Fin r, ∀ S : Finset (Fin k),
    P (∑ j ∈ S, (compactTailStepTermTables A Y)[j][i][l])) ∧
  (∀ i l : Fin r, P (compactTailStepTable A Y)[i][l])

def compactTailStepTraceExponent (k r : ℕ) : ℕ :=
  86400*(k+1)*(r+1)^2

def CompactTailStepScalarBound (k r B : ℕ) (z : GaussianRational) : Prop :=
  compactGaussianHeight z ≤ B^(compactTailStepTraceExponent k r) ∧
  (compactGaussianHeight z).size ≤ compactTailStepTraceExponent k r*B.size+1

end QuantumAlgorithmResearch.MultivarNorm
