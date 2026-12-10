module

public import QuantumAlgorithmResearch.MultivarNorm.CompactCoordinateHeightData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Bounds for actual scalar subexpressions in original-metric removal

All finite summation subsets are covered, independently of summation order.
These bounds concern Gaussian-rational values, not charged integer operations.
-/
namespace QuantumAlgorithmResearch.MultivarNorm


def compactMetricPairHeightExponent (r : ℕ) : ℕ := 14400*(r+1)^2

def compactMetricScalarHeightExponent (r c : ℕ) : ℕ :=
  (40*(r+c+2)^3)*compactMetricPairHeightExponent r*(25920*(c+1))

def compactMetricScalarHeightCap (r c B : ℕ) : ℕ := B^(compactMetricScalarHeightExponent r c)
def compactMetricScalarBitCap (r c B : ℕ) : ℕ := compactMetricScalarHeightExponent r c*B.size+1

def CompactMetricScalarBound (r c B : ℕ) (z : GaussianRational) : Prop :=
  compactGaussianHeight z ≤ compactMetricScalarHeightCap r c B ∧
  (compactGaussianHeight z).size ≤ compactMetricScalarBitCap r c B

/-- Actual matrix-vector and dot-product subexpressions, including arbitrary partial sums. -/
def CompactMetricPairScalarProperty {r : ℕ} (G : GaussianRationalTable r)
    (u v : CompactMetricVector r) (P : GaussianRational → Prop) : Prop :=
  (∀ i : Fin r, P (star u[i])) ∧
  (∀ i j : Fin r, P (G[i][j]*v[j])) ∧
  (∀ i : Fin r, ∀ S : Finset (Fin r), P (∑ j ∈ S, G[i][j]*v[j])) ∧
  (∀ i : Fin r, P (star u[i]*(∑ j : Fin r, G[i][j]*v[j]))) ∧
  (∀ S : Finset (Fin r), P (∑ i ∈ S, star u[i]*(∑ j : Fin r, G[i][j]*v[j])))

end QuantumAlgorithmResearch.MultivarNorm
