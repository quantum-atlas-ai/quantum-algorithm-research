module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Explicit finite-array input and materialized output for the optimized
producer. The returned object contains no coefficient function capturing a
whole FFT vector. This is a representation bridge, not a host heap/GC model. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianDyadicArray (d : ℕ) where
  precision : ℕ
  coefficients : Vector GaussianDyadicScalar (d + 1)
  deriving Repr, DecidableEq

/-- Each coefficient field is now literally an access to the supplied array. -/
def gaussianArrayInput {d : ℕ} (a : GaussianDyadicArray d) : GaussianDyadicInput d :=
  ⟨a.precision, fun i => a.coefficients[i.val].1, fun i => a.coefficients[i.val].2⟩

/-- Materialize only the d+1 scalar pairs, not the functions that capture
an entire transform. The temporary producer and peak allocation are separate. -/
def gaussianArrayMaterialize {d : ℕ} (a : GaussianDyadicInput d) : GaussianDyadicArray d :=
  ⟨a.precision, Vector.ofFn (fun i => (a.realNumerator i, a.imagNumerator i))⟩

/-- The same optimized producer is run once and its returned scalar pairs
are copied into one finite array of length d+1. -/
def gaussianArrayFiniteOutput (d t : ℕ) (input : GaussianDyadicArray d) : GaussianDyadicArray d :=
  gaussianArrayMaterialize (generalFloorOptimizedFiniteOutput d t (gaussianArrayInput input))

/-- Signed integer payload only: one sign bit per component plus binary
magnitudes and the exponent's binary encoding. Array headers are not counted. -/
def gaussianArrayPayload {d : ℕ} (a : GaussianDyadicArray d) : ℕ :=
  a.precision.size + ∑ i : Fin (d + 1),
    (a.coefficients[i.val].1.natAbs.size + a.coefficients[i.val].2.natAbs.size + 2)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
