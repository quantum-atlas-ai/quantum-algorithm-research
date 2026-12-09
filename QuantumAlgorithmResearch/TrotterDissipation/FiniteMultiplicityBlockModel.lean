module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityModel
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.BlockDefs

@[expose] public section

/-!
# Actual complex error blocks for finite multiplicity

The low/high two-dimensional block and all perpendicular high coordinates
are retained as actual matrices. `fullBlock` does not silently identify its
free mass parameter with the tail sum. The balanced trace-norm theorem must
require that identity explicitly, including when the tail dimension is zero.

These definitions alone do not identify an arbitrary CP/TNI channel's error
matrix with this block form; superoperator twirling, the full Choi cone and
physical input-dependent unitary transport remain separate obligations.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity



/-- The normalized actual block matrix for the existing scalar error model.
Here `nParam` is depolarization, not the perpendicular dimension `m - 1`. -/
def scalarErrorMatrix (m : ℕ) (C e b nParam c w : ℝ) :
    Matrix (Fin 2 ⊕ Fin (m - 1)) (Fin 2 ⊕ Fin (m - 1)) ℂ :=
  (((Q C w)⁻¹ : ℝ) : ℂ) •
    Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock (m - 1) (L m C e b w) (R m e nParam w)
      (e * w + nParam * (1 - w))
      (((c - Q C w) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ)

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
