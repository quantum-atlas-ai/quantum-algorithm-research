module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityBlockModel
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.Block

@[expose] public section

/-! Actual complex block trace norms for the finite-multiplicity scalar model.
No channel normal-form or twirling assertion is made here. -/
set_option autoImplicit false
noncomputable section
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

theorem scalarErrorMatrix_half_traceNorm (m : ℕ) (hm : 1 ≤ m)
    (C e b nParam c w : ℝ) (hQ : 0 < Q C w) (hR : 0 ≤ R m e nParam w)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Matrix.traceNorm (scalarErrorMatrix m C e b nParam c w) / 2 =
      err m C e b nParam c w := by
  have hbalance : ((m - 1 : ℕ) : ℝ) * (e * w + nParam * (1 - w)) =
      R m e nParam w := by
    simp [R, Nat.cast_sub hm]
  have hz : ‖(((c - Q C w) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ)‖ ^ 2 =
      (c - Q C w) ^ 2 * w * (1 - w) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (mul_nonneg hw (sub_nonneg.mpr hw1))]
    ring
  unfold scalarErrorMatrix
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.balanced_fullBlock_half_traceNorm (m - 1) (L m C e b w)
    (R m e nParam w) (e * w + nParam * (1 - w)) (Q C w)
    (((c - Q C w) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ) hQ hR hbalance, hz]
  rfl

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
