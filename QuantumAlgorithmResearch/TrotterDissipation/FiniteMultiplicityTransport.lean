module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityTransportModel
public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityBlock
public import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.BlockDefs
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.Transport
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.TransportDefs

@[expose] public section

open Qatlib.Foundations.PureStateMath

/-! Coordinate transport for the specified complex directional error family.
The isometry is constructed from the two normalized directions, independently
of all scalar error parameters. No arbitrary-channel normal form or gate-cost
assertion is made. -/
set_option autoImplicit false
noncomputable section
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

private def directionalFrame (l n : ℕ) (u : Fin l → ℂ) (v : Fin (n + 1) → ℂ) :
    Matrix (Fin l ⊕ Fin (n + 1)) (Fin 2 ⊕ Fin n) ℂ :=
  fun a b => match a, b with
  | .inl i, .inl k => if k = 0 then u i else 0
  | .inl _, .inr _ => 0
  | .inr j, .inl k => if k = 1 then v j else 0
  | .inr j, .inr k => Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0 j k.succ

theorem directionalErrorMatrix_half_traceNorm (l m : ℕ) (hm : 1 ≤ m)
    (u : Fin l → ℂ) (v : Fin m → ℂ)
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ j, ‖v j‖ ^ 2 = 1)
    (C e b nParam c w : ℝ) (hQ : 0 < Q C w) (hR : 0 ≤ R m e nParam w)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Matrix.traceNorm (directionalErrorMatrix l m u v C e b nParam c w) / 2 =
      err m C e b nParam c w := by
  have hbalance : ((m - 1 : ℕ) : ℝ) * (e * w + nParam * (1 - w)) =
      R m e nParam w := by
    simp [R, Nat.cast_sub hm]
  have hz : ‖(((c - Q C w) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ)‖ ^ 2 =
      (c - Q C w) ^ 2 * w * (1 - w) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (mul_nonneg hw (sub_nonneg.mpr hw1))]
    ring
  unfold directionalErrorMatrix
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.balanced_directionalBlock_half_traceNorm l m hm u v hu hv
    (L m C e b w) (R m e nParam w) (e * w + nParam * (1 - w)) (Q C w)
    (((c - Q C w) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ) hQ hR hbalance, hz]
  rfl

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
