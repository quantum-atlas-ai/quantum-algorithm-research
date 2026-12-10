module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedGraphEnergy
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!

# Energy of an executed rounded cycle correction
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {E V : Type} [Fintype E]

/-- Edge-space energy on flows, weighted by the resistances. -/
def flowEnergy (r f : E → ℝ) : ℝ := ∑ e, r e * f e ^ 2

/-- The directional derivative divided by two along an oriented cycle. -/
def cycleResidual (r f c : E → ℝ) : ℝ := ∑ e, r e * f e * c e

/-- The update changes only coordinates appearing on the given cycle. -/
def correctFlow (f c : E → ℝ) (step : ℝ) : E → ℝ := fun e => f e + step * c e

omit [Fintype E] in
/-- Updating on a circulation preserves the actual node demands. -/
theorem correctFlow_conserves (divergence : (E → ℝ) →ₗ[ℝ] (V → ℝ))
    (f c : E → ℝ) (step : ℝ) (hc : divergence c = 0) :
    divergence (correctFlow f c step) = divergence f := by
  change divergence (f + step • c) = _
  rw [map_add, map_smul, hc, smul_zero, add_zero]

/-- Completing the square determines both the ideal change and the rounding loss. -/
theorem correctFlow_energy (r f c : E → ℝ) (step : ℝ) (hCycle : 0 < flowEnergy r c) :
    flowEnergy r (correctFlow f c step) =
      flowEnergy r f - cycleResidual r f c ^ 2 / flowEnergy r c +
      flowEnergy r c * (step + cycleResidual r f c / flowEnergy r c) ^ 2 := by
  have h (e : E) : r e * (correctFlow f c step e) ^ 2 =
      r e * f e ^ 2 + (2 * step) * (r e * f e * c e) +
        step ^ 2 * (r e * c e ^ 2) := by unfold correctFlow; ring
  have he : flowEnergy r (correctFlow f c step) =
      flowEnergy r f + (2 * step) * cycleResidual r f c + step ^ 2 * flowEnergy r c := by
    simp only [flowEnergy, cycleResidual, h, sum_add_distrib, ← mul_sum]
  rw [he]
  field_simp
  ring

/-- The quantized update is the signed fixed-point numerator on a common scale. -/
noncomputable def cycleNumerator (r f c : E → ℝ) (scale : ℕ) : ℤ :=
  ⌊(-(cycleResidual r f c) / flowEnergy r c) * (scale : ℝ)⌋

/-- A fixed-point update reconstructed from the emitted numerator loses at most
one grid cell of step length in the negative direction. -/
theorem cycleNumerator_error (r f c : E → ℝ) (scale : ℕ) (hScale : 0 < scale) :
    |(cycleNumerator r f c scale : ℝ) / scale + cycleResidual r f c / flowEnergy r c| ≤
      1 / (scale : ℝ) := by
  let ideal := -(cycleResidual r f c) / flowEnergy r c
  have hScaleR : 0 < (scale : ℝ) := by exact_mod_cast hScale
  have hFloor : (cycleNumerator r f c scale : ℝ) ≤ ideal * (scale : ℝ) :=
    Int.floor_le _
  have hNext : ideal * (scale : ℝ) < (cycleNumerator r f c scale : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hUpper := (div_le_iff₀ hScaleR).mpr hFloor
  have hLower : ideal - 1 / (scale : ℝ) ≤ (cycleNumerator r f c scale : ℝ) / scale := by
    apply (le_div_iff₀ hScaleR).mpr
    rw [sub_mul, div_mul_cancel₀ _ hScaleR.ne']
    linarith
  simp only [ideal, neg_div] at hUpper hLower
  apply abs_le.mpr
  have hNonneg : 0 ≤ 1 / (scale : ℝ) := div_nonneg zero_le_one hScaleR.le
  constructor <;> linarith

/-- The computed fixed-point coordinate step pays at most the stated quadratic
energy loss relative to exact coordinate minimization. -/
theorem cycleNumerator_energy (r f c : E → ℝ) (scale : ℕ) (hScale : 0 < scale)
    (hCycle : 0 < flowEnergy r c) :
    flowEnergy r (correctFlow f c ((cycleNumerator r f c scale : ℝ) / scale)) ≤
      flowEnergy r f - cycleResidual r f c ^ 2 / flowEnergy r c +
      flowEnergy r c * (1 / (scale : ℝ)) ^ 2 := by
  rw [correctFlow_energy r f c _ hCycle]
  have h := pow_le_pow_left₀ (abs_nonneg _) (cycleNumerator_error r f c scale hScale) 2
  rw [sq_abs] at h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hCycle.le)

/-- Integer implementation of the signed update numerator. The denominator is accumulated
from the literal resistances and cycle coordinates. -/
def integerCycleNumerator (r : E → ℕ) (f c : E → ℤ) (scale : ℕ) : ℤ :=
  (-(∑ e, (r e : ℤ) * f e * c e) * (scale : ℤ)) /
    (∑ e, (r e : ℤ) * c e ^ 2)

/-- Integer division is exactly the mathematical floor of the cycle correction.
Consequently the rounded energy theorem applies to the executed integer step. -/
theorem integerCycleNumerator_refines (r : E → ℕ) (f c : E → ℤ) (scale : ℕ) :
    integerCycleNumerator r f c scale =
      cycleNumerator (fun e => (r e : ℝ)) (fun e => (f e : ℝ)) (fun e => (c e : ℝ)) scale := by
  let dot : ℤ := ∑ e, (r e : ℤ) * f e * c e
  let energy : ℤ := ∑ e, (r e : ℤ) * c e ^ 2
  have hDot : (dot : ℝ) = cycleResidual (fun e => (r e : ℝ)) (fun e => (f e : ℝ)) (fun e => (c e : ℝ)) := by
    simp only [dot, cycleResidual, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have hEnergy : (energy : ℝ) = flowEnergy (fun e => (r e : ℝ)) (fun e => (c e : ℝ)) := by
    simp only [energy, flowEnergy, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hNonneg : 0 ≤ energy := sum_nonneg fun e _ => mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)
  unfold cycleNumerator
  rw [← hDot, ← hEnergy, div_mul_eq_mul_div, Int.floor_div_cast_of_nonneg hNonneg]
  rw [← Int.cast_neg, ← Int.cast_natCast, ← Int.cast_mul, Int.floor_intCast]
  rfl

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
