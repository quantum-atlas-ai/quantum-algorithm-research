module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FlowCorrection
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteSeedProbability
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!

# Progress of rounded fundamental-cycle updates
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {E V J : Type} [Fintype E] [Fintype J]

theorem flowEnergy_nonneg (r z : E → ℝ) (hr : ∀ e, 0 ≤ r e) :
    0 ≤ flowEnergy r z := sum_nonneg fun e _ => mul_nonneg (hr e) (sq_nonneg _)

theorem flowEnergy_add (r u v : E → ℝ) :
    flowEnergy r (u + v) = flowEnergy r u + flowEnergy r v + 2 * cycleResidual r u v := by
  have h (i : E) : r i * (u i + v i) ^ 2 =
      r i * u i ^ 2 + r i * v i ^ 2 + 2 * (r i * u i * v i) := by ring
  simp only [flowEnergy, cycleResidual, Pi.add_apply, h, sum_add_distrib, ← mul_sum]

theorem cycleResidual_sub_left (r u v c : E → ℝ) :
    cycleResidual r (u - v) c = cycleResidual r u c - cycleResidual r v c := by
  simp only [cycleResidual, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

/-- For an orthogonal feasible optimum, actual excess flow energy equals
the energy of its difference from the optimum. -/
theorem flow_gap_eq (r f opt : E → ℝ) (hOrth : cycleResidual r opt (f - opt) = 0) :
    flowEnergy r f - flowEnergy r opt = flowEnergy r (f - opt) := by
  have he := flowEnergy_add r opt (f - opt)
  rw [add_sub_cancel, hOrth, mul_zero, add_zero] at he
  linarith only [he]

/-- Fundamental-cycle coordinates control the full energy of a circulation. The
coordinates are the actual flows on the distinct off-tree edges. -/
theorem fundamentalCycle_progress (r z : E → ℝ) (hr : ∀ e, 0 < r e)
    (chord : J ↪ E) (cycle : J → E → ℝ)
    (hDecomp : ∀ e, z e = ∑ j, z (chord j) * cycle j e) :
    flowEnergy r z ≤ ∑ j, cycleResidual r z (cycle j) ^ 2 / r (chord j) := by
  classical
  let a (j : J) := z (chord j)
  let g (j : J) := cycleResidual r z (cycle j)
  have hPair : flowEnergy r z = ∑ j, a j * g j := by
    calc
      _ = ∑ e, (r e * z e) * (∑ j, a j * cycle j e) := by
        unfold flowEnergy
        refine sum_congr rfl fun e _ => ?_
        rw [← hDecomp e, pow_two]
        ring
      _ = _ := by
        simp only [g, cycleResidual, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
        ring
  have hChord : (∑ j, r (chord j) * (a j) ^ 2) ≤ flowEnergy r z := by
    have hImage :
        (∑ e ∈ (univ : Finset J).map chord, r e * z e ^ 2) = ∑ j, r (chord j) * (a j) ^ 2 := by
      rw [sum_map]
    rw [← hImage]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
      mul_nonneg (hr e).le (sq_nonneg _)
  have hg : 0 ≤ ∑ j, (g j) ^ 2 / r (chord j) :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (hr _).le
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset J)
    (r := fun j => a j * g j) (f := fun j => r (chord j) * (a j) ^ 2)
    (g := fun j => (g j) ^ 2 / r (chord j))
    (fun _ _ => mul_nonneg (hr _).le (sq_nonneg _))
    (fun _ _ => div_nonneg (sq_nonneg _) (hr _).le) (fun j _ => by
      have hn := (hr (chord j)).ne'
      field_simp
      ring_nf
      exact le_rfl)
  rw [← hPair] at hCS
  have h := hCS.trans (mul_le_mul_of_nonneg_right hChord hg)
  by_cases hz : 0 < flowEnergy r z
  · exact le_of_mul_le_mul_left (by simpa only [pow_two, mul_comm] using h) hz
  · exact (le_of_not_gt hz).trans hg

/-- A finite solver step computed by integer division and applied to the integer
flow at the common fixed-point scale. -/
def stepIntegerCycle (r : E → ℕ) (f c : E → ℤ) : E → ℤ :=
  fun e => f e + integerCycleNumerator r f c 1 * c e

/-- A fixed-point flow is interpreted as a real feasible flow by a common scale. -/
noncomputable def decodeFlow (scale : ℕ) (f : E → ℤ) : E → ℝ :=
  fun e => (f e : ℝ) / (scale : ℝ)

/-- The integer update protects the actual energy of the scaled difference from
the optimum, with the quadratic error of one lattice step. -/
theorem stepIntegerCycle_progress (r : E → ℕ) (f c : E → ℤ) (scale : ℕ) (hs : 0 < scale)
    (opt : E → ℝ)
    (hc : 0 < flowEnergy (fun e => (r e : ℝ)) (fun e => (c e : ℝ)))
    (hOpt : cycleResidual (fun e => (r e : ℝ)) opt (fun e => (c e : ℝ)) = 0) :
    let rwgt (e : E) := (r e : ℝ)
    let cf (e : E) := (c e : ℝ)
    let err := decodeFlow scale f - opt
    flowEnergy rwgt (decodeFlow scale (stepIntegerCycle r f c) - opt) ≤
      flowEnergy rwgt err - cycleResidual rwgt err cf ^ 2 / flowEnergy rwgt cf +
        flowEnergy rwgt cf * (1 / (scale : ℝ)) ^ 2 := by
  dsimp only
  let rwgt (e : E) := (r e : ℝ)
  let cf (e : E) := (c e : ℝ)
  let ff (e : E) := (f e : ℝ)
  let err := decodeFlow scale f - opt
  let q := integerCycleNumerator r f c 1
  have hScale : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hDecode :
      decodeFlow scale (stepIntegerCycle r f c) - opt =
        correctFlow err cf ((q : ℝ) / (scale : ℝ)) := by
    funext e
    simp only [decodeFlow, stepIntegerCycle, Pi.sub_apply, correctFlow, q, cf, err,
      Int.cast_add, Int.cast_mul]
    ring
  have hResidual : cycleResidual rwgt err cf = cycleResidual rwgt ff cf / (scale : ℝ) := by
    dsimp only [err]
    rw [cycleResidual_sub_left, hOpt, sub_zero]
    simp only [cycleResidual, decodeFlow, div_eq_mul_inv]
    rw [sum_mul]
    refine sum_congr rfl fun e _ => ?_
    ring
  have hStep := cycleNumerator_error rwgt ff cf 1 (by decide)
  rw [← integerCycleNumerator_refines] at hStep
  simp only [Nat.cast_one, div_one] at hStep
  have hAbs : |(q : ℝ) / (scale : ℝ) + cycleResidual rwgt err cf / flowEnergy rwgt cf| ≤
      1 / (scale : ℝ) := by
    rw [hResidual, div_right_comm (cycleResidual rwgt ff cf), ← add_div, abs_div,
      abs_of_pos hScale]
    exact div_le_div_of_nonneg_right hStep hScale.le
  rw [hDecode, correctFlow_energy rwgt err cf _ hc]
  have hSquare := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs] at hSquare
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hSquare hc.le)

/-- Expected energy progress from the exact unnormalized cycle sampling weights.
The weight domination and the labelled cycle-energy terms are verified by the
integer sampling table in the executed solver. -/
theorem weightedCycle_progress (r z : E → ℝ) (hr : ∀ e, 0 < r e)
    (chord : J ↪ E) (cycles : J → E → ℝ)
    (hDecomp : ∀ e, z e = ∑ j, z (chord j) * cycles j e)
    (weights nextGap : J → ℝ) (hWeights : ∀ i, 0 ≤ weights i)
    (hTotal : 0 < ∑ i, weights i) (hCycle : ∀ i, 0 < flowEnergy r (cycles i))
    (hSampling : ∀ i, flowEnergy r (cycles i) ≤ weights i * r (chord i))
    (rounding : ℝ)
    (hUpdate : ∀ i, nextGap i ≤ flowEnergy r z -
      cycleResidual r z (cycles i) ^ 2 / flowEnergy r (cycles i) + rounding) :
    (∑ i, weights i * nextGap i) / (∑ i, weights i) ≤
      (1 - 1 / (∑ i, weights i)) * flowEnergy r z + rounding := by
  let drop (i : J) := cycleResidual r z (cycles i) ^ 2 / flowEnergy r (cycles i)
  have hDrop (i : J) :
      cycleResidual r z (cycles i) ^ 2 / r (chord i) ≤ weights i * drop i := by
    dsimp [drop]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (hr (chord i)) (hCycle i)).mpr
    have h := mul_le_mul_of_nonneg_right (hSampling i) (sq_nonneg (cycleResidual r z (cycles i)))
    linarith only [h, show weights i * r (chord i) * cycleResidual r z (cycles i) ^ 2 =
      weights i * cycleResidual r z (cycles i) ^ 2 * r (chord i) by ring,
      show flowEnergy r (cycles i) * cycleResidual r z (cycles i) ^ 2 =
        cycleResidual r z (cycles i) ^ 2 * flowEnergy r (cycles i) by ring]
  have hTotalDrop := (fundamentalCycle_progress r z hr chord cycles hDecomp).trans
    (sum_le_sum fun i _ => hDrop i)
  apply (div_le_iff₀ hTotal).mpr
  calc
    _ ≤ ∑ i, weights i * (flowEnergy r z - drop i + rounding) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hUpdate i) (hWeights i)
    _ = (∑ i, weights i) * flowEnergy r z - (∑ i, weights i * drop i) +
        (∑ i, weights i) * rounding := by
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, sum_mul]
    _ ≤ (∑ i, weights i) * flowEnergy r z - flowEnergy r z +
        (∑ i, weights i) * rounding := by linarith only [hTotalDrop]
    _ = _ := by field_simp

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
