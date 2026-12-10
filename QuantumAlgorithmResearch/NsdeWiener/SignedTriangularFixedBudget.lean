module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import QuantumAlgorithmResearch.NsdeWiener.PathwiseDensityRecovery

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Critical shell lower bounds for a pathwise terminal density

A proxy can select the shell before the unseen ordinate is available.
The shell loss from the proxy and the clipped density reconstruction are
both measured at that shell's radius. The resulting risk adds over
disjoint shells with a contribution independent of the radius.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- A shell selected by a recorded proxy retains half its density lower
bound after applying a uniform conditional error probability and paying
the two proxy failures at that radius. -/
public theorem critical_shell_effective_mass_ge
    (radius density conditionalProbability proxyMse proxyMass effectiveMass : ℝ)
    (hRadius : 0 < radius) (hProbability : 0 ≤ conditionalProbability)
    (hProxy : density * radius ^ 2 - 4 * proxyMse / radius ^ 2 ≤ proxyMass)
    (hEffective :
      conditionalProbability * proxyMass - proxyMse / radius ^ 2 ≤ effectiveMass)
    (hScale : 2 * (4 * conditionalProbability + 1) * proxyMse ≤
      conditionalProbability * density * radius ^ 4) :
    (conditionalProbability * density / 2) * radius ^ 2 ≤ effectiveMass := by
  have hLoss : (4 * conditionalProbability + 1) * proxyMse / radius ^ 2 ≤
      conditionalProbability * density * radius ^ 2 / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hRadius)).2
    calc
      _ ≤ (conditionalProbability * density * radius ^ 4) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        calc
          _ = 2 * (4 * conditionalProbability + 1) * proxyMse := by ring
          _ ≤ _ := hScale
      _ = _ := by ring
  calc
    _ ≤ conditionalProbability * density * radius ^ 2 -
        (4 * conditionalProbability + 1) * proxyMse / radius ^ 2 := by
      linarith only [hLoss]
    _ = conditionalProbability * (density * radius ^ 2 - 4 * proxyMse / radius ^ 2) -
        proxyMse / radius ^ 2 := by ring
    _ ≤ conditionalProbability * proxyMass - proxyMse / radius ^ 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hProxy hProbability) _
    _ ≤ _ := hEffective

/-- A global rejection budget removes at most half the shell's initial
mass certificate once the squared radius dominates the rejection mass.
The remaining half can be propagated through the same proxy argument. -/
public theorem critical_shell_effective_mass_with_rejection_ge
    (radius density conditionalProbability proxyMse rejected proxyMass effectiveMass : ℝ)
    (hRadius : 0 < radius) (hProbability : 0 ≤ conditionalProbability)
    (hProxy : density * radius ^ 2 - 4 * proxyMse / radius ^ 2 - rejected ≤ proxyMass)
    (hEffective :
      conditionalProbability * proxyMass - proxyMse / radius ^ 2 ≤ effectiveMass)
    (hScale : 4 * (4 * conditionalProbability + 1) * proxyMse ≤
      conditionalProbability * density * radius ^ 4)
    (hRejected : 2 * rejected ≤ density * radius ^ 2) :
    (conditionalProbability * density / 4) * radius ^ 2 ≤ effectiveMass := by
  have hProxyHalf : (density / 2) * radius ^ 2 - 4 * proxyMse / radius ^ 2 ≤ proxyMass := by
    linarith only [hProxy, hRejected]
  have hScaleHalf : 2 * (4 * conditionalProbability + 1) * proxyMse ≤
      conditionalProbability * (density / 2) * radius ^ 4 := by
    linarith only [hScale]
  calc
    _ = (conditionalProbability * (density / 2) / 2) * radius ^ 2 := by ring
    _ ≤ _ := critical_shell_effective_mass_ge radius (density / 2) conditionalProbability
      proxyMse proxyMass effectiveMass hRadius hProbability hProxyHalf hEffective hScaleHalf

/-- On a physical shell with positive abscissa, the actual density
entries recover the ordinate with a loss proportional to the shell
radius. The supplied distance controls each entry within twice its value. -/
public theorem planar_ordinate_shell_error_le
    (x y radius diagonal offDiagonal distance : ℝ)
    (hRadius : 0 < radius) (hx : radius ≤ x) (hxUpper : x ≤ 2 * radius)
    (hy : |y| ≤ 2 * radius) (hDistance : 0 ≤ distance)
    (hDiagonal : |diagonal - x ^ 2 / (x ^ 2 + y ^ 2)| ≤ 2 * distance)
    (hOffDiagonal : |offDiagonal - x * y / (x ^ 2 + y ^ 2)| ≤ 2 * distance) :
    |x * offDiagonal / max (1 / 10) diagonal - y| ≤ 120 * radius * distance := by
  let energy := x ^ 2 + y ^ 2
  have hxPos : 0 < x := hRadius.trans_le hx
  have hEnergy : 0 < energy := by
    dsimp only [energy]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hxPos) (sq_nonneg _)
  have hxSq : radius ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hRadius.le hx 2
  have hySq : y ^ 2 ≤ (2 * radius) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hFloor : (1 / 5 : ℝ) ≤ x ^ 2 / energy := by
    apply (le_div_iff₀ hEnergy).2
    dsimp only [energy]
    nlinarith only [hxSq, hySq]
  have hOff : |x * y / energy| ≤ 2 * (x ^ 2 / energy) := by
    have hyRel : |y| ≤ 2 * x :=
      hy.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
    rw [abs_div, abs_of_pos hEnergy, abs_mul, abs_of_pos hxPos, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hEnergy.le
    calc
      _ ≤ x * (2 * x) := mul_le_mul_of_nonneg_left hyRel hxPos.le
      _ = _ := by ring
  have hRelation : x * (x * y / energy) = y * (x ^ 2 / energy) := by ring
  have hResult := abs_clamped_density_recovery_error x x y (x ^ 2 / energy) (x * y / energy)
    diagonal offDiagonal (1 / 5) (2 * radius) 2 0 (2 * distance)
    (by norm_num) hFloor (by norm_num) (mul_nonneg (by norm_num) hDistance)
    hRelation hOff (by rwa [abs_of_pos hxPos]) (by simp) hDiagonal hOffDiagonal
  rw [show (1 / 5 : ℝ) / 2 = 1 / 10 by norm_num] at hResult
  nlinarith only [hResult]

/-- Disjoint qualified shells with quadratic mass and reciprocal-radius
pointwise error give a squared risk proportional to the number of
shells. The sum includes all labels, even the unqualified ones. -/
public theorem critical_shell_squared_risk_ge
    {I : Type*} [Fintype I]
    (weight distance : I → ℝ) (good : Finset I) (band : I → ℕ) (levels : ℕ)
    (radius : ℕ → ℝ) (massScale residual scale : ℝ)
    (hWeight : ∀ i, 0 ≤ weight i) (hScale : 0 < scale) (hResidual : 0 ≤ residual)
    (hCover : ∀ i ∈ good, band i < levels)
    (hRadius : ∀ j < levels, 0 < radius j)
    (hMass : ∀ j < levels,
      massScale * (radius j) ^ 2 ≤ ∑ i ∈ good.filter (fun i => band i = j), weight i)
    (hError : ∀ i ∈ good, residual ≤ scale * radius (band i) * distance i) :
    (levels : ℝ) * (massScale * (residual / scale) ^ 2) ≤
      ∑ i, weight i * (distance i) ^ 2 := by
  let risk (i : I) := weight i * (distance i) ^ 2
  have hMaps (i : I) (hi : i ∈ good) : band i ∈ Finset.range levels :=
    Finset.mem_range.mpr (hCover i hi)
  have hShell (j : ℕ) (hj : j ∈ Finset.range levels) :
      massScale * (residual / scale) ^ 2 ≤
        ∑ i ∈ good.filter (fun i => band i = j), risk i := by
    have hj' := Finset.mem_range.mp hj
    have hr := hRadius j hj'
    have hDenom := mul_pos hScale hr
    calc
      _ = (massScale * (radius j) ^ 2) * (residual / (scale * radius j)) ^ 2 := by
        field_simp [hScale.ne', hr.ne'] <;> ring
      _ ≤ (∑ i ∈ good.filter (fun i => band i = j), weight i) *
          (residual / (scale * radius j)) ^ 2 :=
        mul_le_mul_of_nonneg_right (hMass j hj') (sq_nonneg _)
      _ = ∑ i ∈ good.filter (fun i => band i = j),
          weight i * (residual / (scale * radius j)) ^ 2 := by
        rw [Finset.sum_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hGood, hBand⟩ := Finset.mem_filter.mp hi
        have hLocal := hError i hGood
        rw [hBand] at hLocal
        have hRatio : residual / (scale * radius j) ≤ distance i :=
          (div_le_iff₀ hDenom).2 (by simpa only [mul_comm (distance i)] using hLocal)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg hResidual hDenom.le) hRatio 2) (hWeight i)
  calc
    _ = ∑ _j ∈ Finset.range levels, massScale * (residual / scale) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range levels, ∑ i ∈ good.filter (fun i => band i = j), risk i :=
      Finset.sum_le_sum hShell
    _ = ∑ i ∈ good, risk i := Finset.sum_fiberwise_of_maps_to hMaps risk
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
      (fun i _ _ => mul_nonneg (hWeight i) (sq_nonneg _))

end QuantumAlgorithmResearch.NsdeWiener
