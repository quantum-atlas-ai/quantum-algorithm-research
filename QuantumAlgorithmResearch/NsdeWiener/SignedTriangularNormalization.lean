module

public import Mathlib.Algebra.Ring.GeomSum
public import QuantumAlgorithmResearch.NsdeWiener.TriangularBridgeInformation

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Energies of terminally invisible compact responses

A quartic response with zero value and slope at both endpoints can be
generated on one cell in either Wiener model. Its three square integrals
and two cross integrals determine the noise-kernel normalization.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

private theorem bump_integral_from_primitive {f F : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ x, HasDerivAt F (f x) x) :
    (∫ x in (0 : ℝ)..1, f x) = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)

/-- The compact quartic response and its first two derivatives have
exact unit-cell energies used to normalize the hidden Wiener kernels. -/
public theorem terminal_quartic_bump_unit_energies :
    (∫ x in (0 : ℝ)..1, (x ^ 2 * (1 - x) ^ 2) ^ 2) = 1 / 630 ∧
    (∫ x in (0 : ℝ)..1, (2 * x - 6 * x ^ 2 + 4 * x ^ 3) ^ 2) = 2 / 105 ∧
    (∫ x in (0 : ℝ)..1, (2 - 12 * x + 12 * x ^ 2) ^ 2) = 4 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := bump_integral_from_primitive
      (f := fun x => (x ^ 2 * (1 - x) ^ 2) ^ 2)
      (F := fun x => (1 / 5) * x ^ 5 - (2 / 3) * x ^ 6 + (6 / 7) * x ^ 7 -
        (1 / 2) * x ^ 8 + (1 / 9) * x ^ 9)
      (by fun_prop) (fun x => by
        convert (((((hasDerivAt_pow 5 x).const_mul (1 / 5)).sub
          ((hasDerivAt_pow 6 x).const_mul (2 / 3))).add
          ((hasDerivAt_pow 7 x).const_mul (6 / 7))).sub
          ((hasDerivAt_pow 8 x).const_mul (1 / 2))).add
          ((hasDerivAt_pow 9 x).const_mul (1 / 9)) using 1 <;> ring)
    norm_num at h ⊢
    exact h
  · have h := bump_integral_from_primitive
      (f := fun x => (2 * x - 6 * x ^ 2 + 4 * x ^ 3) ^ 2)
      (F := fun x => (4 / 3) * x ^ 3 - 6 * x ^ 4 + (52 / 5) * x ^ 5 -
        8 * x ^ 6 + (16 / 7) * x ^ 7)
      (by fun_prop) (fun x => by
        convert (((((hasDerivAt_pow 3 x).const_mul (4 / 3)).sub
          ((hasDerivAt_pow 4 x).const_mul 6)).add
          ((hasDerivAt_pow 5 x).const_mul (52 / 5))).sub
          ((hasDerivAt_pow 6 x).const_mul 8)).add
          ((hasDerivAt_pow 7 x).const_mul (16 / 7)) using 1 <;> ring)
    norm_num at h ⊢
    exact h
  · have h := hidden_bridge_legendre_integrals.2.2.1
    calc
      _ = ∫ x in (0 : ℝ)..1, 4 * (6 * x ^ 2 - 6 * x + 1) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, h]; norm_num

private theorem terminal_quartic_bump_zero_cross :
    (∫ x in (0 : ℝ)..1, (2 * x - 6 * x ^ 2 + 4 * x ^ 3) * (x ^ 2 * (1 - x) ^ 2)) = 0 ∧
    (∫ x in (0 : ℝ)..1, (2 - 12 * x + 12 * x ^ 2) * (2 * x - 6 * x ^ 2 + 4 * x ^ 3)) = 0 := by
  have hBump (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 * (1 - t) ^ 2)
      (2 * x - 6 * x ^ 2 + 4 * x ^ 3) x := by
    have hDerivative := (hasDerivAt_pow 2 x).mul
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow 2)
    apply hDerivative.congr_deriv
    dsimp
    ring
  have hSlope (x : ℝ) : HasDerivAt (fun t : ℝ => 2 * t - 6 * t ^ 2 + 4 * t ^ 3)
      (2 - 12 * x + 12 * x ^ 2) x := by
    convert (((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
      ((hasDerivAt_pow 3 x).const_mul 4) using 1 <;> ring
  constructor
  · have h := bump_integral_from_primitive
      (f := fun x => (2 * x - 6 * x ^ 2 + 4 * x ^ 3) * (x ^ 2 * (1 - x) ^ 2))
      (F := fun x => (x ^ 2 * (1 - x) ^ 2) ^ 2 / 2)
      (by fun_prop) (fun x => by
        convert ((hBump x).pow 2).div_const 2 using 1 <;> ring)
    norm_num at h ⊢
    exact h
  · have h := bump_integral_from_primitive
      (f := fun x => (2 - 12 * x + 12 * x ^ 2) * (2 * x - 6 * x ^ 2 + 4 * x ^ 3))
      (F := fun x => (2 * x - 6 * x ^ 2 + 4 * x ^ 3) ^ 2 / 2)
      (by fun_prop) (fun x => by
        convert ((hSlope x).pow 2).div_const 2 using 1 <;> ring)
    norm_num at h ⊢
    exact h

private theorem square_mix_integral_without_cross
    (f g : ℝ → ℝ) (c d : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hCross : (∫ x in (0 : ℝ)..1, f x * g x) = 0) :
    (∫ x in (0 : ℝ)..1, (c * f x + d * g x) ^ 2) =
      c ^ 2 * (∫ x in (0 : ℝ)..1, (f x) ^ 2) +
        d ^ 2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
  have h₁ : IntervalIntegrable (fun x => c ^ 2 * (f x) ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hf.pow 2)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => (2 * c * d) * (f x * g x)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hf.mul hg)).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun x => d ^ 2 * (g x) ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
  calc
    _ = ∫ x in (0 : ℝ)..1,
        (c ^ 2 * (f x) ^ 2 + (2 * c * d) * (f x * g x)) + d ^ 2 * (g x) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hCross, mul_zero, add_zero]

/-- The first-derivative and second-derivative forcing kernels pay the
sum of the scaled energies, since the appropriate cross integrals vanish.
The time rescaling for the two Wiener models is applied by the caller. -/
public theorem terminal_bump_forcing_unit_energies (c d : ℝ) :
    (∫ x in (0 : ℝ)..1, (c * (2 * x - 6 * x ^ 2 + 4 * x ^ 3) +
        d * (x ^ 2 * (1 - x) ^ 2)) ^ 2) = c ^ 2 * (2 / 105) + d ^ 2 * (1 / 630) ∧
    (∫ x in (0 : ℝ)..1, (c * (2 - 12 * x + 12 * x ^ 2) +
        d * (2 * x - 6 * x ^ 2 + 4 * x ^ 3)) ^ 2) = c ^ 2 * (4 / 5) + d ^ 2 * (2 / 105) := by
  obtain ⟨hBump, hSlope, hCurvature⟩ := terminal_quartic_bump_unit_energies
  obtain ⟨hCross₁, hCross₂⟩ := terminal_quartic_bump_zero_cross
  constructor
  · rw [square_mix_integral_without_cross _ _ c d (by fun_prop) (by fun_prop) hCross₁,
      hSlope, hBump]
  · rw [square_mix_integral_without_cross _ _ c d (by fun_prop) (by fun_prop) hCross₂,
      hCurvature, hSlope]

open scoped BigOperators

/-- A fixed law of first-coordinate shells with cubic mass decay pays
bounded quadratic work when the number of retained modes doubles per
shell. The bound includes all retained shells irrespective of the cutoff. -/
public theorem terminal_endpoint_refinement_expected_square_le
    {I : Type*}
    (probability : I → ℝ) (good : Finset I) (band : I → ℕ) (levels : ℕ)
    (base massCap : ℝ) (hCap : 0 ≤ massCap)
    (hCover : ∀ i ∈ good, band i < levels)
    (hMass : ∀ j < levels,
      (∑ i ∈ good.filter (fun i => band i = j), probability i) ≤ massCap * (1 / 8 : ℝ) ^ j) :
    (∑ i ∈ good, probability i * (base * (2 : ℝ) ^ band i) ^ 2) ≤
      2 * massCap * base ^ 2 := by
  let work (i : I) := probability i * (base * (2 : ℝ) ^ band i) ^ 2
  have hMaps (i : I) (hi : i ∈ good) : band i ∈ Finset.range levels :=
    Finset.mem_range.mpr (hCover i hi)
  have hShell (j : ℕ) (hj : j ∈ Finset.range levels) :
      (∑ i ∈ good.filter (fun i => band i = j), work i) ≤
        (massCap * base ^ 2) * (1 / 2 : ℝ) ^ j := by
    have hPower : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      rw [← pow_mul, Nat.mul_comm j 2, pow_mul] <;> norm_num
    calc
      _ = (∑ i ∈ good.filter (fun i => band i = j), probability i) *
          (base * (2 : ℝ) ^ j) ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [work, (Finset.mem_filter.mp hi).2]
      _ ≤ (massCap * (1 / 8 : ℝ) ^ j) * (base * (2 : ℝ) ^ j) ^ 2 :=
        mul_le_mul_of_nonneg_right (hMass j (Finset.mem_range.mp hj)) (sq_nonneg _)
      _ = (massCap * base ^ 2) * ((1 / 8 : ℝ) ^ j * (4 : ℝ) ^ j) := by
        rw [mul_pow, hPower]
        ring
      _ = _ := by rw [← mul_pow]; norm_num
  have hWork : (∑ i ∈ good, work i) ≤
      (massCap * base ^ 2) * ∑ j ∈ Finset.range levels, (1 / 2 : ℝ) ^ j := by
    calc
      _ = ∑ j ∈ Finset.range levels, ∑ i ∈ good.filter (fun i => band i = j), work i :=
        (Finset.sum_fiberwise_of_maps_to hMaps work).symm
      _ ≤ ∑ j ∈ Finset.range levels, (massCap * base ^ 2) * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum hShell
      _ = _ := by rw [Finset.mul_sum]
  have hGeom : (∑ j ∈ Finset.range levels, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    have hSum := geom_sum_mul_of_le_one (x := (1 / 2 : ℝ)) (by norm_num) levels
    have hPow : 0 ≤ (1 / 2 : ℝ) ^ levels := pow_nonneg (by norm_num) _
    linarith only [hSum, hPow]
  calc
    _ ≤ (massCap * base ^ 2) * ∑ j ∈ Finset.range levels, (1 / 2 : ℝ) ^ j := hWork
    _ ≤ (massCap * base ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left hGeom (mul_nonneg hCap (sq_nonneg _))
    _ = _ := by ring

end QuantumAlgorithmResearch.NsdeWiener
