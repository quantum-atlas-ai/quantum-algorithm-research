import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
import Qatlib.Concepts.ScaledSqrt.SqrtBounds.ScaledRationalSqrt
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ScaledSqrt.SqrtBounds

/-!
# Executed rational intervals for exact normalized direction inner products

Two actual rational square-root brackets supply upper norms. Their quotient
inner product is a rational center, clipped outward to a rational interval of
width at most `ξ`. The required bracket precision is `ξ * ρ / 8`; this gives
center error at most `ξ / 2`, rather than confusing center error with interval
width. This is the stricter precision refinement of the R05 numerical stage.

The recorded cost is the sum of the two executed square-root comparison
ledgers, exactly `2*k`. Clipping has two further rational order comparisons;
the ledger is not a total arithmetic-operation or Turing bit-cost statement.
Norm-square range assumptions are numerical preconditions. Inner-product
accuracy and interval containment are conclusions, not supplied certificates.
-/

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalDirectionIntervals

open GaussianPairModel WholeGraphMatchingEnergy

/-- The exact rational squared Euclidean norm. -/
def rationalNormSq (x : Fin 3 → ℚ) : ℚ := ∑ a : Fin 3, x a ^ 2

/-- The exact rational dot product before normalization. -/
def rationalDot (x y : Fin 3 → ℚ) : ℚ := ∑ a : Fin 3, x a * y a

/-- The upper endpoint of the actually executed scaled square-root bracket. -/
def upperNorm (x : Fin 3 → ℚ) (R : ℚ) (k : ℕ) : ℚ :=
  (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (rationalNormSq x) R k).2.1

/-- The computed rational inner product center. -/
def innerCenter (x y : Fin 3 → ℚ) (R : ℚ) (k : ℕ) : ℚ :=
  rationalDot x y / (upperNorm x R k * upperNorm y R k)

/-- Two executed brackets, the clipped outward interval, and their actual
square-root comparison count. The two clipping comparisons are not in this ledger. -/
def directionIntervalCounted (x y : Fin 3 → ℚ) (R ξ : ℚ) (k : ℕ) :
    (ℚ × ℚ) × ℕ :=
  let bx := Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (rationalNormSq x) R k
  let brY := Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (rationalNormSq y) R k
  let t := rationalDot x y / (bx.2.1 * brY.2.1)
  ((max (-1) (t - ξ / 2), min 1 (t + ξ / 2)), bx.2.2 + brY.2.2)

/-- The actual output interval, projected from the counted computation. -/
def directionInterval (x y : Fin 3 → ℚ) (R ξ : ℚ) (k : ℕ) : ℚ × ℚ :=
  (directionIntervalCounted x y R ξ k).1

theorem directionInterval_eq (x y : Fin 3 → ℚ) (R ξ : ℚ) (k : ℕ) :
    directionInterval x y R ξ k =
      (max (-1) (innerCenter x y R k - ξ / 2),
        min 1 (innerCenter x y R k + ξ / 2)) := rfl

theorem rationalNormSq_nonneg (x : Fin 3 → ℚ) : 0 ≤ rationalNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The square-root count is obtained from the two executed bracket ledgers. -/
theorem directionIntervalCounted_comparisons (x y : Fin 3 → ℚ)
    (R ξ : ℚ) (k : ℕ) (hR : 0 < R)
    (hx : rationalNormSq x ≤ R ^ 2) (hy : rationalNormSq y ≤ R ^ 2) :
    (directionIntervalCounted x y R ξ k).2 = 2 * k := by
  obtain ⟨_, _, _, _, _, _, hkx, _, _⟩ :=
    Qatlib.Concepts.ScaledSqrt.SqrtBounds.g1 (rationalNormSq x) R k hR
      (rationalNormSq_nonneg x) (by simpa only [pow_two] using hx)
  obtain ⟨_, _, _, _, _, _, hky, _, _⟩ :=
    Qatlib.Concepts.ScaledSqrt.SqrtBounds.g1 (rationalNormSq y) R k hR
      (rationalNormSq_nonneg y) (by simpa only [pow_two] using hy)
  change (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (rationalNormSq x) R k).2.2 +
    (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (rationalNormSq y) R k).2.2 = 2 * k
  rw [hkx, hky]
  omega

noncomputable section

/-- Real Euclidean interpretation of the rational vector. -/
def realVector (x : Fin 3 → ℚ) : E := WithLp.toLp 2 (fun a => (x a : ℝ))

/-- Exact unit target, with the existing total convention at zero. -/
def exactDirection (x : Fin 3 → ℚ) : Fin 3 → ℝ :=
  fun a => direction (realVector x) a

/-- The subunit vector used only to analyze the computed center. It is not
substituted for the exact unit preparation target. -/
def upperScaledVector (x : Fin 3 → ℚ) (R : ℚ) (k : ℕ) : E :=
  ((upperNorm x R k : ℝ))⁻¹ • realVector x

theorem realVector_norm_sq (x : Fin 3 → ℚ) :
    ‖realVector x‖ ^ 2 = (rationalNormSq x : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [realVector, rationalNormSq]

theorem rationalDot_cast_eq_inner (x y : Fin 3 → ℚ) :
    (rationalDot x y : ℝ) = ⟪realVector x, realVector y⟫ := by
  simp only [rationalDot, realVector, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Rat.cast_sum, Rat.cast_mul, Pi.star_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem exactDirection_unit (x : Fin 3 → ℚ) :
    ∑ a : Fin 3, exactDirection x a ^ 2 = 1 := by
  change ∑ a : Fin 3, (direction (realVector x) a) ^ 2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq, norm_direction, one_pow]

theorem innerCenter_cast_eq_inner (x y : Fin 3 → ℚ) (R : ℚ) (k : ℕ) :
    (innerCenter x y R k : ℝ) =
      ⟪upperScaledVector x R k, upperScaledVector y R k⟫ := by
  simp only [innerCenter, Rat.cast_mul, Rat.cast_inv, upperScaledVector,
    real_inner_smul_left, real_inner_smul_right, rationalDot_cast_eq_inner,
    div_eq_mul_inv, mul_inv_rev]
  ring

private theorem exactDirection_inner (x y : Fin 3 → ℚ) :
    blochInner (exactDirection x) (exactDirection y) =
      ⟪direction (realVector x), direction (realVector y)⟫ := by
  unfold blochInner exactDirection
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.inner_apply, mul_comm]

/-- Both norm bounds and the upper approximation gap come from the executed
bracket and rational norm-square bounds. -/
theorem upperNorm_bounds (x : Fin 3 → ℚ) (ρ R : ℚ) (k : ℕ)
    (hρ : 0 < ρ) (hR : 0 < R)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hhi : rationalNormSq x ≤ R ^ 2) :
    (ρ : ℝ) / 2 ≤ ‖realVector x‖ ∧
      ‖realVector x‖ ≤ (upperNorm x R k : ℝ) ∧
      (upperNorm x R k : ℝ) - ‖realVector x‖ ≤ (R / (2 : ℚ) ^ k : ℚ) := by
  obtain ⟨hl, _, _, _, _, hw, _, hlR, huR⟩ :=
    Qatlib.Concepts.ScaledSqrt.SqrtBounds.g1 (rationalNormSq x) R k hR
      (rationalNormSq_nonneg x) (by simpa only [pow_two] using hhi)
  have hsqrt : Real.sqrt (rationalNormSq x : ℝ) = ‖realVector x‖ := by
    rw [← realVector_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt] at hlR huR
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hloR : (ρ : ℝ) ^ 2 / 4 ≤ ‖realVector x‖ ^ 2 := by
    rw [realVector_norm_sq]
    exact_mod_cast hlo
  have hwidth :
      ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (rationalNormSq x) R k).2.1 : ℝ) -
        ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (rationalNormSq x) R k).1 : ℝ) =
      (R / (2 : ℚ) ^ k : ℚ) := by exact_mod_cast hw
  refine ⟨?_, huR, ?_⟩
  · nlinarith [norm_nonneg (realVector x)]
  · dsimp only [upperNorm]
    linarith

/-- The computed vector has norm at most one and is close to the actual unit
direction. Precision is paid by the real output width of rational bisection. -/
theorem upperScaledVector_bounds (x : Fin 3 → ℚ) (ρ R ξ : ℚ) (k : ℕ)
    (hρ : 0 < ρ) (hR : 0 < R) (hξ : 0 < ξ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hhi : rationalNormSq x ≤ R ^ 2)
    (hprecision : R / (2 : ℚ) ^ k ≤ ξ * ρ / 8) :
    ‖upperScaledVector x R k‖ ≤ 1 ∧
      ‖upperScaledVector x R k - direction (realVector x)‖ ≤ (ξ : ℝ) / 4 := by
  obtain ⟨hloR, hupper, hgap⟩ := upperNorm_bounds x ρ R k hρ hR hlo hhi
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hξR : (0 : ℝ) < ξ := by exact_mod_cast hξ
  have hr : 0 < ‖realVector x‖ := lt_of_lt_of_le (by positivity) hloR
  have hq : (0 : ℝ) < upperNorm x R k := hr.trans_le hupper
  have hx : realVector x ≠ 0 := norm_ne_zero_iff.mp hr.ne'
  have hprec : ((R / (2 : ℚ) ^ k : ℚ) : ℝ) ≤ (ξ : ℝ) * (ρ : ℝ) / 8 := by
    exact_mod_cast hprecision
  have hratio : ‖realVector x‖ / (upperNorm x R k : ℝ) ≤ 1 :=
    (div_le_one hq).2 hupper
  have hnorm : ‖upperScaledVector x R k‖ =
      ‖realVector x‖ / (upperNorm x R k : ℝ) := by
    rw [upperScaledVector, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    ring
  have hscale : upperScaledVector x R k =
      (‖realVector x‖ / (upperNorm x R k : ℝ)) • direction (realVector x) := by
    rw [upperScaledVector, direction, if_neg hx, smul_smul]
    congr 1
    field_simp [hr.ne', hq.ne']
  have hsub : upperScaledVector x R k - direction (realVector x) =
      (‖realVector x‖ / (upperNorm x R k : ℝ) - 1) • direction (realVector x) := by
    rw [hscale, sub_smul, one_smul]
  have hdist : ‖upperScaledVector x R k - direction (realVector x)‖ =
      ((upperNorm x R k : ℝ) - ‖realVector x‖) / (upperNorm x R k : ℝ) := by
    rw [hsub, norm_smul, norm_direction, mul_one,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hratio)]
    field_simp [hq.ne']
    ring
  refine ⟨by rwa [hnorm], ?_⟩
  rw [hdist]
  apply (div_le_iff₀ hq).2
  have hlowq : (ρ : ℝ) / 2 ≤ (upperNorm x R k : ℝ) := hloR.trans hupper
  have hm := mul_le_mul_of_nonneg_left hlowq hξR.le
  linarith

/-- The numerical error of the actual rational center is half the requested
interval width. No desired approximation error is a premise. -/
theorem innerCenter_error (x y : Fin 3 → ℚ) (ρ R ξ : ℚ) (k : ℕ)
    (hρ : 0 < ρ) (hR : 0 < R) (hξ : 0 < ξ)
    (hxlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hxhi : rationalNormSq x ≤ R ^ 2)
    (hylo : ρ ^ 2 / 4 ≤ rationalNormSq y) (hyhi : rationalNormSq y ≤ R ^ 2)
    (hprecision : R / (2 : ℚ) ^ k ≤ ξ * ρ / 8) :
    |(innerCenter x y R k : ℝ) - blochInner (exactDirection x) (exactDirection y)| ≤
      (ξ : ℝ) / 2 := by
  obtain ⟨_, hx⟩ := upperScaledVector_bounds x ρ R ξ k hρ hR hξ hxlo hxhi hprecision
  obtain ⟨hyunit, hy⟩ := upperScaledVector_bounds y ρ R ξ k hρ hR hξ hylo hyhi hprecision
  rw [innerCenter_cast_eq_inner, exactDirection_inner]
  have he : ⟪upperScaledVector x R k, upperScaledVector y R k⟫ -
      ⟪direction (realVector x), direction (realVector y)⟫ =
      ⟪upperScaledVector x R k - direction (realVector x), upperScaledVector y R k⟫ +
        ⟪direction (realVector x), upperScaledVector y R k - direction (realVector y)⟫ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ |⟪upperScaledVector x R k - direction (realVector x), upperScaledVector y R k⟫| +
        |⟪direction (realVector x), upperScaledVector y R k - direction (realVector y)⟫| :=
      abs_add_le _ _
    _ ≤ ‖upperScaledVector x R k - direction (realVector x)‖ * ‖upperScaledVector y R k‖ +
        ‖direction (realVector x)‖ * ‖upperScaledVector y R k - direction (realVector y)‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (ξ : ℝ) / 4 * 1 + 1 * ((ξ : ℝ) / 4) := by
      rw [norm_direction]
      exact add_le_add (mul_le_mul hx hyunit (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hy (by norm_num))
    _ = _ := by ring

/-- The actual clipped rational interval contains the exact unit-direction
inner product, has width at most `ξ`, lies in `[-1,1]`, and records `2*k`
executed square-root comparisons. -/
theorem directionInterval_sound (x y : Fin 3 → ℚ) (ρ R ξ : ℚ) (k : ℕ)
    (hρ : 0 < ρ) (hR : 0 < R) (hξ : 0 < ξ)
    (hxlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hxhi : rationalNormSq x ≤ R ^ 2)
    (hylo : ρ ^ 2 / 4 ≤ rationalNormSq y) (hyhi : rationalNormSq y ≤ R ^ 2)
    (hprecision : R / (2 : ℚ) ^ k ≤ ξ * ρ / 8) :
    ((directionInterval x y R ξ k).1 : ℝ) ≤
        blochInner (exactDirection x) (exactDirection y) ∧
      blochInner (exactDirection x) (exactDirection y) ≤
        ((directionInterval x y R ξ k).2 : ℝ) ∧
      (directionInterval x y R ξ k).1 ≤ (directionInterval x y R ξ k).2 ∧
      (directionInterval x y R ξ k).2 - (directionInterval x y R ξ k).1 ≤ ξ ∧
      -1 ≤ (directionInterval x y R ξ k).1 ∧
      (directionInterval x y R ξ k).2 ≤ 1 ∧
      (directionIntervalCounted x y R ξ k).2 = 2 * k := by
  have he := innerCenter_error x y ρ R ξ k hρ hR hξ hxlo hxhi hylo hyhi hprecision
  have hi := directionInner_mem_Icc (realVector x, realVector y)
  change -1 ≤ ⟪direction (realVector x), direction (realVector y)⟫ ∧
    ⟪direction (realVector x), direction (realVector y)⟫ ≤ 1 at hi
  rw [← exactDirection_inner] at hi
  have hlo : ((directionInterval x y R ξ k).1 : ℝ) ≤
      blochInner (exactDirection x) (exactDirection y) := by
    rw [directionInterval_eq]
    push_cast
    apply max_le hi.1
    have := (abs_le.mp he).2
    linarith
  have hhi : blochInner (exactDirection x) (exactDirection y) ≤
      ((directionInterval x y R ξ k).2 : ℝ) := by
    rw [directionInterval_eq]
    push_cast
    apply le_min hi.2
    have := (abs_le.mp he).1
    linarith
  refine ⟨hlo, hhi, ?_, ?_, ?_, ?_,
    directionIntervalCounted_comparisons x y R ξ k hR hxhi hyhi⟩
  · exact_mod_cast hlo.trans hhi
  · rw [directionInterval_eq]
    have hl := le_max_right (-1 : ℚ) (innerCenter x y R k - ξ / 2)
    have hu := min_le_right (1 : ℚ) (innerCenter x y R k + ξ / 2)
    dsimp only [Prod.fst, Prod.snd]
    linarith
  · rw [directionInterval_eq]
    exact le_max_left _ _
  · rw [directionInterval_eq]
    exact min_le_left _ _

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalDirectionIntervals
