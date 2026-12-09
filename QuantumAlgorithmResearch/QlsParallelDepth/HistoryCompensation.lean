module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Geometric compensating weights for the clock of a segmented history.
-/

@[expose] public section

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth

/-- Predecessor of the number of Bell segments for a prefix of length j. -/
def bridges (r j : ℕ) : ℕ := (j - 1) / r

/-- Every bridge has a full segment before it, including the zero-length case. -/
theorem bridges_mul_le (r j : ℕ) : bridges r j * r ≤ j :=
  (Nat.div_mul_le_self (j - 1) r).trans (Nat.sub_le _ _)

/-- The geometric decay of a history with parameter K is at least one half per K steps. -/
theorem history_decay (K : ℕ) (hK : 2 ≤ K) :
    (1 - 1 / (K : ℝ)) ^ K ≤ (1 / 2 : ℝ) := by
  have hk : 2 ≤ (K : ℝ) := by exact_mod_cast hK
  have hk0 : 0 < (K : ℝ) := by linarith
  have hk1 : 0 < (K : ℝ) - 1 := by linarith
  have hpos : 0 ≤ 1 / ((K : ℝ) - 1) := div_nonneg zero_le_one hk1.le
  have hprod : (1 - 1 / (K : ℝ)) * (1 + 1 / ((K : ℝ) - 1)) = 1 := by
    field_simp [hk0.ne', hk1.ne']
    ring
  have hquot : 1 ≤ (K : ℝ) * (1 / ((K : ℝ) - 1)) := by
    rw [mul_one_div, le_div_iff₀ (by linarith : 0 < (K : ℝ) - 1)]
    linarith
  have hpow : 2 ≤ (1 + 1 / ((K : ℝ) - 1)) ^ K :=
    le_trans (by linarith) (one_add_mul_le_pow (by linarith) K)
  have hρ : 0 ≤ 1 - 1 / (K : ℝ) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by linarith : 0 < (K : ℝ))]
    linarith
  have hmult := mul_le_mul_of_nonneg_left hpow (pow_nonneg hρ K)
  rw [← mul_pow, hprod, one_pow] at hmult
  linarith

/-- At segment length 2Km, the squared Bell cost is covered by geometric decay. -/
theorem history_segment_budget (K m : ℕ) (hK : 2 ≤ K) :
    ((2 : ℝ) ^ m) ^ 2 * (1 - 1 / (K : ℝ)) ^ (2 * K * m) ≤ 1 := by
  have hk : 2 ≤ (K : ℝ) := by exact_mod_cast hK
  have hbase : 0 ≤ 1 - 1 / (K : ℝ) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by linarith : 0 < (K : ℝ))]
    linarith
  have he : 2 * K * m = K * (m * 2) := by ac_rfl
  rw [he, pow_mul (1 - 1 / (K : ℝ)), ← pow_mul (2 : ℝ)]
  calc
    _ ≤ (2 : ℝ) ^ (m * 2) * (1 / 2 : ℝ) ^ (m * 2) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pow_nonneg hbase _) (history_decay K hK) _) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- A squared, Bell-compensated clock amplitude is bounded by the unsquared envelope. -/
theorem compensated_square_le {ρ d : ℝ} {r : ℕ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hd : 0 ≤ d)
    (hbudget : d ^ 2 * ρ ^ r ≤ 1) (j : ℕ) :
    (ρ ^ j * d ^ bridges r j) ^ 2 ≤ ρ ^ j := by
  have htail : ρ ^ j ≤ ρ ^ (bridges r j * r) :=
    pow_le_pow_of_le_one hρ hρ₁ (bridges_mul_le r j)
  have hstep : ρ ^ j * d ^ (bridges r j * 2) ≤ 1 := by
    calc
      _ ≤ ρ ^ (bridges r j * r) * d ^ (bridges r j * 2) :=
        mul_le_mul_of_nonneg_right htail (pow_nonneg hd _)
      _ = (d ^ 2 * ρ ^ r) ^ bridges r j := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r, Nat.mul_comm 2, mul_comm]
      _ ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) hbudget (bridges r j)
  calc
    _ = (ρ ^ j * d ^ (bridges r j * 2)) * ρ ^ j := by rw [pow_mul]; ring
    _ ≤ 1 * ρ ^ j := mul_le_mul_of_nonneg_right hstep (pow_nonneg hρ _)
    _ = ρ ^ j := one_mul _

/-- Multiplying the preweighted branch by its actual Bell attenuation restores its amplitude. -/
theorem compensated_amp_recovers {ρ d : ℝ} (hd : d ≠ 0) (r j : ℕ) :
    (ρ ^ j * d ^ bridges r j) * (d ^ bridges r j)⁻¹ = ρ ^ j :=
  mul_inv_cancel_right₀ (pow_ne_zero _ hd) _

/-- Truncated geometric clock weights lose at most a factor two upon compensation. -/
theorem sum_compensated_square_le {ρ d : ℝ} {r : ℕ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hd : 0 ≤ d)
    (hbudget : d ^ 2 * ρ ^ r ≤ 1) (T : ℕ) :
    (∑ j ∈ Finset.range T, (ρ ^ j * d ^ bridges r j) ^ 2) ≤
      2 * ∑ j ∈ Finset.range T, (ρ ^ j) ^ 2 := by
  have hgeom : (1 + ρ) * (∑ j ∈ Finset.range T, (ρ ^ j) ^ 2) =
      (1 + ρ ^ T) * ∑ j ∈ Finset.range T, ρ ^ j := by
    have hone : ρ ≠ 1 := ne_of_lt hρ₁
    have hsq : ρ ^ 2 ≠ 1 := ne_of_lt <| calc
      ρ ^ 2 = ρ * ρ := pow_two _
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hρ₁.le hρ
      _ < 1 := by simpa using hρ₁
    rw [show (∑ j ∈ Finset.range T, (ρ ^ j) ^ 2) =
        ∑ j ∈ Finset.range T, (ρ ^ 2) ^ j by
          apply Finset.sum_congr rfl
          intro j _
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
    rw [geom_sum_eq hsq, geom_sum_eq hone, pow_right_comm ρ 2 T]
    generalize ρ ^ T = x
    field_simp [sub_ne_zero.mpr hsq, sub_ne_zero.mpr hone]
    ring
  have hbound : (∑ j ∈ Finset.range T, ρ ^ j) ≤ 2 * ∑ j ∈ Finset.range T, (ρ ^ j) ^ 2 := by
    calc
      (∑ j ∈ Finset.range T, ρ ^ j) = 1 * ∑ j ∈ Finset.range T, ρ ^ j := (one_mul _).symm
      _ ≤ (1 + ρ ^ T) * ∑ j ∈ Finset.range T, ρ ^ j :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pow_nonneg hρ T)) (by positivity)
      _ = (1 + ρ) * ∑ j ∈ Finset.range T, (ρ ^ j) ^ 2 := hgeom.symm
      _ ≤ 2 * ∑ j ∈ Finset.range T, (ρ ^ j) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact (Finset.sum_le_sum fun j _ => compensated_square_le hρ hρ₁.le hd hbudget j).trans
    hbound

/-- For the concrete history clock, successful projection retains at least half the mass. -/
theorem history_success_at_least_half (K m T : ℕ) (hK : 2 ≤ K) (hT : 0 < T) :
    let ρ : ℝ := 1 - 1 / (K : ℝ)
    let d : ℝ := (2 : ℝ) ^ m
    let r := 2 * K * m
    (1 / 2 : ℝ) ≤ (∑ j ∈ Finset.range T, (ρ ^ j) ^ 2) /
      (∑ j ∈ Finset.range T, (ρ ^ j * d ^ bridges r j) ^ 2) := by
  dsimp
  have hk : 2 ≤ (K : ℝ) := by exact_mod_cast hK
  have hdiv : 0 < 1 / (K : ℝ) := div_pos zero_lt_one (by linarith)
  have hbase : 0 ≤ 1 - 1 / (K : ℝ) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by linarith : 0 < (K : ℝ))]
    linarith
  have hsum := sum_compensated_square_le hbase (by linarith) (by positivity)
    (history_segment_budget K m hK) T
  have hp : 0 < (∑ j ∈ Finset.range T,
      ((1 - 1 / (K : ℝ)) ^ j * ((2 : ℝ) ^ m) ^ bridges (2 * K * m) j) ^ 2) := by
    apply Finset.sum_pos'
    · intro j _
      positivity
    · exact ⟨0, Finset.mem_range.mpr hT, by simp [bridges]⟩
  apply (le_div_iff₀ hp).mpr
  linarith

end QuantumAlgorithmResearch.QlsParallelDepth
