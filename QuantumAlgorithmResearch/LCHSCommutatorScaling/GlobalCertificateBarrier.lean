import QuantumAlgorithmResearch.LCHSCommutatorScaling.GlobalCertificateBarrierModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
/-!
# Global Positive Certificate Volume Barrier and Kernel-Invariance Theorems

This module proves the results of Section `sec:joint-certificate-barrier`
(`joint_certificate_barrier.tex`):
- Two-point scalar transfer lower bounds (`15 / 16 ≤ quadratureMass w`, `Real.exp (-1) < 3 / 8`,
  `1 / 2 < quadratureMoment w k 1`, and `scalarTransferIncrement_le_first_moment`).
- Weighted Chebyshev / Hölder moment hierarchy:
  `(quadratureMoment w k 1) ^ m ≤ (quadratureMass w) ^ (m - 1) * quadratureMoment w k m`.
- Multi-product branch dilation and `mpfBeta` lower bounds.
- Global positive certificate volume barrier (`thm:global-certificate-barrier`),
  weak-coupling barrier (`cor:weak-global-certificate-barrier`),
  optimal-kernel barrier invariance (`cor:optimal-kernel-barrier-invariance`),
  and certificate upper bound (`prop:global-certificate-upper`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-! ## 1. Two-Point Scalar Transfer Lower Bounds -/

/-- Under `TwoPointScalarTransferContract`, the total quadrature weight mass is at least `15 / 16`. -/
theorem quadratureMass_ge_fifteen_sixteenths {K : ℕ} {w k : Fin K → ℝ} {F0 F1 : ℝ}
    (h : TwoPointScalarTransferContract w k F0 F1) :
    (15 / 16 : ℝ) ≤ quadratureMass w := by
  have h1 : 1 - F0 ≤ 1 / 16 := (abs_sub_le_iff.mp h.zero_target_error).2
  have h2 : F0 ≤ |F0| := le_abs_self F0
  have h3 := h.zero_transfer_le_mass
  linarith

/-- Rational upper bound `exp (-1) < 3 / 8` from `exp (-1) < 0.36788 < 0.375`. -/
theorem exp_neg_one_lt_three_eighths : Real.exp (-1) < (3 / 8 : ℝ) := by
  have h_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
  have h_eval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have h_exp1 : (8 / 3 : ℝ) < Real.exp 1 := by linarith
  have h_inv : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (-1)]

/-- Under `TwoPointScalarTransferContract`, the first absolute frequency moment satisfies
`1 / 2 < quadratureMoment w k 1`. -/
theorem quadratureMoment_one_gt_half {K : ℕ} {w k : Fin K → ℝ} {F0 F1 : ℝ}
    (h : TwoPointScalarTransferContract w k F0 F1) :
    (1 / 2 : ℝ) < quadratureMoment w k 1 := by
  have h0 : 1 - F0 ≤ 1 / 16 := (abs_sub_le_iff.mp h.zero_target_error).2
  have h1 : F1 - Real.exp (-1) ≤ 1 / 16 := (abs_sub_le_iff.mp h.unit_target_error).1
  have hdiff : F0 - F1 ≤ |F1 - F0| := by
    rw [abs_sub_comm]
    exact le_abs_self (F0 - F1)
  have hmom := h.increment_le_first_moment
  have hexp := exp_neg_one_lt_three_eighths
  linarith

/-- For non-negative weights `w i ≥ 0`, the real Laplace two-point increment satisfies
`scalarTransferIncrement w k ≤ quadratureMoment w k 1`. -/
theorem scalarTransferIncrement_le_first_moment {K : ℕ} (w k : Fin K → ℝ)
    (hw : ∀ i : Fin K, 0 ≤ w i) :
    scalarTransferIncrement w k ≤ quadratureMoment w k 1 := by
  unfold scalarTransferIncrement quadratureMoment
  apply Finset.sum_le_sum
  intro i _
  simp only [pow_one]
  have hexp : 1 - Real.exp (-|k i|) ≤ |k i| := by
    linarith [Real.add_one_le_exp (-|k i|)]
  exact mul_le_mul_of_nonneg_left hexp (hw i)

/-! ## 2. Moment Hierarchy and Power-Mean Lower Bounds -/

/-- Non-negativity of `quadratureMass w` for `w i ≥ 0`. -/
theorem quadratureMass_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : ∀ i : Fin K, 0 ≤ w i) :
    0 ≤ quadratureMass w :=
  Finset.sum_nonneg (fun i _ => hw i)

/-- Non-negativity of `quadratureMoment w k q` for `w i ≥ 0`. -/
theorem quadratureMoment_nonneg {K : ℕ} {w : Fin K → ℝ} (k : Fin K → ℝ) (q : ℕ)
    (hw : ∀ i : Fin K, 0 ≤ w i) :
    0 ≤ quadratureMoment w k q :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _))

/-- Pointwise Chebyshev rearrangement inequality `(x ^ m - y ^ m) * (x - y) ≥ 0` for `x, y ≥ 0`. -/
private theorem pow_sub_mul_sub_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    0 ≤ (x ^ m - y ^ m) * (x - y) := by
  rcases le_total y x with hxy | hyx
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy m)) (sub_nonneg.mpr hxy)
  · have h1 : x ^ m - y ^ m ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hx hyx m)
    have h2 : x - y ≤ 0 := sub_nonpos.mpr hyx
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

/-- Product of two `Finset.univ` sums written as a double sum. -/
private theorem sum_mul_sum_eq_double_sum {K : ℕ} (f g : Fin K → ℝ) :
    (∑ i : Fin K, f i) * (∑ j : Fin K, g j) =
      ∑ i : Fin K, ∑ j : Fin K, f i * g j := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Chebyshev step for quadrature moments:
`quadratureMoment w k m * quadratureMoment w k 1 ≤ quadratureMass w * quadratureMoment w k (m + 1)`. -/
theorem quadratureMoment_mul_one_le {K : ℕ} (w k : Fin K → ℝ) (m : ℕ)
    (hw : ∀ i : Fin K, 0 ≤ w i) :
    quadratureMoment w k m * quadratureMoment w k 1 ≤
      quadratureMass w * quadratureMoment w k (m + 1) := by
  have h_double :
      0 ≤ ∑ i : Fin K, ∑ j : Fin K,
        w i * w j * ((|k i| ^ m - |k j| ^ m) * (|k i| - |k j|)) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (hw i) (hw j))
      (pow_sub_mul_sub_nonneg (abs_nonneg _) (abs_nonneg _) m)
  have h1 : quadratureMass w * quadratureMoment w k (m + 1) =
      ∑ i : Fin K, ∑ j : Fin K, w i * (w j * |k j| ^ (m + 1)) :=
    sum_mul_sum_eq_double_sum w (fun j => w j * |k j| ^ (m + 1))
  have h2 : quadratureMass w * quadratureMoment w k (m + 1) =
      ∑ i : Fin K, ∑ j : Fin K, w j * (w i * |k i| ^ (m + 1)) :=
    h1.trans Finset.sum_comm
  have h3 : quadratureMoment w k m * quadratureMoment w k 1 =
      ∑ i : Fin K, ∑ j : Fin K, (w i * |k i| ^ m) * (w j * |k j| ^ 1) :=
    sum_mul_sum_eq_double_sum (fun i => w i * |k i| ^ m) (fun j => w j * |k j| ^ 1)
  have h4 : quadratureMoment w k m * quadratureMoment w k 1 =
      ∑ i : Fin K, ∑ j : Fin K, (w j * |k j| ^ m) * (w i * |k i| ^ 1) :=
    h3.trans Finset.sum_comm
  have h_comb :
      (∑ i : Fin K, ∑ j : Fin K, w i * (w j * |k j| ^ (m + 1)) +
        ∑ i : Fin K, ∑ j : Fin K, w j * (w i * |k i| ^ (m + 1))) -
      (∑ i : Fin K, ∑ j : Fin K, (w i * |k i| ^ m) * (w j * |k j| ^ 1) +
        ∑ i : Fin K, ∑ j : Fin K, (w j * |k j| ^ m) * (w i * |k i| ^ 1)) =
      ∑ i : Fin K, ∑ j : Fin K,
        w i * w j * ((|k i| ^ m - |k j| ^ m) * (|k i| - |k j|)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ, pow_one]
    ring
  linarith

/-- Weighted power-mean / Hölder lower bound for `m ≥ 1`:
`(quadratureMoment w k 1) ^ m ≤ (quadratureMass w) ^ (m - 1) * quadratureMoment w k m`. -/
theorem quadratureMoment_one_pow_le {K : ℕ} (w k : Fin K → ℝ) {m : ℕ}
    (hw : ∀ i : Fin K, 0 ≤ w i) (hm : 1 ≤ m) :
    (quadratureMoment w k 1) ^ m ≤
      (quadratureMass w) ^ (m - 1) * quadratureMoment w k m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have ih' : (quadratureMoment w k 1) ^ (n + 1) ≤
        (quadratureMass w) ^ n * quadratureMoment w k (n + 1) := ih hn1
    change (quadratureMoment w k 1) ^ (n + 2) ≤
      (quadratureMass w) ^ (n + 1) * quadratureMoment w k (n + 2)
    have h_step := quadratureMoment_mul_one_le w k (n + 1) hw
    have h_S_nonneg : 0 ≤ (quadratureMass w) ^ n := pow_nonneg (quadratureMass_nonneg hw) n
    have h_mom1_nonneg : 0 ≤ quadratureMoment w k 1 := quadratureMoment_nonneg k 1 hw
    calc
      (quadratureMoment w k 1) ^ (n + 2)
        = (quadratureMoment w k 1) ^ (n + 1) * quadratureMoment w k 1 := by ring
      _ ≤ ((quadratureMass w) ^ n * quadratureMoment w k (n + 1)) * quadratureMoment w k 1 :=
        mul_le_mul_of_nonneg_right ih' h_mom1_nonneg
      _ = (quadratureMass w) ^ n * (quadratureMoment w k (n + 1) * quadratureMoment w k 1) := by ring
      _ ≤ (quadratureMass w) ^ n * (quadratureMass w * quadratureMoment w k (n + 2)) :=
        mul_le_mul_of_nonneg_left h_step h_S_nonneg
      _ = (quadratureMass w) ^ (n + 1) * quadratureMoment w k (n + 2) := by ring

/-- Under `TwoPointScalarTransferContract`, for every `m ≥ 1`:
`(1 / 2) ^ m ≤ (quadratureMass w) ^ (m - 1) * quadratureMoment w k m`. -/
theorem half_pow_le_quadratureMoment {K : ℕ} {w k : Fin K → ℝ} {F0 F1 : ℝ}
    (h : TwoPointScalarTransferContract w k F0 F1) {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ m ≤ (quadratureMass w) ^ (m - 1) * quadratureMoment w k m := by
  have h1 : (1 / 2 : ℝ) ≤ quadratureMoment w k 1 := (quadratureMoment_one_gt_half h).le
  have hpow : (1 / 2 : ℝ) ^ m ≤ (quadratureMoment w k 1) ^ m :=
    pow_le_pow_left₀ (by norm_num) h1 m
  exact hpow.trans (quadratureMoment_one_pow_le w k h.nonneg_weights hm)

/-- Under `TwoPointScalarTransferContract`, for every `m ≥ 1`:
`(1 / 2) ^ (2 * m) ≤ (quadratureMass w) ^ (2 * m - 1) * quadratureMoment w k (2 * m)`. -/
theorem half_pow_two_mul_le_quadratureMoment {K : ℕ} {w k : Fin K → ℝ} {F0 F1 : ℝ}
    (h : TwoPointScalarTransferContract w k F0 F1) {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ (2 * m) ≤
      (quadratureMass w) ^ (2 * m - 1) * quadratureMoment w k (2 * m) :=
  half_pow_le_quadratureMoment h (by omega)

/-! ## 3. Multi-Product Branch Dilations and `mpfBeta` Lower Bounds -/

/-- Any strictly increasing function `f : Fin m → ℕ` with `1 ≤ f j` satisfies `j.val + 1 ≤ f j`. -/
private theorem val_add_one_le_of_strictMono {m : ℕ} (f : Fin m → ℕ)
    (hpos : ∀ j : Fin m, 1 ≤ f j) (hmono : StrictMono f) :
    ∀ (k : ℕ) (hk : k < m), k + 1 ≤ f ⟨k, hk⟩
  | 0, hk => hpos ⟨0, hk⟩
  | k + 1, hk => by
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have ih := val_add_one_le_of_strictMono f hpos hmono k hk'
    have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := hmono (Nat.lt_succ_self k)
    omega

/-- In a `MultiProductSchedule m`, the `j`-th branch dilation satisfies `j.val + 1 ≤ sched.b j`. -/
theorem MultiProductSchedule.index_add_one_le_b {m : ℕ} (sched : MultiProductSchedule m)
    (j : Fin m) : j.val + 1 ≤ sched.b j :=
  val_add_one_le_of_strictMono sched.b sched.hb_pos sched.hb_mono j.val j.isLt

/-- In a `MultiProductSchedule m`, the maximum branch dilation satisfies `m ≤ sched.bMax`. -/
theorem MultiProductSchedule.m_le_bMax {m : ℕ} (sched : MultiProductSchedule m) :
    m ≤ sched.bMax := by
  have hm := sched.hm
  let j_last : Fin m := ⟨m - 1, by omega⟩
  have h1 : (m - 1) + 1 ≤ sched.b j_last := sched.index_add_one_le_b j_last
  have h2 : sched.b j_last ≤ sched.bMax := sched.hb_max j_last
  omega

/-- Product of `(j.val + 1)` over `j : Fin m` equals `Nat.factorial m`. -/
private theorem prod_fin_val_add_one_eq_factorial :
    ∀ m : ℕ, (∏ j : Fin m, (j.val + 1)) = Nat.factorial m
  | 0 => rfl
  | m + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fin_val_add_one_eq_factorial m, Nat.factorial_succ]
    ring

/-- In a `MultiProductSchedule m`, `(Nat.factorial m : ℝ) ≤ (sched.bMax : ℝ) ^ m`. -/
theorem MultiProductSchedule.factorial_le_bMax_pow {m : ℕ} (sched : MultiProductSchedule m) :
    (Nat.factorial m : ℝ) ≤ (sched.bMax : ℝ) ^ m := by
  have h_nat : Nat.factorial m ≤ sched.bMax ^ m := by
    rw [← prod_fin_val_add_one_eq_factorial m]
    calc
      (∏ j : Fin m, (j.val + 1))
        ≤ ∏ _j : Fin m, sched.bMax := by
          apply Finset.prod_le_prod
          intro j _
          exact (sched.index_add_one_le_b j).trans (sched.hb_max j)
      _ = sched.bMax ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast h_nat

/-- In a `MultiProductSchedule m`, `1 ≤ mpfCoefficientMass sched.a`. -/
theorem MultiProductSchedule.one_le_mpfCoefficientMass {m : ℕ} (sched : MultiProductSchedule m) :
    (1 : ℝ) ≤ mpfCoefficientMass sched.a := by
  unfold mpfCoefficientMass
  rw [← sched.ha_sum]
  exact Finset.sum_le_sum (fun j _ => le_abs_self (sched.a j))

/-- In a `MultiProductSchedule m`, `(sched.bMax : ℝ) ^ (2 * m) * mpfBeta sched.a sched.b m ≥ 1`. -/
theorem MultiProductSchedule.one_le_bMax_pow_mul_mpfBeta {m : ℕ}
    (sched : MultiProductSchedule m) :
    (1 : ℝ) ≤ (sched.bMax : ℝ) ^ (2 * m) * mpfBeta sched.a sched.b m := by
  unfold mpfBeta
  rw [Finset.mul_sum]
  calc
    (1 : ℝ) = ∑ j : Fin m, sched.a j := sched.ha_sum.symm
    _ ≤ ∑ j : Fin m, |sched.a j| := Finset.sum_le_sum (fun j _ => le_abs_self (sched.a j))
    _ ≤ ∑ j : Fin m, (sched.bMax : ℝ) ^ (2 * m) * (|sched.a j| / ((sched.b j : ℝ) ^ (2 * m))) := by
      apply Finset.sum_le_sum
      intro j _
      have hb_pos : (0 : ℝ) < (sched.b j : ℝ) := by exact_mod_cast sched.hb_pos j
      have hb_pow_pos : (0 : ℝ) < (sched.b j : ℝ) ^ (2 * m) := pow_pos hb_pos (2 * m)
      have hb_le : (sched.b j : ℝ) ≤ (sched.bMax : ℝ) := by exact_mod_cast sched.hb_max j
      have hpow_le : (sched.b j : ℝ) ^ (2 * m) ≤ (sched.bMax : ℝ) ^ (2 * m) :=
        pow_le_pow_left₀ hb_pos.le hb_le (2 * m)
      have h_ratio : 1 ≤ (sched.bMax : ℝ) ^ (2 * m) / ((sched.b j : ℝ) ^ (2 * m)) :=
        (one_le_div hb_pow_pos).mpr hpow_le
      calc
        |sched.a j| = 1 * |sched.a j| := by ring
        _ ≤ ((sched.bMax : ℝ) ^ (2 * m) / ((sched.b j : ℝ) ^ (2 * m))) * |sched.a j| :=
          mul_le_mul_of_nonneg_right h_ratio (abs_nonneg _)
        _ = (sched.bMax : ℝ) ^ (2 * m) * (|sched.a j| / ((sched.b j : ℝ) ^ (2 * m))) := by ring

/-! ## 4. Global Positive Certificate Volume Barrier (`thm:global-certificate-barrier`) -/

/-- Under `TwoPointScalarTransferContract` and `LinearCommutatorGrowth`,
`(c * N) ^ m ≤ (quadratureMass w) ^ (m - 1) * ∑ i, w i * (2 * dBar i) ^ m`. -/
theorem linear_defect_moment_lower_bound {K : ℕ} {w k dBar : Fin K → ℝ} {F0 F1 c N : ℝ}
    (h_trans : TwoPointScalarTransferContract w k F0 F1)
    (h_lin : LinearCommutatorGrowth k dBar c N)
    (hc : 0 ≤ c) (hN : 0 ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    (c * N) ^ m ≤ (quadratureMass w) ^ (m - 1) * ∑ i : Fin K, w i * (2 * dBar i) ^ m := by
  have h_pt : (2 * c * N) ^ m * quadratureMoment w k m ≤
      ∑ i : Fin K, w i * (2 * dBar i) ^ m := by
    unfold quadratureMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h_i : 2 * c * N * |k i| ≤ 2 * dBar i := by linarith [h_lin i]
    have h_nonneg : 0 ≤ 2 * c * N * |k i| := by positivity
    have h_pow : (2 * c * N) ^ m * |k i| ^ m ≤ (2 * dBar i) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ h_nonneg h_i m
    calc
      (2 * c * N) ^ m * (w i * |k i| ^ m)
        = w i * ((2 * c * N) ^ m * |k i| ^ m) := by ring
      _ ≤ w i * (2 * dBar i) ^ m := mul_le_mul_of_nonneg_left h_pow (h_trans.nonneg_weights i)
  have h_S_nonneg : 0 ≤ (quadratureMass w) ^ (m - 1) :=
    pow_nonneg (quadratureMass_nonneg h_trans.nonneg_weights) (m - 1)
  have h_half := half_pow_le_quadratureMoment h_trans hm
  calc
    (c * N) ^ m = (2 * c * N) ^ m * (1 / 2 : ℝ) ^ m := by
      rw [← mul_pow]
      ring_nf
    _ ≤ (2 * c * N) ^ m * ((quadratureMass w) ^ (m - 1) * quadratureMoment w k m) :=
      mul_le_mul_of_nonneg_left h_half (by positivity)
    _ = (quadratureMass w) ^ (m - 1) * ((2 * c * N) ^ m * quadratureMoment w k m) := by ring
    _ ≤ (quadratureMass w) ^ (m - 1) * ∑ i : Fin K, w i * (2 * dBar i) ^ m :=
      mul_le_mul_of_nonneg_left h_pt h_S_nonneg

/-- Core schedule inequality: for `sched : MultiProductSchedule m`,
`(3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1) ≤ (3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m) * mpfBeta sched.a sched.b m`. -/
theorem MultiProductSchedule.denom_le_stepBudget_pow_mul_mpfBeta {m : ℕ}
    (sched : MultiProductSchedule m) :
    (3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1) ≤
      (3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m) * mpfBeta sched.a sched.b m := by
  have hr_one : (1 : ℝ) ≤ (sched.r : ℝ) := by exact_mod_cast sched.hr
  have hr_pow : (sched.r : ℝ) ^ (3 * m - 1) ≤ (sched.r : ℝ) ^ (3 * m) :=
    pow_le_pow_right₀ hr_one (Nat.sub_le (3 * m) 1)
  have h_fac := sched.factorial_le_bMax_pow
  have h_beta := sched.one_le_bMax_pow_mul_mpfBeta
  have h_step : (sched.stepBudget : ℝ) ^ (3 * m) =
      (sched.r : ℝ) ^ (3 * m) * (sched.bMax : ℝ) ^ (3 * m) := by
    unfold MultiProductSchedule.stepBudget
    push_cast
    rw [mul_pow]
  have h_bMax_split : (sched.bMax : ℝ) ^ (3 * m) =
      (sched.bMax : ℝ) ^ m * (sched.bMax : ℝ) ^ (2 * m) := by
    rw [← pow_add]
    congr 1
    omega
  have h_fac_r : (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1) ≤
      (sched.bMax : ℝ) ^ m * (sched.r : ℝ) ^ (3 * m) :=
    mul_le_mul h_fac hr_pow (by positivity) (by positivity)
  calc
    (3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1)
      = (3 : ℝ) ^ m * ((Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1)) * 1 := by ring
    _ ≤ (3 : ℝ) ^ m * ((sched.bMax : ℝ) ^ m * (sched.r : ℝ) ^ (3 * m)) *
          ((sched.bMax : ℝ) ^ (2 * m) * mpfBeta sched.a sched.b m) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left h_fac_r (by positivity)
      · exact h_beta
      · norm_num
      · positivity
    _ = (3 : ℝ) ^ m * ((sched.r : ℝ) ^ (3 * m) * ((sched.bMax : ℝ) ^ m * (sched.bMax : ℝ) ^ (2 * m))) *
          mpfBeta sched.a sched.b m := by ring
    _ = (3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m) * mpfBeta sched.a sched.b m := by
      rw [← h_bMax_split, ← h_step]

/-- Non-negativity of `mpfBeta a b ℓ`. -/
theorem mpfBeta_nonneg {M : ℕ} (a : Fin M → ℝ) (b : Fin M → ℕ) (ℓ : ℕ) :
    0 ≤ mpfBeta a b ℓ :=
  Finset.sum_nonneg (fun _j _ => div_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

/-- Theorem `thm:global-certificate-barrier` (part 1, depth obstruction):
if `globalCertificateTopTerm w sched.a sched.b dBar T sched.r m < 6 * quadratureMass w`,
then `c * N * T ^ 3 < 3 * quadratureMass w * (sched.stepBudget : ℝ) ^ 3`. -/
theorem global_certificate_stepBudget_barrier {K m : ℕ} {w k dBar : Fin K → ℝ}
    {F0 F1 c N T : ℝ} (sched : MultiProductSchedule m)
    (h_trans : TwoPointScalarTransferContract w k F0 F1)
    (h_lin : LinearCommutatorGrowth k dBar c N)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (h_cert : globalCertificateTopTerm w sched.a sched.b dBar T sched.r m <
      6 * quadratureMass w) :
    c * N * T ^ 3 < 3 * quadratureMass w * (sched.stepBudget : ℝ) ^ 3 := by
  apply lt_of_not_ge
  intro h_ge
  have hS_pos : 0 < quadratureMass w := by
    linarith [quadratureMass_ge_fifteen_sixteenths h_trans]
  have hm : 1 ≤ m := sched.hm
  have h_pow_ge :
      (3 * quadratureMass w * (sched.stepBudget : ℝ) ^ 3) ^ m ≤ (c * N * T ^ 3) ^ m :=
    pow_le_pow_left₀ (by positivity) h_ge m
  have h_lhs_eq :
      (3 * quadratureMass w * (sched.stepBudget : ℝ) ^ 3) ^ m =
        (quadratureMass w) ^ (m - 1) *
          (quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m))) := by
    have hm_split : (quadratureMass w) ^ m = (quadratureMass w) ^ (m - 1) * quadratureMass w := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [mul_pow, mul_pow, ← pow_mul, hm_split]
    ring
  have h_rhs_eq : (c * N * T ^ 3) ^ m = (c * N) ^ m * T ^ (3 * m) := by
    rw [mul_pow, ← pow_mul]
  have h_mom := linear_defect_moment_lower_bound h_trans h_lin hc hN hm
  have h_chain :
      (quadratureMass w) ^ (m - 1) *
          (quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m))) ≤
        (quadratureMass w) ^ (m - 1) *
          (T ^ (3 * m) * ∑ i : Fin K, w i * (2 * dBar i) ^ m) := by
    calc
      (quadratureMass w) ^ (m - 1) *
          (quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m)))
        = (3 * quadratureMass w * (sched.stepBudget : ℝ) ^ 3) ^ m := h_lhs_eq.symm
      _ ≤ (c * N * T ^ 3) ^ m := h_pow_ge
      _ = (c * N) ^ m * T ^ (3 * m) := h_rhs_eq
      _ ≤ ((quadratureMass w) ^ (m - 1) * ∑ i : Fin K, w i * (2 * dBar i) ^ m) * T ^ (3 * m) :=
        mul_le_mul_of_nonneg_right h_mom (by positivity)
      _ = (quadratureMass w) ^ (m - 1) *
            (T ^ (3 * m) * ∑ i : Fin K, w i * (2 * dBar i) ^ m) := by ring
  have h_cancel :
      quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m)) ≤
        T ^ (3 * m) * ∑ i : Fin K, w i * (2 * dBar i) ^ m :=
    le_of_mul_le_mul_left h_chain (pow_pos hS_pos (m - 1))
  have h_beta_nonneg : 0 ≤ 6 * mpfBeta sched.a sched.b m :=
    mul_nonneg (by norm_num) (mpfBeta_nonneg sched.a sched.b m)
  have h_denom_step := sched.denom_le_stepBudget_pow_mul_mpfBeta
  have h_num_le :
      6 * quadratureMass w *
          ((3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1)) ≤
        (6 * mpfBeta sched.a sched.b m * T ^ (3 * m)) *
          ∑ i : Fin K, w i * (2 * dBar i) ^ m := by
    calc
      6 * quadratureMass w *
          ((3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1))
        ≤ 6 * quadratureMass w *
            ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m) * mpfBeta sched.a sched.b m) :=
          mul_le_mul_of_nonneg_left h_denom_step (by positivity)
      _ = (6 * mpfBeta sched.a sched.b m) *
            (quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m))) := by ring
      _ ≤ (6 * mpfBeta sched.a sched.b m) *
            (T ^ (3 * m) * ∑ i : Fin K, w i * (2 * dBar i) ^ m) :=
          mul_le_mul_of_nonneg_left h_cancel h_beta_nonneg
      _ = (6 * mpfBeta sched.a sched.b m * T ^ (3 * m)) *
            ∑ i : Fin K, w i * (2 * dBar i) ^ m := by ring
  have hr_pos : (0 : ℝ) < (sched.r : ℝ) := by exact_mod_cast sched.hr
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h_denom_pos :
      0 < (3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1) := by positivity
  have h_cert_ge :
      6 * quadratureMass w ≤ globalCertificateTopTerm w sched.a sched.b dBar T sched.r m := by
    unfold globalCertificateTopTerm
    rw [div_mul_eq_mul_div, le_div_iff₀ h_denom_pos]
    exact h_num_le
  linarith

/-- Theorem `thm:global-certificate-barrier` (part 2, paid normalizer obstruction):
if `quadratureMass w ≤ sched.C` and `globalCertificateTopTerm < 6 * quadratureMass w`, then
`(15 / 16) ^ 2 * T ^ 3 * (c * N / 3) < (sched.C * sched.stepBudget) ^ 3`. -/
theorem global_certificate_charged_barrier {K m : ℕ} {w k dBar : Fin K → ℝ}
    {F0 F1 c N T : ℝ} (sched : MultiProductSchedule m)
    (h_trans : TwoPointScalarTransferContract w k F0 F1)
    (h_lin : LinearCommutatorGrowth k dBar c N)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hC : quadratureMass w ≤ sched.C)
    (h_cert : globalCertificateTopTerm w sched.a sched.b dBar T sched.r m <
      6 * quadratureMass w) :
    (15 / 16 : ℝ) ^ 2 * T ^ 3 * (c * N / 3) < (sched.C * (sched.stepBudget : ℝ)) ^ 3 := by
  have h_step := global_certificate_stepBudget_barrier sched h_trans h_lin hc hN hT h_cert
  have hS_lower : (15 / 16 : ℝ) ≤ quadratureMass w :=
    quadratureMass_ge_fifteen_sixteenths h_trans
  have hC_lower : (15 / 16 : ℝ) ≤ sched.C := hS_lower.trans hC
  have hC_pos : 0 < sched.C := by linarith
  have hC_sq : (15 / 16 : ℝ) ^ 2 ≤ sched.C ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hC_lower 2
  have h_step_div : c * N * T ^ 3 / 3 < quadratureMass w * (sched.stepBudget : ℝ) ^ 3 := by
    linarith
  calc
    (15 / 16 : ℝ) ^ 2 * T ^ 3 * (c * N / 3)
      = (15 / 16 : ℝ) ^ 2 * (c * N * T ^ 3 / 3) := by ring
    _ ≤ sched.C ^ 2 * (c * N * T ^ 3 / 3) :=
      mul_le_mul_of_nonneg_right hC_sq (by positivity)
    _ < sched.C ^ 2 * (quadratureMass w * (sched.stepBudget : ℝ) ^ 3) :=
      mul_lt_mul_of_pos_left h_step_div (pow_pos hC_pos 2)
    _ ≤ sched.C ^ 2 * (sched.C * (sched.stepBudget : ℝ) ^ 3) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_right hC (by positivity)
      · positivity
    _ = (sched.C * (sched.stepBudget : ℝ)) ^ 3 := by ring

/-! ## 5. Weak-Coupling Barrier & Optimal-Kernel Barrier Invariance -/

/-- Under `TwoPointScalarTransferContract` and `QuadraticCommutatorGrowth`,
`(d2 * N * ω / 2) ^ m ≤ (quadratureMass w) ^ (2 * m - 1) * ∑ i, w i * (2 * dBar i) ^ m`. -/
theorem quadratic_defect_moment_lower_bound {K : ℕ} {w k dBar : Fin K → ℝ}
    {F0 F1 d2 N ω : ℝ}
    (h_trans : TwoPointScalarTransferContract w k F0 F1)
    (h_quad : QuadraticCommutatorGrowth k dBar d2 N ω)
    (hd2 : 0 ≤ d2) (hN : 0 ≤ N) (hω : 0 ≤ ω) {m : ℕ} (hm : 1 ≤ m) :
    (d2 * N * ω / 2) ^ m ≤
      (quadratureMass w) ^ (2 * m - 1) * ∑ i : Fin K, w i * (2 * dBar i) ^ m := by
  have h_pt : (2 * d2 * N * ω) ^ m * quadratureMoment w k (2 * m) ≤
      ∑ i : Fin K, w i * (2 * dBar i) ^ m := by
    unfold quadratureMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h_abs_sq : |k i| ^ 2 = (k i) ^ 2 := sq_abs (k i)
    have h_i : 2 * d2 * N * ω * |k i| ^ 2 ≤ 2 * dBar i := by
      rw [h_abs_sq]
      linarith [h_quad i]
    have h_nonneg : 0 ≤ 2 * d2 * N * ω * |k i| ^ 2 := by positivity
    have h_pow : (2 * d2 * N * ω) ^ m * |k i| ^ (2 * m) ≤ (2 * dBar i) ^ m := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ h_nonneg h_i m
    calc
      (2 * d2 * N * ω) ^ m * (w i * |k i| ^ (2 * m))
        = w i * ((2 * d2 * N * ω) ^ m * |k i| ^ (2 * m)) := by ring
      _ ≤ w i * (2 * dBar i) ^ m := mul_le_mul_of_nonneg_left h_pow (h_trans.nonneg_weights i)
  have h_S_nonneg : 0 ≤ (quadratureMass w) ^ (2 * m - 1) :=
    pow_nonneg (quadratureMass_nonneg h_trans.nonneg_weights) (2 * m - 1)
  have h_half := half_pow_two_mul_le_quadratureMoment h_trans hm
  calc
    (d2 * N * ω / 2) ^ m = (2 * d2 * N * ω) ^ m * (1 / 2 : ℝ) ^ (2 * m) := by
      rw [pow_mul, ← mul_pow]
      ring_nf
    _ ≤ (2 * d2 * N * ω) ^ m * ((quadratureMass w) ^ (2 * m - 1) * quadratureMoment w k (2 * m)) :=
      mul_le_mul_of_nonneg_left h_half (by positivity)
    _ = (quadratureMass w) ^ (2 * m - 1) * ((2 * d2 * N * ω) ^ m * quadratureMoment w k (2 * m)) := by ring
    _ ≤ (quadratureMass w) ^ (2 * m - 1) * ∑ i : Fin K, w i * (2 * dBar i) ^ m :=
      mul_le_mul_of_nonneg_left h_pt h_S_nonneg

/-- Weak-coupling step-budget barrier: under `QuadraticCommutatorGrowth`,
if `globalCertificateTopTerm < 6 * quadratureMass w`, then
`d2 * N * ω * T ^ 3 < 6 * (quadratureMass w) ^ 2 * (sched.stepBudget : ℝ) ^ 3`. -/
theorem weak_coupling_stepBudget_barrier {K m : ℕ} {w k dBar : Fin K → ℝ}
    {F0 F1 d2 N ω T : ℝ} (sched : MultiProductSchedule m)
    (h_trans : TwoPointScalarTransferContract w k F0 F1)
    (h_quad : QuadraticCommutatorGrowth k dBar d2 N ω)
    (hd2 : 0 ≤ d2) (hN : 0 ≤ N) (hω : 0 ≤ ω) (hT : 0 ≤ T)
    (h_cert : globalCertificateTopTerm w sched.a sched.b dBar T sched.r m <
      6 * quadratureMass w) :
    d2 * N * ω * T ^ 3 < 6 * (quadratureMass w) ^ 2 * (sched.stepBudget : ℝ) ^ 3 := by
  apply lt_of_not_ge
  intro h_ge
  have hS_pos : 0 < quadratureMass w := by
    linarith [quadratureMass_ge_fifteen_sixteenths h_trans]
  have hm : 1 ≤ m := sched.hm
  have h_half_ge :
      3 * (quadratureMass w) ^ 2 * (sched.stepBudget : ℝ) ^ 3 ≤ (d2 * N * ω / 2) * T ^ 3 := by
    linarith
  have h_pow_ge :
      (3 * (quadratureMass w) ^ 2 * (sched.stepBudget : ℝ) ^ 3) ^ m ≤
        ((d2 * N * ω / 2) * T ^ 3) ^ m :=
    pow_le_pow_left₀ (by positivity) h_half_ge m
  have h_lhs_eq :
      (3 * (quadratureMass w) ^ 2 * (sched.stepBudget : ℝ) ^ 3) ^ m =
        (quadratureMass w) ^ (2 * m - 1) *
          (quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m))) := by
    have hm_split :
        (quadratureMass w) ^ (2 * m) = (quadratureMass w) ^ (2 * m - 1) * quadratureMass w := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hm_split]
    ring
  have h_rhs_eq :
      ((d2 * N * ω / 2) * T ^ 3) ^ m = (d2 * N * ω / 2) ^ m * T ^ (3 * m) := by
    rw [mul_pow, ← pow_mul]
  have h_mom := quadratic_defect_moment_lower_bound h_trans h_quad hd2 hN hω hm
  have h_chain :
      (quadratureMass w) ^ (2 * m - 1) *
          (quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m))) ≤
        (quadratureMass w) ^ (2 * m - 1) *
          (T ^ (3 * m) * ∑ i : Fin K, w i * (2 * dBar i) ^ m) := by
    calc
      (quadratureMass w) ^ (2 * m - 1) *
          (quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m)))
        = (3 * (quadratureMass w) ^ 2 * (sched.stepBudget : ℝ) ^ 3) ^ m := h_lhs_eq.symm
      _ ≤ ((d2 * N * ω / 2) * T ^ 3) ^ m := h_pow_ge
      _ = (d2 * N * ω / 2) ^ m * T ^ (3 * m) := h_rhs_eq
      _ ≤ ((quadratureMass w) ^ (2 * m - 1) * ∑ i : Fin K, w i * (2 * dBar i) ^ m) * T ^ (3 * m) :=
        mul_le_mul_of_nonneg_right h_mom (by positivity)
      _ = (quadratureMass w) ^ (2 * m - 1) *
            (T ^ (3 * m) * ∑ i : Fin K, w i * (2 * dBar i) ^ m) := by ring
  have h_cancel :
      quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m)) ≤
        T ^ (3 * m) * ∑ i : Fin K, w i * (2 * dBar i) ^ m :=
    le_of_mul_le_mul_left h_chain (pow_pos hS_pos (2 * m - 1))
  have h_beta_nonneg : 0 ≤ 6 * mpfBeta sched.a sched.b m :=
    mul_nonneg (by norm_num) (mpfBeta_nonneg sched.a sched.b m)
  have h_denom_step := sched.denom_le_stepBudget_pow_mul_mpfBeta
  have h_num_le :
      6 * quadratureMass w *
          ((3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1)) ≤
        (6 * mpfBeta sched.a sched.b m * T ^ (3 * m)) *
          ∑ i : Fin K, w i * (2 * dBar i) ^ m := by
    calc
      6 * quadratureMass w *
          ((3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1))
        ≤ 6 * quadratureMass w *
            ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m) * mpfBeta sched.a sched.b m) :=
          mul_le_mul_of_nonneg_left h_denom_step (by positivity)
      _ = (6 * mpfBeta sched.a sched.b m) *
            (quadratureMass w * ((3 : ℝ) ^ m * (sched.stepBudget : ℝ) ^ (3 * m))) := by ring
      _ ≤ (6 * mpfBeta sched.a sched.b m) *
            (T ^ (3 * m) * ∑ i : Fin K, w i * (2 * dBar i) ^ m) :=
          mul_le_mul_of_nonneg_left h_cancel h_beta_nonneg
      _ = (6 * mpfBeta sched.a sched.b m * T ^ (3 * m)) *
            ∑ i : Fin K, w i * (2 * dBar i) ^ m := by ring
  have hr_pos : (0 : ℝ) < (sched.r : ℝ) := by exact_mod_cast sched.hr
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h_denom_pos :
      0 < (3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1) := by positivity
  have h_cert_ge :
      6 * quadratureMass w ≤ globalCertificateTopTerm w sched.a sched.b dBar T sched.r m := by
    unfold globalCertificateTopTerm
    rw [div_mul_eq_mul_div, le_div_iff₀ h_denom_pos]
    exact h_num_le
  linarith

/-- Corollary `cor:weak-global-certificate-barrier` (Eq. `eq:weak-global-certificate-barrier`):
under `QuadraticCommutatorGrowth k dBar d2 N ω` with `16 * e0 ≤ d2` and `quadratureMass w ≤ sched.C`,
if `globalCertificateTopTerm < 6 * quadratureMass w`, then
`(5 / 2) * e0 * N * ω * T ^ 3 < (sched.C * sched.stepBudget) ^ 3`. -/
theorem weak_coupling_charged_barrier {K m : ℕ} {w k dBar : Fin K → ℝ}
    {F0 F1 e0 d2 N ω T : ℝ} (sched : MultiProductSchedule m)
    (h_trans : TwoPointScalarTransferContract w k F0 F1)
    (h_quad : QuadraticCommutatorGrowth k dBar d2 N ω)
    (he0 : 0 ≤ e0) (hd2 : 16 * e0 ≤ d2) (hN : 0 ≤ N) (hω : 0 ≤ ω) (hT : 0 ≤ T)
    (hC : quadratureMass w ≤ sched.C)
    (h_cert : globalCertificateTopTerm w sched.a sched.b dBar T sched.r m <
      6 * quadratureMass w) :
    (5 / 2 : ℝ) * e0 * N * ω * T ^ 3 < (sched.C * (sched.stepBudget : ℝ)) ^ 3 := by
  have hd2_nonneg : 0 ≤ d2 := by linarith
  have h_step := weak_coupling_stepBudget_barrier sched h_trans h_quad hd2_nonneg hN hω hT h_cert
  have hS_lower : (15 / 16 : ℝ) ≤ quadratureMass w :=
    quadratureMass_ge_fifteen_sixteenths h_trans
  have hC_lower : (15 / 16 : ℝ) ≤ sched.C := hS_lower.trans hC
  have hC_pos : 0 < sched.C := by linarith
  have hS_sq_le_C_sq : (quadratureMass w) ^ 2 ≤ sched.C ^ 2 :=
    pow_le_pow_left₀ (by linarith) hC 2
  have h_step_div :
      (8 / 3 : ℝ) * e0 * N * ω * T ^ 3 < (quadratureMass w) ^ 2 * (sched.stepBudget : ℝ) ^ 3 := by
    have h_e0_le : 16 * e0 * (N * ω * T ^ 3) ≤ d2 * (N * ω * T ^ 3) :=
      mul_le_mul_of_nonneg_right hd2 (by positivity)
    linarith
  calc
    (5 / 2 : ℝ) * e0 * N * ω * T ^ 3
      = (15 / 16 : ℝ) * ((8 / 3 : ℝ) * e0 * N * ω * T ^ 3) := by ring
    _ ≤ sched.C * ((8 / 3 : ℝ) * e0 * N * ω * T ^ 3) :=
      mul_le_mul_of_nonneg_right hC_lower (by positivity)
    _ < sched.C * ((quadratureMass w) ^ 2 * (sched.stepBudget : ℝ) ^ 3) :=
      mul_lt_mul_of_pos_left h_step_div hC_pos
    _ ≤ sched.C * (sched.C ^ 2 * (sched.stepBudget : ℝ) ^ 3) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_right hS_sq_le_C_sq (by positivity)
      · positivity
    _ = (sched.C * (sched.stepBudget : ℝ)) ^ 3 := by ring

/-- Corollary `cor:optimal-kernel-barrier-invariance`:
for any quadrature rule satisfying `TwoPointScalarTransferContract` and
`StripExponentialMomentBound`, both the strip-exponential moment upper bounds and the
kernel-independent volume lower bounds hold simultaneously. -/
theorem optimal_kernel_barrier_invariance {K m : ℕ} {w k dBar_lin dBar_quad : Fin K → ℝ}
    {F0 F1 C_alpha c e0 d2 N ω T : ℝ} (sched : MultiProductSchedule m)
    (h_trans : TwoPointScalarTransferContract w k F0 F1)
    (h_strip : StripExponentialMomentBound w k C_alpha)
    (h_lin : LinearCommutatorGrowth k dBar_lin c N)
    (h_quad : QuadraticCommutatorGrowth k dBar_quad d2 N ω)
    (hc : 0 ≤ c) (he0 : 0 ≤ e0) (hd2 : 16 * e0 ≤ d2)
    (hN : 0 ≤ N) (hω : 0 ≤ ω) (hT : 0 ≤ T)
    (hC : quadratureMass w ≤ sched.C)
    (h_cert_lin : globalCertificateTopTerm w sched.a sched.b dBar_lin T sched.r m <
      6 * quadratureMass w)
    (h_cert_quad : globalCertificateTopTerm w sched.a sched.b dBar_quad T sched.r m <
      6 * quadratureMass w) :
    (∀ q : ℕ, 1 ≤ q → quadratureMoment w k q ≤ (C_alpha * (q : ℝ)) ^ q) ∧
    (1 / 2 : ℝ) < quadratureMoment w k 1 ∧
    (15 / 16 : ℝ) ^ 2 * T ^ 3 * (c * N / 3) < (sched.C * (sched.stepBudget : ℝ)) ^ 3 ∧
    (5 / 2 : ℝ) * e0 * N * ω * T ^ 3 < (sched.C * (sched.stepBudget : ℝ)) ^ 3 :=
  ⟨h_strip.2,
   quadratureMoment_one_gt_half h_trans,
   global_certificate_charged_barrier sched h_trans h_lin hc hN hT hC h_cert_lin,
   weak_coupling_charged_barrier sched h_trans h_quad he0 hd2 hN hω hT hC h_cert_quad⟩

/-! ## 6. Certificate Upper Bound (`prop:global-certificate-upper`) -/

/-- Explicit upper bound on `globalCertificateTopTerm` when `0 ≤ dBar i ≤ dStar` and `0 ≤ w i`. -/
theorem globalCertificateTopTerm_le_of_dBar_le {K m : ℕ} {w dBar : Fin K → ℝ}
    {T dStar : ℝ} (sched : MultiProductSchedule m)
    (hw : ∀ i : Fin K, 0 ≤ w i) (hT : 0 ≤ T)
    (hdBar : ∀ i : Fin K, 0 ≤ dBar i ∧ dBar i ≤ dStar) :
    globalCertificateTopTerm w sched.a sched.b dBar T sched.r m ≤
      (6 * mpfBeta sched.a sched.b m * T ^ (3 * m)) /
        ((3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1)) *
        (quadratureMass w * (2 * dStar) ^ m) := by
  unfold globalCertificateTopTerm
  have h_sum_le :
      ∑ i : Fin K, w i * (2 * dBar i) ^ m ≤ quadratureMass w * (2 * dStar) ^ m := by
    unfold quadratureMass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h_i0 : 0 ≤ 2 * dBar i := by linarith [(hdBar i).1]
    have h_i1 : 2 * dBar i ≤ 2 * dStar := by linarith [(hdBar i).2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_i0 h_i1 m) (hw i)
  have h_pref_nonneg :
      0 ≤ (6 * mpfBeta sched.a sched.b m * T ^ (3 * m)) /
        ((3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1)) := by
    have hbeta := mpfBeta_nonneg sched.a sched.b m
    have hr : (0 : ℝ) ≤ (sched.r : ℝ) := Nat.cast_nonneg sched.r
    have hfac : (0 : ℝ) ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg (Nat.factorial m)
    positivity
  exact mul_le_mul_of_nonneg_left h_sum_le h_pref_nonneg

end QuantumAlgorithmResearch.LCHSCommutatorScaling
