module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

General Fourier-filter LCU bounds for the parallel QLS depth construction: nonnegative
coefficient normalization, uniform stopband decay, Bell-bridge amplitude compensation, and
the unified postselection success and error budget for a general `A`.
-/

@[expose] public section

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.FilterLcu

/-- Multiplicity of the lattice frequency `k` in an even real Fourier filter. -/
def mult (k : ℕ) : ℝ := if k = 0 then 1 else 2

/-- Even real Fourier filter `θ ↦ ∑_{k ≤ L} mult k * w k * cos (k θ)` on the lattice. -/
noncomputable def filterValue (w : ℕ → ℝ) (L : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (L + 1), mult k * w k * Real.cos ((k : ℝ) * θ)

/-- With nonnegative coefficients the LCU weight equals the filter value at the origin. -/
theorem lcuWeight_eq_filter_zero (w : ℕ → ℝ) (L : ℕ) (hw : ∀ k, 0 ≤ w k) :
    ∑ k ∈ Finset.range (L + 1), mult k * |w k| = filterValue w L 0 := by
  unfold filterValue
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_zero, Real.cos_zero, mul_one, abs_of_nonneg (hw k)]

/-- A nonnegative-coefficient filter bounded by one at the origin gives LCU weight at most one. -/
theorem lcuWeight_le_one (w : ℕ → ℝ) (L : ℕ) (hw : ∀ k, 0 ≤ w k)
    (hone : filterValue w L 0 ≤ 1) : ∑ k ∈ Finset.range (L + 1), mult k * |w k| ≤ 1 := by
  rw [lcuWeight_eq_filter_zero w L hw]
  exact hone

/-- Every block of `u` frequencies beyond the stopband edge costs a factor `1/4` in amplitude. -/
theorem stopband_decay (g : ℕ → ℝ) (u : ℕ) (hstep : ∀ ν, g (ν + u) ≤ (1 / 4 : ℝ) * g ν)
    (ν q : ℕ) : g (ν + q * u) ≤ (1 / 4 : ℝ) ^ q * g ν := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    calc
      g (ν + q * u + u) ≤ (1 / 4 : ℝ) * g (ν + q * u) := hstep _
      _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ q * g ν) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 4 : ℝ) ^ (q + 1) * g ν := by rw [pow_succ]; ring

/-- At `J` blocks beyond the stopband edge the amplitude is at most `4^{-J}`. -/
theorem stopband_tail_le (g : ℕ → ℝ) (u : ℕ)
    (hstep : ∀ ν, g (ν + u) ≤ (1 / 4 : ℝ) * g ν)
    (ν₀ J : ℕ) (hedge : g ν₀ ≤ 1) : g (ν₀ + J * u) ≤ (1 / 4 : ℝ) ^ J := by
  calc
    g (ν₀ + J * u) ≤ (1 / 4 : ℝ) ^ J * g ν₀ := stopband_decay g u hstep ν₀ J
    _ ≤ (1 / 4 : ℝ) ^ J * 1 :=
      mul_le_mul_of_nonneg_left hedge (pow_nonneg (by norm_num) J)
    _ = _ := mul_one _

/-- Uniform stopband bound: every frequency `ν ≥ ν₀` is damped by `4^{-⌊(ν - ν₀)/u⌋}`. -/
theorem stopband_uniform_tail (g : ℕ → ℝ) (u : ℕ) (hmono : Antitone g) (hstep : ∀ ν, g (ν + u) ≤ (1 / 4 : ℝ) * g ν)
    (ν₀ ν : ℕ) (hν : ν₀ ≤ ν) (hedge : g ν₀ ≤ 1) :
    g ν ≤ (1 / 4 : ℝ) ^ ((ν - ν₀) / u) := by
  have hle : ν₀ + (ν - ν₀) / u * u ≤ ν := by
    have h1 := Nat.div_mul_le_self (ν - ν₀) u
    have h2 : ν₀ + (ν - ν₀) / u * u ≤ ν₀ + (ν - ν₀) := Nat.add_le_add_left h1 _
    rwa [Nat.add_sub_cancel' hν] at h2
  exact (hmono hle).trans (stopband_tail_le g u hstep ν₀ _ hedge)

/-- A normalized Bell bridge on `m` qubits shrinks the amplitude by `2^{-m}`. -/
theorem bell_amplitude_shrink (m : ℕ) : ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by
  rw [← inv_pow, one_div]

/-- The Bell factor of `BellContraction.normalized_bellClose` on `Fin (2 ^ m)` is `2^{-m}`. -/
theorem bell_factor_fin_two_pow (m : ℕ) :
    ((Fintype.card (Fin (2 ^ m)) : ℝ))⁻¹ = (1 / 2 : ℝ) ^ m := by
  rw [Fintype.card_fin]
  exact_mod_cast bell_amplitude_shrink m

/-- Premultiplying by `2^{m(s-1)}` restores the amplitude lost through `s-1` bridges. -/
theorem preweight_restores_amplitude (m s : ℕ) :
    (((2 : ℝ) ^ m)⁻¹) ^ (s - 1) * (2 : ℝ) ^ (m * (s - 1)) = 1 := by
  rw [inv_pow, pow_mul]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by positivity))

/-- After premultiplication by `2^{m(s-1)}` the segment weights are still dominated by the
trigonometric coefficients, so the unified LCU weight is at most one. -/
theorem lcuWeight_premultiplied_le_one {s L : ℕ} (m : ℕ) (γ : ℕ → ℝ) (β : Fin s → ℕ → ℝ)
    (hdom : ∀ k ∈ Finset.range L,
      (2 : ℝ) ^ (m * (s - 1)) * ∑ seg, |β seg k| ≤ γ k)
    (hnorm : ∑ k ∈ Finset.range L, γ k ≤ 1) :
    ∑ seg, ∑ k ∈ Finset.range L, (2 : ℝ) ^ (m * (s - 1)) * |β seg k| ≤ 1 := by
  rw [Finset.sum_comm]
  calc
    ∑ k ∈ Finset.range L, ∑ seg, (2 : ℝ) ^ (m * (s - 1)) * |β seg k| =
        ∑ k ∈ Finset.range L, (2 : ℝ) ^ (m * (s - 1)) * ∑ seg, |β seg k| := by
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k ∈ Finset.range L, γ k := Finset.sum_le_sum fun k hk => hdom k hk
    _ ≤ 1 := hnorm

/-- Twelve independent attempts, each succeeding with probability at least `1/10`, succeed with
probability at least `1/2`. -/
theorem unified_success_at_least_half {p : ℝ} (hp : 1 / 10 ≤ p) (hp1 : p ≤ 1) :
    (1 : ℝ) / 2 ≤ 1 - (1 - p) ^ 12 := by
  have h0 : 0 ≤ 1 - p := by linarith
  have hle : 1 - p ≤ 1 - 1 / 10 := by linarith
  have h := (pow_le_pow_left₀ h0 hle 12).trans
    (by norm_num : (1 - 1 / 10 : ℝ) ^ 12 ≤ 1 / 2)
  linarith

/-- With LCU weight `weight ≤ 1`, postselection keeps at least the squared coarse overlap. -/
theorem postselection_keeps_overlap {weight c : ℝ} (hweight0 : 0 < weight) (hweight : weight ≤ 1) :
    c ^ 2 ≤ c ^ 2 / weight ^ 2 := by
  apply (le_div_iff₀ (pow_pos hweight0 2)).mpr
  calc
    c ^ 2 * weight ^ 2 ≤ c ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hweight0.le hweight 2)
        (sq_nonneg c)
    _ = c ^ 2 := mul_one _

/-- A single trial succeeds with probability at least `1/10` once the squared coarse overlap is. -/
theorem single_trial_success_at_least_tenth {weight c : ℝ} (hweight0 : 0 < weight) (hweight : weight ≤ 1)
    (hc : 1 / 10 ≤ c ^ 2) : 1 / 10 ≤ c ^ 2 / weight ^ 2 :=
  hc.trans (postselection_keeps_overlap hweight0 hweight)

/-- Twelve independent attempts in an LCU normalized by its positive active weight succeed
with probability at least `1/2`. -/
theorem general_A_unified_success {weight c : ℝ} (hweight0 : 0 < weight) (hweight : weight ≤ 1) (hc0 : 0 ≤ c)
    (hcweight : c ≤ weight) (hc : 1 / 10 ≤ c ^ 2) : (1 : ℝ) / 2 ≤ 1 - (1 - c ^ 2 / weight ^ 2) ^ 12 := by
  have hp1 : c ^ 2 / weight ^ 2 ≤ 1 := by
    apply (div_le_one (pow_pos hweight0 2)).mpr
    exact pow_le_pow_left₀ hc0 hcweight 2
  exact unified_success_at_least_half (single_trial_success_at_least_tenth hweight0 hweight hc) hp1

/-- A segmented operator whose per-segment error is `ε/(128 L)` has total error at most `ε/128`. -/
theorem segmented_operator_error_le {ε : ℝ} (L : ℕ) (hL : 0 < L)
    (e : ℕ → ℝ) (he : ∀ i ∈ Finset.range L, e i ≤ ε / (128 * (L : ℝ))) :
    ∑ i ∈ Finset.range L, e i ≤ ε / 128 := by
  calc
    ∑ i ∈ Finset.range L, e i ≤ ∑ i ∈ Finset.range L, ε / (128 * (L : ℝ)) := Finset.sum_le_sum he
    _ = (L : ℝ) * (ε / (128 * (L : ℝ))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε / 128 := by field_simp [Nat.cast_ne_zero.mpr hL.ne']

/-- The unified postselection amplifies the operator error by at most `128`, so `ε/128` meets `ε`. -/
theorem final_operator_error_le {ε η : ℝ} (hη : η ≤ ε / 128) : 128 * η ≤ ε := by
  calc
    (128 : ℝ) * η ≤ (128 : ℝ) * (ε / 128) := mul_le_mul_of_nonneg_left hη (by norm_num)
    _ = ε := by field_simp

/-- Nonnegative-frequency coefficients after convolution with the auxiliary triangular windows. -/
noncomputable def windowedCoeff (u J : ℕ) (base : ℕ → ℝ) (k : ℕ) : ℝ :=
  base k * ∏ j ∈ Finset.range J, Real.sinc (2 * k / ((u : ℝ) * ((j + 1 : ℕ) : ℝ))) ^ 2

/-- A product with an initial run of quarter-bounded factors has the corresponding decay. -/
private theorem product_quarter_bound (f : ℕ → ℝ) (J d : ℕ)
    (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1)
    (hsmall : ∀ j < d, f j ≤ 1 / 4) :
    (∏ j ∈ Finset.range J, f j) ≤ (1 / 4 : ℝ) ^ min J d := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    by_cases hn : n < d
    · rw [min_eq_left (Nat.succ_le_of_lt hn), pow_succ]
      exact mul_le_mul (by simpa [min_eq_left hn.le] using ih) (hsmall n hn) (hf0 n)
        (pow_nonneg (by norm_num) n)
    · have hdn : d ≤ n := Nat.le_of_not_gt hn
      rw [min_eq_right (hdn.trans (Nat.le_succ n))]
      calc
        _ ≤ (∏ j ∈ Finset.range n, f j) * 1 :=
          mul_le_mul_of_nonneg_left (hf1 n) (Finset.prod_nonneg fun j _ => hf0 j)
        _ ≤ _ := by simpa [min_eq_right hdn] using ih

/-- The triangular-window product has nonnegative coefficients and a quarter factor
for each active frequency block, up to the number of windows. -/
theorem windowedCoeff_bounds (u J k : ℕ) (hu : 0 < u) (base : ℕ → ℝ) (hb : 0 ≤ base k) :
    0 ≤ windowedCoeff u J base k ∧
      windowedCoeff u J base k ≤ base k * (1 / 4 : ℝ) ^ min J (k / u) := by
  let arg := fun (j : ℕ) => 2 * (k : ℝ) / ((u : ℝ) * ((j + 1 : ℕ) : ℝ))
  let f := fun j => Real.sinc (arg j) ^ 2
  have hf0 (j : ℕ) : 0 ≤ f j := sq_nonneg _
  have hf1 (j : ℕ) : f j ≤ 1 := by
    simpa [f, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (Real.sinc (arg j))) (Real.abs_sinc_le_one (arg j)) 2
  have hsmall (j : ℕ) (hj : j < k / u) : f j ≤ 1 / 4 := by
    have hk : (j + 1) * u ≤ k := (Nat.le_div_iff_mul_le hu).1 (Nat.succ_le_of_lt hj)
    have hden : 0 < (u : ℝ) * ((j + 1 : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast hu) (by positivity)
    have hk' : ((j + 1 : ℕ) : ℝ) * (u : ℝ) ≤ k := by exact_mod_cast hk
    have harg : 2 ≤ arg j := by
      apply (le_div_iff₀ hden).2
      nlinarith
    have hpos : 0 < arg j := by linarith
    have habs : |Real.sinc (arg j)| ≤ 1 / 2 := by
      rw [Real.sinc_of_ne_zero hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact (Real.abs_sin_le_one _).trans (by linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg (Real.sinc (arg j))) habs 2
    rw [sq_abs] at hsq
    norm_num at hsq
    exact hsq
  exact ⟨mul_nonneg hb (Finset.prod_nonneg fun j _ => hf0 j),
    mul_le_mul_of_nonneg_left (product_quarter_bound f J (k / u) hf0 hf1 hsmall) hb⟩

/-- Every finite omitted tail has a uniform angular bound when the corresponding
base coefficients have mass at most one. -/
theorem windowed_tail_le (u J : ℕ) (hu : 0 < u) (base : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ base k)
    (tail : Finset ℕ) (htail : ∀ k ∈ tail, u * J ≤ k)
    (hmass : ∑ k ∈ tail, mult k * base k ≤ 1) (θ : ℝ) :
    |∑ k ∈ tail, mult k * windowedCoeff u J base k * Real.cos ((k : ℝ) * θ)| ≤
      (1 / 4 : ℝ) ^ J := by
  let decay := (1 / 4 : ℝ) ^ J
  have hdecay : 0 ≤ decay := by positivity
  calc
    _ ≤ ∑ k ∈ tail, |mult k * windowedCoeff u J base k * Real.cos ((k : ℝ) * θ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ tail, mult k * base k * decay := by
      apply Finset.sum_le_sum
      intro k hk
      have hm : 0 ≤ mult k := by unfold mult; split <;> norm_num
      have hk' : J ≤ k / u := (Nat.le_div_iff_mul_le hu).2 (by simpa [Nat.mul_comm] using htail k hk)
      obtain ⟨ha0, ha⟩ := windowedCoeff_bounds u J k hu base (hb0 k)
      rw [min_eq_left hk'] at ha
      rw [abs_mul, abs_of_nonneg (mul_nonneg hm ha0)]
      calc
        _ ≤ mult k * windowedCoeff u J base k * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg hm ha0)
        _ ≤ _ := by rw [mul_one, mul_assoc]; exact mul_le_mul_of_nonneg_left ha hm
    _ = (∑ k ∈ tail, mult k * base k) * decay := by rw [Finset.sum_mul]
    _ ≤ 1 * decay := mul_le_mul_of_nonneg_right hmass hdecay
    _ = _ := one_mul _

/-- Number of qubits lost across all active Bell bridges of frequency `k`. -/
def bellExponent (u m k : ℕ) : ℕ := m * ((k - 1) / (u * m))

/-- Every active bridge has a full segment before it. -/
theorem bellExponent_le_blocks (u m k : ℕ) (hu : 0 < u) :
    bellExponent u m k ≤ k / u := by
  apply (Nat.le_div_iff_mul_le hu).2
  unfold bellExponent
  calc
    m * ((k - 1) / (u * m)) * u = (k - 1) / (u * m) * (u * m) := by ac_rfl
    _ ≤ k - 1 := Nat.div_mul_le_self _ _
    _ ≤ k := Nat.sub_le _ _

/-- A quarter per frequency block pays all Bell preweights and stays within the base coefficient. -/
theorem damped_weight_le_base (u m J k : ℕ) (hu : 0 < u) (hk : k ≤ u * J)
    {a base : ℝ} (hbase : 0 ≤ base)
    (ha : a ≤ base * (1 / 4 : ℝ) ^ min J (k / u)) :
    a * (2 : ℝ) ^ bellExponent u m k ≤ base := by
  have hblocks : k / u ≤ J := by
    rw [Nat.mul_comm] at hk
    exact (Nat.div_le_div_right hk).trans_eq (Nat.mul_div_cancel J hu)
  rw [min_eq_right hblocks] at ha
  calc
    a * (2 : ℝ) ^ bellExponent u m k ≤
        (base * (1 / 4 : ℝ) ^ (k / u)) * (2 : ℝ) ^ bellExponent u m k :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ (base * (1 / 4 : ℝ) ^ (k / u)) * (2 : ℝ) ^ (k / u) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (bellExponent_le_blocks u m k hu))
        (by positivity)
    _ = base * (1 / 2 : ℝ) ^ (k / u) := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    _ ≤ base * 1 := mul_le_mul_of_nonneg_left
      (by simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (k / u))) hbase
    _ = base := mul_one _

/-- The active PREP weights plus a virtual branch have total mass one. -/
theorem normalized_filter_weights (u m J : ℕ) (hu : 0 < u) (a base : ℕ → ℝ)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ base k)
    (ha : ∀ k, a k ≤ base k * (1 / 4 : ℝ) ^ min J (k / u))
    (hb : filterValue base (u * J) 0 ≤ 1) :
    let weights := fun k => mult k * (a k * (2 : ℝ) ^ bellExponent u m k)
    let total := ∑ k ∈ Finset.range (u * J + 1), weights k
    (∀ k, 0 ≤ weights k) ∧ 0 ≤ 1 - total ∧ total + (1 - total) = 1 := by
  dsimp only
  have hmult (k : ℕ) : 0 ≤ mult k := by
    unfold mult
    split <;> norm_num
  refine ⟨fun k => mul_nonneg (hmult k) (mul_nonneg (ha0 k) (by positivity)), ?_, by ring⟩
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ k ∈ Finset.range (u * J + 1), mult k * base k := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ u * J := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left
        (damped_weight_le_base u m J k hu hk' (hb0 k) (ha k)) (hmult k)
    _ = filterValue base (u * J) 0 := by simp [filterValue]
    _ ≤ 1 := hb

/-- Applying branchwise Bell attenuation to the compensated coefficients recovers the filter. -/
theorem compensated_filter_eq (u m J : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    (∑ k ∈ Finset.range (u * J + 1),
      mult k * (a k * (2 : ℝ) ^ bellExponent u m k) *
        ((2 : ℝ) ^ bellExponent u m k)⁻¹ * Real.cos ((k : ℝ) * θ)) =
      filterValue a (u * J) θ := by
  unfold filterValue
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc (mult k) (a k), mul_assoc (mult k * a k),
    mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]

/-- At unit PREP normalization, a padded zero block leaves the success probability
within the perturbation of the ideal filter mass times the coarse-state overlap. -/
theorem padded_filter_success {mass overlap error p : ℝ}
    (hmass : 1 / 2 ≤ mass) (hoverlap : 1 / 2 ≤ overlap)
    (herror : error ≤ 1 / 128) (hp : mass ^ 2 * overlap - 2 * error ≤ p)
    (hp1 : p ≤ 1) : (1 / 10 : ℝ) ≤ p ∧ (2 / 3 : ℝ) ≤ 1 - (1 - p) ^ 12 := by
  have hmass_sq : (1 / 2 : ℝ) ^ 2 ≤ mass ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hmass 2
  have hideal : (1 / 8 : ℝ) ≤ mass ^ 2 * overlap := by
    calc
      (1 / 8 : ℝ) = (1 / 2) ^ 2 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hmass_sq hoverlap (by norm_num) (sq_nonneg mass)
  have htrial : (1 / 10 : ℝ) ≤ p := by linarith
  have hfail : (1 - p) ^ 12 ≤ (9 / 10 : ℝ) ^ 12 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 12
  have hconstant : (9 / 10 : ℝ) ^ 12 ≤ 1 / 3 := by norm_num
  exact ⟨htrial, by linarith [hfail.trans hconstant]⟩

end QuantumAlgorithmResearch.QlsParallelDepth.FilterLcu
