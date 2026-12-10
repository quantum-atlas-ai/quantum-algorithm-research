import QuantumAlgorithmResearch.LCHSCommutatorScaling.StripExponentialScheduleModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Strip-Exponential Kernel Moments, Moment-Adaptive Schedule, and Bounded Pauli Direct Proofs

This module formalizes Proposition `prop:strip-exponential-kernel-moments`,
Proposition `prop:moment-adaptive-schedule`, and Proposition `prop:bounded-pauli-direct`
from `moment_comparison.tex`.

## Main Results
1. **Strip-Exponential Profile and Moment Bounds (`prop:strip-exponential-kernel-moments`)**:
   - `stripExponentialProfile_le_envelope`: `0 ≤ f_{strip, α}(x) ≤ x ^ q * exp(-α x)`.
   - `stripExponentialEnvelope_le_peak_bound`: `x ^ q * exp(-α x) ≤ (q / (α e)) ^ q`.
   - `stripExponentialProfile_le_peak_bound`: `f_{strip, α}(x) ≤ (q / (α e)) ^ q ≤ (q / α) ^ q`.
   - `strip_exponential_grid_root_bound`: discrete moment `q`-th root scale bounded by
     `C_grid ^ (1 / q) * (q / α)`, uniformly in bit-budget `b` and taper parameter `s`.
   - `pauli_moment_profile_bound`: Pauli defect-envelope reduction (`eq:pauli-moment-profile`).
2. **Moment-Adaptive MPF Schedule Comparison (`prop:moment-adaptive-schedule`)**:
   - `momentAdaptiveErrorTerm_eq_reduced`: cancellation of `q` in the single-node PF error proxy.
   - `moment_adaptive_constant_depth_contraction`: constant depth `r ≥ 2 * C_moment * T` achieves
     `(C_moment * T / r) ^ q ≤ (1 / 2) ^ q` uniformly in `q = 2 m` and `b`.
   - `strip_exponential_vs_tapered_depth_threshold`: `2 * C₀ * T = (1 / s) * (2 * C₀ * s * T)`.
   - `non_adaptive_cutoff_vs_strip_exponential`: comparison with worst-node truncation `R_α`.
3. **Bounded Single-Qubit Pauli Direct Comparator (`prop:bounded-pauli-direct`)**:
   - `bounded_pauli_direct_step_contraction` & `bounded_pauli_direct_unit_depth`: direct PF
     contraction `((2 B T) / (q r)) ^ q ≤ (1 / 2) ^ q` at `r = 1` once `q ≥ 4 B T`.
   - `direct_pauli_block_budget_bounds`: block error `e < ε / 128`, trace-norm error `< ε`,
     and postselection amplitude `> 1 / 64` for `δ = ε / 4096` and `S ≤ 4`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-! ## Section 1: Strip-Exponential Profile and Envelope Bounds (`prop:strip-exponential-kernel-moments`) -/

/-- For `x ≥ 0`, the unweighted strip-exponential envelope `x ^ q * exp(-α x)` is non-negative. -/
theorem stripExponentialEnvelope_nonneg (α x : ℝ) (q : ℕ) (hx : 0 ≤ x) :
    0 ≤ stripExponentialEnvelope α x q := by
  unfold stripExponentialEnvelope
  positivity

/-- For `x ≥ 0`, the Cauchy-weighted strip-exponential profile satisfies
`0 ≤ stripExponentialProfile α x q ≤ stripExponentialEnvelope α x q`. -/
theorem stripExponentialProfile_le_envelope (α x : ℝ) (q : ℕ) (hx : 0 ≤ x) :
    0 ≤ stripExponentialProfile α x q ∧
    stripExponentialProfile α x q ≤ stripExponentialEnvelope α x q := by
  unfold stripExponentialProfile stripExponentialEnvelope
  have hnum : 0 ≤ x ^ q * Real.exp (-α * x) := by positivity
  have hden : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  exact ⟨by positivity, div_le_self hnum hden⟩

/-- Elementary exponential peak bound `u * exp(-u) ≤ 1 / e` for all real `u`. -/
theorem mul_exp_neg_le_inv_exp_one (u : ℝ) :
    u * Real.exp (-u) ≤ 1 / Real.exp 1 := by
  have h1 : u ≤ Real.exp (u - 1) := by
    have h := Real.add_one_le_exp (u - 1)
    linarith
  have h2 : u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
  have h3 : Real.exp (u - 1) * Real.exp (-u) = 1 / Real.exp 1 := by
    rw [← Real.exp_add]
    have heq : u - 1 + -u = -1 := by ring
    rw [heq, Real.exp_neg, one_div]
  linarith

/-- Single-factor scaled peak bound `x * exp(-(α / q) * x) ≤ q / (α e)` for `α > 0` and `q > 0`. -/
theorem single_factor_exp_peak_bound (α x : ℝ) (q : ℕ)
    (hα : 0 < α) (hq : 0 < q) :
    x * Real.exp (-(α / (q : ℝ)) * x) ≤ (q : ℝ) / (α * Real.exp 1) := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hαq : 0 < α / (q : ℝ) := div_pos hα hqR
  have hu := mul_exp_neg_le_inv_exp_one ((α / (q : ℝ)) * x)
  have hmul :
      ((q : ℝ) / α) * (((α / (q : ℝ)) * x) * Real.exp (-((α / (q : ℝ)) * x))) ≤
        ((q : ℝ) / α) * (1 / Real.exp 1) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have hlhs :
      ((q : ℝ) / α) * (((α / (q : ℝ)) * x) * Real.exp (-((α / (q : ℝ)) * x))) =
        x * Real.exp (-(α / (q : ℝ)) * x) := by
    have hα_ne : α ≠ 0 := hα.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hqR.ne'
    have hneg : -((α / (q : ℝ)) * x) = -(α / (q : ℝ)) * x := by ring
    rw [hneg]
    field_simp [hα_ne, hq_ne]
  have hrhs : ((q : ℝ) / α) * (1 / Real.exp 1) = (q : ℝ) / (α * Real.exp 1) := by
    ring
  linarith

/-- Peak bound for the strip-exponential envelope (`moment_comparison.tex`, line 127):
for all `α > 0`, `x ≥ 0`, and `q : ℕ`,
`stripExponentialEnvelope α x q ≤ ((q : ℝ) / (α * Real.exp 1)) ^ q`. -/
theorem stripExponentialEnvelope_le_peak_bound (α x : ℝ) (q : ℕ)
    (hα : 0 < α) (hx : 0 ≤ x) :
    stripExponentialEnvelope α x q ≤ ((q : ℝ) / (α * Real.exp 1)) ^ q := by
  unfold stripExponentialEnvelope
  cases q with
  | zero =>
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  | succ k =>
    have hq : 0 < k + 1 := Nat.succ_pos k
    have hqR : (k + 1 : ℝ) ≠ 0 := by positivity
    have hsingle := single_factor_exp_peak_bound α x (k + 1) hα hq
    have hnonneg : 0 ≤ x * Real.exp (-(α / ((k + 1 : ℕ) : ℝ)) * x) := by positivity
    have hpow := pow_le_pow_left₀ hnonneg hsingle (k + 1)
    have hlhs :
        (x * Real.exp (-(α / ((k + 1 : ℕ) : ℝ)) * x)) ^ (k + 1) =
          x ^ (k + 1) * Real.exp (-α * x) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast at hqR ⊢
      field_simp [hqR]
    rw [hlhs] at hpow
    exact hpow

/-- Peak bound for `stripExponentialProfile α x q` on `[0, ∞)` (`prop:strip-exponential-kernel-moments`). -/
theorem stripExponentialProfile_le_peak_bound (α x : ℝ) (q : ℕ)
    (hα : 0 < α) (hx : 0 ≤ x) :
    stripExponentialProfile α x q ≤ stripExponentialPeakBound α q ∧
    stripExponentialPeakBound α q ≤ ((q : ℝ) / α) ^ q := by
  have h1 := (stripExponentialProfile_le_envelope α x q hx).2
  have h2 := stripExponentialEnvelope_le_peak_bound α x q hα hx
  unfold stripExponentialPeakBound
  refine ⟨h1.trans h2, ?_⟩
  apply pow_le_pow_left₀ (by positivity)
  have he1 : 1 ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith
  have hden : α ≤ α * Real.exp 1 := le_mul_of_one_le_right hα.le he1
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg q) hα hden

/-- If a finite quadrature rule `(w, k)` satisfies `StripExponentialGridMajorization w k α C_grid q`,
then for all `q ≥ 1`, its `q`-th root moment scale satisfies
`(discreteQuadratureMoment w k q) ^ (1 / (q : ℝ)) ≤ C_grid ^ (1 / (q : ℝ)) * ((q : ℝ) / α)`,
independently of any bit-precision `b` or logarithmic taper order `s`. -/
theorem strip_exponential_grid_root_bound {K : ℕ} (w k : Fin K → ℝ)
    (α C_grid : ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hgrid : StripExponentialGridMajorization w k α C_grid q) :
    0 ≤ discreteQuadratureMoment w k q ∧
    (discreteQuadratureMoment w k q) ^ (1 / (q : ℝ)) ≤
      C_grid ^ (1 / (q : ℝ)) * ((q : ℝ) / α) := by
  obtain ⟨hα, hC, hw, hmom⟩ := hgrid
  have hmom_nonneg : 0 ≤ discreteQuadratureMoment w k q := by
    unfold discreteQuadratureMoment
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (hw i) (by positivity)
  refine ⟨hmom_nonneg, ?_⟩
  have hqR_pos : 0 < (q : ℝ) := by positivity
  have hqR_ne : (q : ℝ) ≠ 0 := hqR_pos.ne'
  have hinv_nonneg : 0 ≤ 1 / (q : ℝ) := by positivity
  have hqa_nonneg : 0 ≤ (q : ℝ) / α := by positivity
  have hrpow := Real.rpow_le_rpow hmom_nonneg hmom hinv_nonneg
  have hmul :
      (C_grid * ((q : ℝ) / α) ^ q) ^ (1 / (q : ℝ)) =
        C_grid ^ (1 / (q : ℝ)) * (((q : ℝ) / α) ^ q) ^ (1 / (q : ℝ)) :=
    Real.mul_rpow hC (pow_nonneg hqa_nonneg q)
  have hpow_inv : (((q : ℝ) / α) ^ q) ^ (1 / (q : ℝ)) = (q : ℝ) / α := by
    rw [← Real.rpow_natCast ((q : ℝ) / α) q, ← Real.rpow_mul hqa_nonneg]
    have hcancel : (q : ℝ) * (1 / (q : ℝ)) = 1 := mul_one_div_cancel hqR_ne
    rw [hcancel, Real.rpow_one]
  rw [hmul, hpow_inv] at hrpow
  exact hrpow

/-- Pauli node defect-envelope reduction (`moment_comparison.tex`, Eq. `eq:pauli-moment-profile`):
`d(k) M(k)^(p - 1) ≤ 2 ω M(k)^p` for all `ω, a ≥ 0` and `p ≥ 1`. -/
theorem pauli_moment_profile_bound (ω a k : ℝ) (p : ℕ)
    (hω : 0 ≤ ω) (ha : 0 ≤ a) (hp : 1 ≤ p) :
    pauliNodeDefect ω a k * (pauliNodeEnvelope ω a k) ^ (p - 1) ≤
      2 * ω * (pauliNodeEnvelope ω a k) ^ p := by
  unfold pauliNodeDefect pauliNodeEnvelope
  have hM_nonneg : 0 ≤ ω + 2 * a * |k| := by positivity
  have hd_le : 4 * ω * (a * |k|) ≤ 2 * ω * (ω + 2 * a * |k|) := by
    nlinarith [abs_nonneg k]
  have hpow_eq : (ω + 2 * a * |k|) ^ p = (ω + 2 * a * |k|) * (ω + 2 * a * |k|) ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp]
    rw [pow_succ']
  rw [hpow_eq]
  calc
    4 * ω * (a * |k|) * (ω + 2 * a * |k|) ^ (p - 1) ≤
        (2 * ω * (ω + 2 * a * |k|)) * (ω + 2 * a * |k|) ^ (p - 1) :=
      mul_le_mul_of_nonneg_right hd_le (pow_nonneg hM_nonneg (p - 1))
    _ = 2 * ω * ((ω + 2 * a * |k|) * (ω + 2 * a * |k|) ^ (p - 1)) := by ring

/-! ## Section 2: Moment-Adaptive MPF Schedule Comparison (`prop:moment-adaptive-schedule`) -/

/-- For `q ≥ 1`, `momentAdaptiveErrorTerm C_moment T r q` simplifies by canceling `q`
to `momentAdaptiveReducedErrorTerm C_moment T r q = (C_moment * T / r) ^ q`. -/
theorem momentAdaptiveErrorTerm_eq_reduced (C_moment T : ℝ) (r q : ℕ) (hq : 1 ≤ q) :
    momentAdaptiveErrorTerm C_moment T r q =
      momentAdaptiveReducedErrorTerm C_moment T r q := by
  unfold momentAdaptiveErrorTerm momentAdaptiveReducedErrorTerm
  have hqR : (q : ℝ) ≠ 0 := by positivity
  congr 1
  calc
    (C_moment * (q : ℝ) * T) / ((q : ℝ) * (r : ℝ)) =
        ((q : ℝ) * (C_moment * T)) / ((q : ℝ) * (r : ℝ)) := by ring
    _ = (C_moment * T) / (r : ℝ) := mul_div_mul_left (C_moment * T) (r : ℝ) hqR

/-- Constant step-depth contraction for a strip-exponential kernel (`prop:moment-adaptive-schedule`):
if `0 < C_moment`, `0 < T`, `1 ≤ q`, and `stripExponentialDepthThreshold C_moment T ≤ r`
(i.e. `2 * C_moment * T ≤ r`), then `momentAdaptiveErrorTerm C_moment T r q ≤ (1 / 2) ^ q`
and `(C_moment * T / r) ^ q ≤ (1 / 2) ^ q`, with a depth lower bound independent of `q` and `b`. -/
theorem moment_adaptive_constant_depth_contraction (C_moment T : ℝ) (r q : ℕ)
    (hC : 0 < C_moment) (hT : 0 < T) (hq : 1 ≤ q)
    (hr : stripExponentialDepthThreshold C_moment T ≤ (r : ℝ)) :
    momentAdaptiveErrorTerm C_moment T r q ≤ (1 / 2 : ℝ) ^ q ∧
    (C_moment * T / (r : ℝ)) ^ q ≤ (1 / 2 : ℝ) ^ q := by
  unfold stripExponentialDepthThreshold at hr
  have hr_pos : 0 < (r : ℝ) := by nlinarith
  have hbase_nonneg : 0 ≤ C_moment * T / (r : ℝ) := by positivity
  have hbase_le : C_moment * T / (r : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hr_pos]
    linarith
  have hpow : (C_moment * T / (r : ℝ)) ^ q ≤ (1 / 2 : ℝ) ^ q :=
    pow_le_pow_left₀ hbase_nonneg hbase_le q
  rw [momentAdaptiveErrorTerm_eq_reduced C_moment T r q hq]
  exact ⟨hpow, hpow⟩

/-- Comparison between the strip-exponential depth threshold `2 * C₀ * T` and the
tapered depth threshold `2 * C₀ * s * T`: for every `s ≥ 1`, the strip-exponential
threshold equals `(1 / s)` times the tapered threshold and is at most the tapered threshold. -/
theorem strip_exponential_vs_tapered_depth_threshold (C₀ T : ℝ) (p s : ℕ)
    (hC₀ : 0 ≤ C₀) (hT : 0 ≤ T) (hs : 1 ≤ s) :
    stripExponentialDepthThreshold C₀ T =
      (1 / (s : ℝ)) * taperedDepthThreshold C₀ T s ∧
    stripExponentialDepthThreshold C₀ T ≤ taperedDepthThreshold C₀ T s ∧
    stripExponentialMomentProxy C₀ p ≤ taperedMomentProxy C₀ p s := by
  unfold stripExponentialDepthThreshold taperedDepthThreshold
    stripExponentialMomentProxy taperedMomentProxy
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hs_ne]
  · have hprod : 0 ≤ 2 * C₀ * T := by positivity
    nlinarith
  · have hprod : 0 ≤ 2 * C₀ * (p : ℝ) := by positivity
    nlinarith

/-- Non-adaptive worst-node cutoff comparison:
1. Without exponential decay `exp(-α x)`, the cutoff ratio `(R_α / q) ^ q` requires
   `2 * R_α ≤ q` to contract below `(1 / 2) ^ q` (and is `≥ 1` whenever `1 ≤ q ≤ R_α`).
2. With the strip-exponential decay `exp(-α x)`, `stripExponentialEnvelope α R_α q` is
   bounded by `((q / (α e)) ^ q)` for all `q : ℕ`, regardless of how large `R_α = c₀ b / α` is. -/
theorem non_adaptive_cutoff_vs_strip_exponential (c₀ α : ℝ) (b q : ℕ)
    (hc₀ : 0 ≤ c₀) (hα : 0 < α) :
    let R_α := stripTruncationRadius c₀ α b
    (1 ≤ q → (q : ℝ) ≤ R_α → 1 ≤ nonAdaptiveCutoffRatio R_α q) ∧
    (2 * R_α ≤ (q : ℝ) → nonAdaptiveCutoffRatio R_α q ≤ (1 / 2 : ℝ) ^ q) ∧
    stripExponentialEnvelope α R_α q ≤ ((q : ℝ) / (α * Real.exp 1)) ^ q := by
  dsimp only
  let R_α := stripTruncationRadius c₀ α b
  have hR_nonneg : 0 ≤ R_α := by
    unfold R_α stripTruncationRadius
    positivity
  refine ⟨?_, ?_, stripExponentialEnvelope_le_peak_bound α R_α q hα hR_nonneg⟩
  · intro hq hqR
    unfold nonAdaptiveCutoffRatio
    have hq_pos : 0 < (q : ℝ) := by positivity
    have h1 : 1 ≤ R_α / (q : ℝ) := (one_le_div hq_pos).mpr hqR
    exact one_le_pow₀ h1
  · intro h2R
    unfold nonAdaptiveCutoffRatio
    by_cases hq0 : q = 0
    · subst hq0
      simp
    · have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      have hle : R_α / (q : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hq_pos]
        linarith
      exact pow_le_pow_left₀ (by positivity) hle q

/-! ## Section 3: Bounded Single-Qubit Pauli Direct Comparator (`prop:bounded-pauli-direct`) -/

/-- For a bounded generator `‖A(s)‖ ≤ B`, the direct product-formula step-error proxy
satisfies `boundedPauliDirectStepError B T r q ≤ (1 / 2) ^ q` whenever `4 B T ≤ q r`. -/
theorem bounded_pauli_direct_step_contraction (B T : ℝ) (r q : ℕ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hbudget : 4 * B * T ≤ (q : ℝ) * (r : ℝ)) :
    boundedPauliDirectStepError B T r q ≤ (1 / 2 : ℝ) ^ q := by
  unfold boundedPauliDirectStepError
  have hqr_pos : 0 < (q : ℝ) * (r : ℝ) := by positivity
  have hle : (2 * B * T) / ((q : ℝ) * (r : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hqr_pos]
    linarith
  exact pow_le_pow_left₀ (by positivity) hle q

/-- Single-step (`r = 1`) direct product-formula contraction once `4 B T ≤ q`. -/
theorem bounded_pauli_direct_unit_depth (B T : ℝ) (q : ℕ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hq : 1 ≤ q) (hbudget : 4 * B * T ≤ (q : ℝ)) :
    boundedPauliDirectStepError B T 1 q ≤ (1 / 2 : ℝ) ^ q := by
  apply bounded_pauli_direct_step_contraction B T 1 q hB hT (le_refl 1) hq
  simpa using hbudget

/-- Quantitative block-encoding, trace-norm, and postselection amplitude bounds from the
proof of Proposition `prop:bounded-pauli-direct` (`moment_comparison.tex`, lines 265–302):
for `0 < ε ≤ 1`, `δ = ε / 4096`, and `0 < S ≤ 4`,
- `e = directPauliBlockError δ S ε < ε / 128`,
- `directPauliTraceErrorBound e < ε`,
- `1 / 64 < directPauliAmplitudeLowerBound e S`. -/
theorem direct_pauli_block_budget_bounds (ε S : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hS0 : 0 < S) (hS4 : S ≤ 4) :
    let δ := ε / 4096
    let e := directPauliBlockError δ S ε
    e < ε / 128 ∧
    directPauliTraceErrorBound e < ε ∧
    (1 / 64 : ℝ) < directPauliAmplitudeLowerBound e S := by
  dsimp only
  unfold directPauliBlockError directPauliTraceErrorBound directPauliAmplitudeLowerBound
  have he : 2 * (ε / 4096) + S * ε / (2 : ℝ) ^ (16 : ℕ) < ε / 128 := by
    have hSε : S * ε ≤ 4 * ε := mul_le_mul_of_nonneg_right hS4 hε.le
    norm_num
    linarith
  have htrace : 4 * (2 * (ε / 4096) + S * ε / (2 : ℝ) ^ (16 : ℕ)) / (1 / 8) < ε := by
    linarith
  have hamp : (1 / 64 : ℝ) < (1 / 8 - (2 * (ε / 4096) + S * ε / (2 : ℝ) ^ (16 : ℕ))) / S := by
    rw [lt_div_iff₀ hS0]
    linarith
  exact ⟨he, htrace, hamp⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
