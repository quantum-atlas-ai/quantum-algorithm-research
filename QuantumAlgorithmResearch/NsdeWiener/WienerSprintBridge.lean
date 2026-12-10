module

public import QuantumAlgorithmResearch.NsdeWiener.StrongOutputQueryObstruction
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Dual-axis continuous bridge: stability, balance separation and density gap

The two-axis path-forced hard pair is the four-dimensional system
`x₁' = (-1-y)x₁`, `x₂' = (-1-y)x₂`, `y' = -y + x₁² + x₂² + W_t`, `z' = -z`.
Its linear part is `-I`, its quadratic part conserves the radial energy, and
the forcing is the rank-one column `e_y`. This file verifies the energy
promises, separates the pair from the balanced-translation positive regime,
turns the bridge good-event mass into a normalized-axis density gap, and
converts that gap into an exponential preparation-query obstruction.

The continuous Wiener measure, the Brownian-bridge small-ball probability,
the Volterra identity for the actual ODE solution and the finite-grid coupling
are hypotheses of the corresponding theorems; they are not proved here.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators
open Qatlib.Concepts.QueryComplexity.PrepQueries
open MeasureTheory

/-! ### Stability and moment promises of the two-axis pair -/

/-- The radial energy identity for the two-axis pair. The linear part is
`-I`, the quadratic part conserves energy, and the forcing enters only the
feedback coordinate `y`. -/
public theorem two_axis_energy_identity (x1 x2 y z w : ℝ) :
    x1 * ((-1 - y) * x1) + x2 * ((-1 - y) * x2) +
      y * (-y + x1 ^ 2 + x2 ^ 2 + w) + z * (-z) =
    -(x1 ^ 2 + x2 ^ 2 + y ^ 2 + z ^ 2) + y * w := by
  ring

/-- Twice the radial drift is bounded by `-H + W²`. This is the stability
promise used for non-explosion and for the uniform energy cap on a bounded
forcing event. -/
public theorem two_axis_energy_dissipation (x1 x2 y z w : ℝ) :
    2 * (x1 * ((-1 - y) * x1) + x2 * ((-1 - y) * x2) +
      y * (-y + x1 ^ 2 + x2 ^ 2 + w) + z * (-z)) ≤
    -(x1 ^ 2 + x2 ^ 2 + y ^ 2 + z ^ 2) + w ^ 2 := by
  nlinarith [sq_nonneg (y - w), sq_nonneg x1, sq_nonneg x2, sq_nonneg z]

/-- The quadratic part of the two-axis pair conserves the radial energy. -/
public theorem two_axis_quadratic_energy (x1 x2 y z : ℝ) :
    x1 * (-(y * x1)) + x2 * (-(y * x2)) + y * (x1 ^ 2 + x2 ^ 2) + z * 0 = 0 := by
  ring

/-- The linear part is strictly dissipative with rate one:
`⟨X, LX⟩ = -‖X‖²`. -/
public theorem two_axis_linear_energy (x1 x2 y z : ℝ) :
    x1 * (-x1) + x2 * (-x2) + y * (-y) + z * (-z) =
    -(x1 ^ 2 + x2 ^ 2 + y ^ 2 + z ^ 2) := by
  ring

/-! ### Exact separation from the balanced-translation certificate -/

/-- For the two-axis data the balance equation `LG = -Σ` forces `G = Σ = e_y`.
The pairing of this balance direction with a quadratic output at the active
axis is the squared active amplitude, so the orthogonality certificate fails
whenever the active coordinate is nonzero. -/
public theorem two_axis_balance_orthogonality_defect (x1 x2 y _z : ℝ) :
    (0 : ℝ) * (-(y * x1)) + 0 * (-(y * x2)) + 1 * (x1 ^ 2 + x2 ^ 2) + 0 * 0 =
    x1 ^ 2 + x2 ^ 2 := by
  ring

/-- There is no choice of the balance direction making it orthogonal to all
quadratic outputs: at the active axis the pairing is one. -/
public theorem two_axis_balance_orthogonality_fails :
    ¬ ∀ x1 x2 y _z : ℝ,
      (0 : ℝ) * (-(y * x1)) + 0 * (-(y * x2)) + 1 * (x1 ^ 2 + x2 ^ 2) + 0 * 0 = 0 := by
  intro h
  have h1 := h 1 0 0 0
  norm_num at h1

/-- The smallness half of the balanced-translation certificate also fails:
`4β²‖G‖_F² ≤ a³` would read `4β² ≤ 1` for `G = e_y`, `a = 1`, while the
quadratic norm satisfies `β ≥ 1` already at `Q(e₁,e₁) = e_y`. -/
public theorem two_axis_balance_smallness_fails (beta : ℝ) (hbeta : 1 ≤ beta) :
    ¬ 4 * beta ^ 2 * ((0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 + 0 ^ 2) ≤ (1 : ℝ) ^ 3 := by
  intro h
  have h1 : (1 : ℝ) ^ 2 ≤ beta ^ 2 := pow_le_pow_left₀ (by norm_num) hbeta 2
  norm_num at h
  linarith

/-! ### Terminal amplitude floor on the bridge good event -/

/-- On an event where the reference exponent peaks at the terminal time and
the initial amplitude is calibrated to `√T`, the Volterra identity gives a
terminal amplitude of order `T^{1/2}` even after the feedback loss `D(T)`.
The loss is measured in the exponent, so a bound `D(T) ≤ K` yields
`T e^{-2K} ≤ x(T)²`. -/
public theorem two_axis_terminal_amplitude_floor
    (x S D : ℝ → ℝ) (T eta K : ℝ) (hT : 0 ≤ T)
    (hScale : Real.sqrt T ≤ eta * Real.exp (S T))
    (hVolterra : ∀ t ∈ Set.Icc 0 T, |x t| = eta * Real.exp (S t - D t))
    (hD : D T ≤ K) :
    T * Real.exp (-(2 * K)) ≤ (x T) ^ 2 := by
  have hT' : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hx : |x T| = eta * Real.exp (S T - D T) := hVolterra T hT'
  have heta : 0 ≤ eta * Real.exp (S T) := by
    have hs : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
    linarith only [hScale, hs]
  have hlo : Real.sqrt T * Real.exp (-K) ≤ |x T| := by
    calc
      Real.sqrt T * Real.exp (-K) ≤ (eta * Real.exp (S T)) * Real.exp (-K) :=
        mul_le_mul_of_nonneg_right hScale (Real.exp_pos _).le
      _ ≤ (eta * Real.exp (S T)) * Real.exp (-D T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hD)) heta
      _ = eta * Real.exp (S T - D T) := by
        rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
      _ = |x T| := hx.symm
  have hsq : (Real.sqrt T * Real.exp (-K)) ^ 2 ≤ (x T) ^ 2 := by
    calc
      _ ≤ |x T| ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg T) (Real.exp_pos _).le) hlo 2
      _ = (x T) ^ 2 := sq_abs _
  calc
    _ = (Real.sqrt T * Real.exp (-K)) ^ 2 := by
      have he : Real.exp (-K) ^ 2 = Real.exp (-(2 * K)) := by
        rw [pow_two, ← Real.exp_add, ← two_mul, mul_neg]
      rw [mul_pow, Real.sq_sqrt hT, he]
    _ ≤ (x T) ^ 2 := hsq

/-! ### Volterra tail bound on the bridge good event -/

/-- The deterministic Volterra tail estimate. If the reference exponent is
at least `T^{3/2}/16` below its terminal value before `3T/4`, and decays
with slope at least `√T/8` afterwards, then the weighted feedback integral
is at most `17/T` for `T ≥ 1024`. -/
public theorem volterra_tail_bound
    (S : ℝ → ℝ) (T : ℝ) (hT : 1024 ≤ T) (hS : Continuous S)
    (hEarly : ∀ t ∈ Set.Icc 0 (3 * T / 4), S t - S T ≤ -(T ^ (3 / 2 : ℝ)) / 16)
    (hLate : ∀ t ∈ Set.Icc (3 * T / 4) T, S t - S T ≤ -(Real.sqrt T / 8) * (T - t)) :
    (∫ t in 0..T, (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) ≤ 17 / T := by
  have hT0 : 0 < T := by linarith only [hT]
  have hIntCont : Continuous (fun t : ℝ =>
      (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) :=
    by fun_prop
  have hSplit : (∫ t in 0..T, (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) =
      (∫ t in 0..3 * T / 4, (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) +
      (∫ t in 3 * T / 4..T, (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hIntCont.intervalIntegrable _ _) (hIntCont.intervalIntegrable _ _)]
  have hEarlyInt : (∫ t in 0..3 * T / 4, (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) ≤
      1 / T := by
    calc
      _ ≤ ∫ t in 0..3 * T / 4, T * Real.exp (-(T ^ (3 / 2 : ℝ) / 8)) := by
        apply intervalIntegral.integral_mono_on
          (by linarith) (hIntCont.intervalIntegrable _ _) intervalIntegrable_const
        intro t ht
        have h1 : 1 - Real.exp (-(T - t)) ≤ T - t := by
          have := Real.one_sub_le_exp_neg (T - t)
          linarith
        have h1' : T - t ≤ T := sub_le_self _ ht.1
        have h2 : 2 * (S t - S T) ≤ -(T ^ (3 / 2 : ℝ) / 8) := by
          have := hEarly t ht
          linarith
        exact mul_le_mul (h1.trans h1') (Real.exp_le_exp.mpr h2)
          (Real.exp_pos _).le hT0.le
      _ = (3 * T / 4) * (T * Real.exp (-(T ^ (3 / 2 : ℝ) / 8))) := by
        rw [intervalIntegral.integral_const]; ring
      _ ≤ 1 / T := by
        apply (le_div_iff₀ hT0).2
        have hExpBig : T ^ 3 ≤ Real.exp (T ^ (3 / 2 : ℝ) / 8) := by
          have hlogT : Real.log T ≤ T := by
            have := Real.log_le_sub_one_of_pos hT0
            linarith
          have hsT : 32 ≤ Real.sqrt T :=
            (Real.le_sqrt (by norm_num) hT0.le).2 (by norm_num; exact hT)
          have hrpow : T ^ (3 / 2 : ℝ) = T * Real.sqrt T := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hT0,
              Real.rpow_one, ← Real.sqrt_eq_rpow]
          have h2 : 4 * T ≤ T ^ (3 / 2 : ℝ) / 8 := by
            calc
              4 * T = (32 * T) / 8 := by ring
              _ ≤ (T * Real.sqrt T) / 8 := by
                exact div_le_div_of_nonneg_right
                  (by simpa only [mul_comm 32 T] using
                    mul_le_mul_of_nonneg_left hsT hT0.le) (by norm_num)
              _ = T ^ (3 / 2 : ℝ) / 8 := by rw [hrpow]
          have h4 : 3 * Real.log T ≤ T ^ (3 / 2 : ℝ) / 8 := by linarith [hlogT, h2]
          calc
            T ^ 3 = Real.exp (Real.log T * 3) := by
              rw [Real.exp_mul, Real.exp_log hT0]
              norm_num
            _ ≤ Real.exp (T ^ (3 / 2 : ℝ) / 8) := Real.exp_le_exp.mpr (by
              simpa only [mul_comm (3 : ℝ) (Real.log T)] using h4)
        have hProd : T ^ 3 * Real.exp (-(T ^ (3 / 2 : ℝ) / 8)) ≤ 1 := by
          have he : 0 < Real.exp (T ^ (3 / 2 : ℝ) / 8) := Real.exp_pos _
          have h3 : T ^ 3 / Real.exp (T ^ (3 / 2 : ℝ) / 8) ≤ 1 := (div_le_one he).2 hExpBig
          rwa [div_eq_mul_inv, ← Real.exp_neg] at h3
        have hEq : (3 * T / 4) * (T * Real.exp (-(T ^ (3 / 2 : ℝ) / 8))) * T =
            (3 / 4 : ℝ) * (T ^ 3 * Real.exp (-(T ^ (3 / 2 : ℝ) / 8))) := by ring
        rw [hEq]
        nlinarith [hProd]
  have hLateInt : (∫ t in 3 * T / 4..T, (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) ≤
      16 / T := by
    calc
      _ ≤ ∫ t in 3 * T / 4..T, (T - t) * Real.exp (-(Real.sqrt T / 4) * (T - t)) := by
        have hC : Continuous (fun t : ℝ => (T - t) *
            Real.exp (-(Real.sqrt T / 4) * (T - t))) := by fun_prop
        apply intervalIntegral.integral_mono_on
          (by linarith) (hIntCont.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
        intro t ht
        have h1 : 1 - Real.exp (-(T - t)) ≤ T - t := by
          have := Real.one_sub_le_exp_neg (T - t)
          linarith
        have h2 : 2 * (S t - S T) ≤ -(Real.sqrt T / 4) * (T - t) := by
          have := hLate t ht
          nlinarith
        exact mul_le_mul h1 (Real.exp_le_exp.mpr h2)
          (Real.exp_pos _).le (sub_nonneg.mpr ht.2)
      _ = ∫ u in 0..T / 4, u * Real.exp (-(Real.sqrt T / 4) * u) := by
        let g (u : ℝ) := u * Real.exp (-(Real.sqrt T / 4) * u)
        change (∫ t in 3 * T / 4..T, g (T - t)) = ∫ u in 0..T / 4, g u
        rw [intervalIntegral.integral_comp_sub_left]
        congr 1 <;> ring
      _ ≤ 16 / T := by
        have ha : (Real.sqrt T / 4) ≠ 0 := ne_of_gt (by positivity)
        have hDeriv : ∀ u ∈ Set.uIcc 0 (T / 4), HasDerivAt
            (fun u => -(u / (Real.sqrt T / 4) + 1 / (Real.sqrt T / 4) ^ 2) *
              Real.exp (-(Real.sqrt T / 4) * u))
            (u * Real.exp (-(Real.sqrt T / 4) * u)) u := by
          intro u _
          have h1 : HasDerivAt (fun u : ℝ => u / (Real.sqrt T / 4) + 1 / (Real.sqrt T / 4) ^ 2)
              (1 / (Real.sqrt T / 4)) u := by
            simpa only [id_eq] using ((hasDerivAt_id u).div_const (Real.sqrt T / 4)).add_const
              (1 / (Real.sqrt T / 4) ^ 2)
          have h2 : HasDerivAt (fun u : ℝ => -(Real.sqrt T / 4) * u)
              (-(Real.sqrt T / 4)) u := by
            simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (-(Real.sqrt T / 4))
          have h3 : HasDerivAt (fun u : ℝ => Real.exp (-(Real.sqrt T / 4) * u))
              (-(Real.sqrt T / 4) * Real.exp (-(Real.sqrt T / 4) * u)) u := by
            simpa only [mul_comm] using h2.exp
          have h4 := h1.neg.mul h3
          convert h4 using 1
          dsimp
          field_simp [ha, (Real.sqrt_pos.2 hT0).ne']
          ; ring
        have hCont : Continuous (fun u : ℝ => u * Real.exp (-(Real.sqrt T / 4) * u)) := by
          fun_prop
        have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
          (hCont.intervalIntegrable _ _)
        have hFneg : -((T / 4) / (Real.sqrt T / 4) + 1 / (Real.sqrt T / 4) ^ 2) *
            Real.exp (-(Real.sqrt T / 4) * (T / 4)) ≤ 0 := by
          have h0 : 0 ≤ (T / 4) / (Real.sqrt T / 4) + 1 / (Real.sqrt T / 4) ^ 2 := by
            positivity
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (Real.exp_pos _).le
        have ha2 : (Real.sqrt T / 4) ^ 2 = T / 16 := by
          rw [div_pow, Real.sq_sqrt hT0.le]
          norm_num
        have hDiv : (1 : ℝ) / (T / 16) = 16 / T := by field_simp
        rw [hInt]
        simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
        rw [ha2, hDiv] at hFneg ⊢
        linarith [hFneg]
  rw [hSplit]
  have hsum : 1 / T + 16 / T = 17 / T := by ring
  exact (add_le_add hEarlyInt hLateInt).trans_eq hsum

/-- On the bridge good event the quadratic feedback loss is bounded by a
constant: `∫ (1-e^{-(T-t)}) x(t)^2 dt ≤ 17 e²` whenever the amplitude is
calibrated by `eta e^{S(T)} ≤ e√T` and the tail integral is at most `17/T`. -/
public theorem volterra_loss_bound
    (x S D : ℝ → ℝ) (T eta : ℝ) (hT : 0 < T)
    (hD : ∀ t, 0 ≤ D t) (hx : Continuous x) (hS : Continuous S)
    (hScale : eta * Real.exp (S T) ≤ Real.exp 1 * Real.sqrt T)
    (hVolterra : ∀ t ∈ Set.Icc 0 T, |x t| = eta * Real.exp (S t - D t))
    (hJ : (∫ t in 0..T, (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) ≤ 17 / T) :
    (∫ t in 0..T, (1 - Real.exp (-(T - t))) * (x t) ^ 2) ≤ 17 * (Real.exp 1) ^ 2 := by
  have hIntCont : Continuous (fun t : ℝ =>
      (1 - Real.exp (-(T - t))) * (x t) ^ 2) := by fun_prop
  have hIntCont2 : Continuous (fun t : ℝ =>
      (Real.exp 1) ^ 2 * T *
        ((1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T)))) := by fun_prop
  calc
    _ ≤ ∫ t in 0..T, (Real.exp 1) ^ 2 * T *
        ((1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) := by
      apply intervalIntegral.integral_mono_on
        hT.le (hIntCont.intervalIntegrable _ _) (hIntCont2.intervalIntegrable _ _)
      intro t ht
      have hExpD : Real.exp (-D t) ≤ 1 := by
        apply (Real.exp_le_one_iff).2
        linarith [hD t]
      have hEq : eta * Real.exp (S t - D t) =
          (eta * Real.exp (S T)) * Real.exp (S t - S T) * Real.exp (-D t) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring
      have hBound : eta * Real.exp (S t - D t) ≤
          Real.exp 1 * Real.sqrt T * Real.exp (S t - S T) := by
        calc
          eta * Real.exp (S t - D t) =
              (eta * Real.exp (S T)) * Real.exp (S t - S T) * Real.exp (-D t) := hEq
          _ ≤ (Real.exp 1 * Real.sqrt T) * Real.exp (S t - S T) * 1 := by
            have h4 : 0 ≤ Real.exp (S t - S T) := (Real.exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_right hScale h4) hExpD
              (by positivity) (by positivity)
          _ = Real.exp 1 * Real.sqrt T * Real.exp (S t - S T) := mul_one _
      have hx2 : (x t) ^ 2 ≤ (Real.exp 1) ^ 2 * T * Real.exp (2 * (S t - S T)) := by
        have h1 : |x t| = eta * Real.exp (S t - D t) := hVolterra t ht
        have h2 : |x t| ≤ Real.exp 1 * Real.sqrt T * Real.exp (S t - S T) := by
          rw [h1]; exact hBound
        calc
          (x t) ^ 2 = |x t| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.exp 1 * Real.sqrt T * Real.exp (S t - S T)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = (Real.exp 1) ^ 2 * T * Real.exp (2 * (S t - S T)) := by
            have he : Real.exp (S t - S T) ^ 2 = Real.exp (2 * (S t - S T)) := by
              rw [pow_two, ← Real.exp_add, ← two_mul]
            rw [mul_pow, mul_pow, Real.sq_sqrt hT.le, he]
      have h1 : 0 ≤ 1 - Real.exp (-(T - t)) := by
        have : Real.exp (-(T - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.2])
        linarith
      calc
        _ ≤ (1 - Real.exp (-(T - t))) * ((Real.exp 1) ^ 2 * T * Real.exp (2 * (S t - S T))) :=
          mul_le_mul_of_nonneg_left hx2 h1
        _ = _ := by ring
    _ = (Real.exp 1) ^ 2 * T *
        (∫ t in 0..T, (1 - Real.exp (-(T - t))) * Real.exp (2 * (S t - S T))) := by
      rw [← intervalIntegral.integral_const_mul]
    _ ≤ (Real.exp 1) ^ 2 * T * (17 / T) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = 17 * (Real.exp 1) ^ 2 := by
      field_simp

/-! ### Gaussian density and the bridge good-event mass -/

/-- The standard normal density is bounded below by `φ(2) = e^{-2}/√(2π)`
on the interval `[-2,0]`. -/
public theorem gaussian_density_floor (x : ℝ) (hx : |x| ≤ 2) :
    Real.exp (-2) / Real.sqrt (2 * Real.pi) ≤
      ProbabilityTheory.gaussianPDFReal 0 1 x := by
  have hsq : x ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rwa [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hExp : Real.exp (-2) ≤ Real.exp (-(x ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr
    linarith [hsq]
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  calc
    Real.exp (-2) / Real.sqrt (2 * Real.pi) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by rw [div_eq_inv_mul]
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)

/-- The standard Gaussian law assigns each interval in `[-2, 0]` at least
its width times the common density floor. -/
public theorem gaussian_window_mass_floor (a b : ℝ) (ha : -2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 0) :
    ENNReal.ofReal ((b - a) * (Real.exp (-2) / Real.sqrt (2 * Real.pi))) ≤
      ProbabilityTheory.gaussianReal 0 1 (Set.Ioc a b) := by
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral _ one_ne_zero,
    ← intervalIntegral.integral_of_le hab]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∫ _ in a..b, Real.exp (-2) / Real.sqrt (2 * Real.pi) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable
      intro x hx
      apply gaussian_density_floor
      exact abs_le.mpr ⟨ha.trans hx.1, hx.2.trans (hb.trans (by norm_num))⟩

/-- If the terminal exponent gain `A` is at most `T^{3/2}/2`, the Gaussian
interval that pins `S(T)` to a unit band has width at least `2 T^{-3/2}`. -/
public theorem bridge_interval_width (A T : ℝ) (hA : 0 < A) (hT : 0 < T)
    (hA2 : A ≤ T ^ (3 / 2 : ℝ) / 2) :
    2 * T ^ (-(3 / 2 : ℝ)) ≤ 1 / A := by
  rw [Real.rpow_neg hT.le, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hT _) hA).2
  linarith

/-- Under the independent bridge and endpoint product law, a measurable
family of endpoint intervals retains the bridge probability times the
uniform Gaussian mass. The bridge's law and small-ball event are inputs. -/
public theorem gaussian_bridge_product_mass {B : Type*} [MeasurableSpace B]
    (μ : Measure B) (good : Set B) (lo hi : B → ℝ) (width : ℝ)
    (hGood : MeasurableSet good)
    (hEvent : MeasurableSet {z : B × ℝ | z.1 ∈ good ∧ z.2 ∈ Set.Ioc (lo z.1) (hi z.1)})
    (hWindow : ∀ b ∈ good, -2 ≤ lo b ∧ lo b ≤ hi b ∧ hi b ≤ 0 ∧ width ≤ hi b - lo b) :
    μ good * ENNReal.ofReal (width * (Real.exp (-2) / Real.sqrt (2 * Real.pi))) ≤
      (μ.prod (ProbabilityTheory.gaussianReal 0 1))
        {z : B × ℝ | z.1 ∈ good ∧ z.2 ∈ Set.Ioc (lo z.1) (hi z.1)} := by
  rw [Measure.prod_apply hEvent]
  let c := ENNReal.ofReal (width * (Real.exp (-2) / Real.sqrt (2 * Real.pi)))
  calc
    μ good * c = ∫⁻ b, good.indicator (fun _ => c) b ∂μ := by
      rw [lintegral_indicator_const hGood, mul_comm]
    _ ≤ _ := by
      apply lintegral_mono
      intro b
      by_cases hb : b ∈ good
      · have hSlice : (Prod.mk b) ⁻¹'
            {z : B × ℝ | z.1 ∈ good ∧ z.2 ∈ Set.Ioc (lo z.1) (hi z.1)} =
            Set.Ioc (lo b) (hi b) := by
          ext y
          simp [hb]
        rw [Set.indicator_of_mem hb]
        dsimp only
        rw [hSlice]
        obtain ⟨hLo, hOrd, hHi, hw⟩ := hWindow b hb
        exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw (by positivity))).trans
          (gaussian_window_mass_floor _ _ hLo hOrd hHi)
      · simp [Set.indicator_of_notMem hb]

/-- Combining the bridge small-ball probability `p_ρ` with the Gaussian
interval width gives good-event mass at least `2 p_ρ φ(2) T^{-3/2}`. -/
public theorem bridge_event_mass_lower
    (pRho T mass a b : ℝ) (hpRho : 0 < pRho)
    (hInterval : 2 * T ^ (-(3 / 2 : ℝ)) ≤ b - a)
    (hGauss : pRho * ((b - a) * (Real.exp (-2) / Real.sqrt (2 * Real.pi))) ≤ mass) :
    2 * pRho * (Real.exp (-2) / Real.sqrt (2 * Real.pi)) * T ^ (-(3 / 2 : ℝ)) ≤ mass := by
  calc
    2 * pRho * (Real.exp (-2) / Real.sqrt (2 * Real.pi)) * T ^ (-(3 / 2 : ℝ)) =
        pRho * ((2 * T ^ (-(3 / 2 : ℝ))) * (Real.exp (-2) / Real.sqrt (2 * Real.pi))) := by
      ring
    _ ≤ pRho * ((b - a) * (Real.exp (-2) / Real.sqrt (2 * Real.pi))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hInterval (by positivity)) hpRho.le
    _ ≤ mass := hGauss

/-! ### Density-gap transfer and the adaptive directional-query obstruction -/

/-- Integrating the normalized axis population under the original continuous path
law retains the event mass. The denominator is the path's own terminal energy. -/
public theorem continuous_axis_population_lower {B : Type*} [MeasurableSpace B]
    (μ : Measure B) [IsFiniteMeasure μ] (good : Set B) (x H : B → ℝ)
    (floor cap : ℝ) (hGood : MeasurableSet good) (hFloor : 0 ≤ floor)
    (hH : ∀ b, 0 < H b)
    (hOn : ∀ b ∈ good, floor ≤ x b ^ 2 ∧ H b ≤ cap)
    (hIntegrable : Integrable (fun b => x b ^ 2 / H b) μ) :
    μ.real good * (floor / cap) ≤ ∫ b, x b ^ 2 / H b ∂μ := by
  calc
    _ = ∫ b, good.indicator (fun _ => floor / cap) b ∂μ := by
      rw [integral_indicator_const _ hGood, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono ((integrable_const _).indicator hGood) hIntegrable
      intro b
      by_cases hb : b ∈ good
      · rw [Set.indicator_of_mem hb]
        obtain ⟨hx, hCap'⟩ := hOn b hb
        exact (div_le_div_of_nonneg_left hFloor (hH b) hCap').trans
          (div_le_div_of_nonneg_right hx (hH b).le)
      · rw [Set.indicator_of_notMem hb]
        exact div_nonneg (sq_nonneg _) (hH b).le

/-- The normalized active-axis population gap. The bridge mass
`cB T^{-3/2}`, the terminal amplitude floor `T e^{-2K}` and the energy cap
`4T` give the density gap `(cB e^{-2K}/4) T^{-3/2}`. -/
public theorem dual_axis_density_gap
    {I : Type*} [Fintype I] [DecidableEq I]
    (p x H : I → ℝ) (good : Finset I) (cB T K : ℝ)
    (hT : 0 < T) (hcB : 0 < cB)
    (hp : ∀ i, 0 ≤ p i) (hH : ∀ i, 0 < H i)
    (hMass : cB * T ^ (-(3 / 2 : ℝ)) ≤ ∑ i, if i ∈ good then p i else 0)
    (hFloor : ∀ i ∈ good, T * Real.exp (-2 * K) ≤ x i ^ 2)
    (hCap : ∀ i ∈ good, H i ≤ 4 * T) :
    (cB * Real.exp (-2 * K) / 4) * T ^ (-(3 / 2 : ℝ)) ≤
      ∑ i, p i * (x i ^ 2 / H i) := by
  have hFloor0 : 0 ≤ T * Real.exp (-2 * K) :=
    mul_nonneg hT.le (Real.exp_pos _).le
  have hCap0 : 0 < 4 * T := by positivity
  have h := normalized_axis_population_lower p x H good
    (cB * T ^ (-(3 / 2 : ℝ))) (T * Real.exp (-2 * K)) (4 * T)
    hp hH hFloor0 hCap0 hMass (fun i hi => ⟨hFloor i hi, hCap i hi⟩)
  calc
    (cB * Real.exp (-2 * K) / 4) * T ^ (-(3 / 2 : ℝ)) =
        cB * T ^ (-(3 / 2 : ℝ)) * ((T * Real.exp (-2 * K)) / (4 * T)) := by
      field_simp
    _ ≤ _ := h

/-- The error budget of a successful-axis measurement turns the density gap
into the strict `born` separation consumed by the query-replacement bound:
if the output error is at most one eighth of the success-scaled gap, then
`√(p_* (Δ - ε)) ≤ 4 q η`. -/
public theorem dual_axis_query_obstruction
    {J : Type*} [Fintype J] [DecidableEq J]
    (U Q R : ℕ → EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J)
    (hU : ∀ i z, ‖U i z‖ = ‖z‖) (hQ : ∀ i z, ‖Q i z‖ = ‖z‖)
    (hR : ∀ i z, ‖R i z‖ = ‖z‖)
    (eta Delta pstar eps : ℝ)
    (hDelta : 0 ≤ Delta) (hpstar : 0 ≤ pstar) (hpstar1 : pstar ≤ 1)
    (hBudget : eps ≤ pstar * Delta / 8)
    (hGap : ∀ i, ‖Q i - R i‖ ≤ 2 * eta)
    (q : ℕ) (z : EuclideanSpace ℂ J) (hz : ‖z‖ = 1)
    (event : Finset J)
    (hPop : pstar * (Delta - eps) ≤ born event (queryRun U Q q z))
    (hEmpty : born event (queryRun U R q z) ≤ eps) :
    Real.sqrt (pstar * (Delta - eps)) ≤ 4 * (q : ℝ) * eta := by
  have hp1 : pstar * Delta ≤ Delta := by
    calc
      pstar * Delta ≤ 1 * Delta := mul_le_mul_of_nonneg_right hpstar1 hDelta
      _ = Delta := one_mul _
  have hDeltaEps : (7 / 8 : ℝ) * Delta ≤ Delta - eps := by
    have h1 : pstar * Delta / 8 ≤ Delta / 8 :=
      div_le_div_of_nonneg_right hp1 (by norm_num)
    linarith
  have hs : 0 ≤ pstar * (Delta - eps) :=
    mul_nonneg hpstar (sub_nonneg.mpr (by linarith))
  have hQuarter : eps ≤ pstar * (Delta - eps) / 4 := by
    calc
      eps ≤ pstar * Delta / 8 := hBudget
      _ = (4 / 32 : ℝ) * (pstar * Delta) := by ring
      _ ≤ (7 / 32 : ℝ) * (pstar * Delta) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hpstar hDelta)
      _ = pstar * ((7 / 8 : ℝ) * Delta) / 4 := by ring
      _ ≤ pstar * (Delta - eps) / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDeltaEps hpstar)
          (by norm_num)
  exact rare_projection_query_lower U Q R hU hQ hR eta hGap q z hz event
    (pstar * (Delta - eps)) hs hPop (hEmpty.trans hQuarter)

/-- Squared form of the exponential obstruction. With the bridge preparation
radius `eta = √T e^{T-A}`, terminal gain `A - T ≥ (7/32)T^{3/2}`, and the
density-gap query bound, the squared query count satisfies
`p_* (cB e^{-2K}/4) T^{-5/2} e^{(7/16)T^{3/2}} ≤ 16 q²`. -/
public theorem dual_axis_exponential_query_squared
    (T A pstar cB K q eta : ℝ)
    (hT : 0 < T)
    (hC : 0 ≤ pstar * (cB * Real.exp (-2 * K) / 4))
    (hBound : Real.sqrt (pstar *
      ((cB * Real.exp (-2 * K) / 4) * T ^ (-(3 / 2 : ℝ)))) ≤ 4 * q * eta)
    (heta : eta = Real.sqrt T * Real.exp (T - A))
    (hAexp : (7 / 32 : ℝ) * T ^ (3 / 2 : ℝ) ≤ A - T) :
    pstar * (cB * Real.exp (-2 * K) / 4) * T ^ (-(5 / 2 : ℝ)) *
        Real.exp (2 * ((7 / 32 : ℝ) * T ^ (3 / 2 : ℝ))) ≤ 16 * q ^ 2 := by
  have hBoundSq : pstar *
      ((cB * Real.exp (-2 * K) / 4) * T ^ (-(3 / 2 : ℝ))) ≤ (4 * q * eta) ^ 2 := by
    have h1 : (Real.sqrt (pstar *
        ((cB * Real.exp (-2 * K) / 4) * T ^ (-(3 / 2 : ℝ))))) ^ 2 ≤ (4 * q * eta) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hBound 2
    have hn : 0 ≤ pstar * ((cB * Real.exp (-2 * K) / 4) * T ^ (-(3 / 2 : ℝ))) := by
      rw [← mul_assoc]
      exact mul_nonneg hC (Real.rpow_nonneg hT.le _)
    rw [Real.sq_sqrt hn] at h1
    exact h1
  have heta2 : (4 * q * eta) ^ 2 = 16 * q ^ 2 * (T * Real.exp (2 * (T - A))) := by
    rw [heta, pow_two]
    have h1 : (Real.sqrt T) ^ 2 = T := Real.sq_sqrt hT.le
    have h2 : (Real.exp (T - A)) ^ 2 = Real.exp (2 * (T - A)) := by
      rw [pow_two, ← Real.exp_add]; ring
    calc
      (4 * q * (Real.sqrt T * Real.exp (T - A))) *
          (4 * q * (Real.sqrt T * Real.exp (T - A))) =
          16 * q ^ 2 * ((Real.sqrt T) ^ 2 * (Real.exp (T - A)) ^ 2) := by ring
      _ = _ := by rw [h1, h2]
  have hexp : Real.exp (2 * ((7 / 32 : ℝ) * T ^ (3 / 2 : ℝ))) ≤ Real.exp (2 * (A - T)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAexp (by norm_num))
  have hrpow : T ^ (-(5 / 2 : ℝ)) = T ^ (-(3 / 2 : ℝ)) / T := by
    rw [show (-(5 / 2 : ℝ)) = -(3 / 2 : ℝ) - 1 by ring, Real.rpow_sub hT,
      Real.rpow_one]
  calc
    pstar * (cB * Real.exp (-2 * K) / 4) * T ^ (-(5 / 2 : ℝ)) *
        Real.exp (2 * ((7 / 32 : ℝ) * T ^ (3 / 2 : ℝ))) ≤
      pstar * (cB * Real.exp (-2 * K) / 4) * T ^ (-(5 / 2 : ℝ)) *
        Real.exp (2 * (A - T)) :=
      mul_le_mul_of_nonneg_left hexp
        (mul_nonneg hC (Real.rpow_nonneg hT.le _))
    _ = (pstar * ((cB * Real.exp (-2 * K) / 4) * T ^ (-(3 / 2 : ℝ)))) *
        (Real.exp (2 * (A - T)) / T) := by
      rw [hrpow]; ring
    _ ≤ (16 * q ^ 2 * (T * Real.exp (2 * (T - A)))) *
        (Real.exp (2 * (A - T)) / T) :=
      mul_le_mul_of_nonneg_right (hBoundSq.trans_eq heta2)
        (div_nonneg (Real.exp_pos _).le hT.le)
    _ = 16 * q ^ 2 := by
      have h1 : Real.exp (2 * (T - A)) * Real.exp (2 * (A - T)) = 1 := by
        rw [← Real.exp_add]
        have h2 : 2 * (T - A) + 2 * (A - T) = 0 := by ring
        rw [h2, Real.exp_zero]
      calc
        _ = 16 * q ^ 2 * (Real.exp (2 * (T - A)) * Real.exp (2 * (A - T))) * (T / T) := by
          ring
        _ = 16 * q ^ 2 := by rw [h1, div_self hT.ne']; ring

end QuantumAlgorithmResearch.NsdeWiener
