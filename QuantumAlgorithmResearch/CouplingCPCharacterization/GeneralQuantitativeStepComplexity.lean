import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPerturbedPhaseAndMixingSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Quantitative step complexity, exponential decay bridges, and hybrid physical-ideal precision bounds

This module converts the one-step coalescence and Doeblin survival bounds from
`GeneralDiagonalMixingCriterion`, `GeneralUnifiedMixingDecomposition`, and
`GeneralPerturbedPhaseAndMixingSynthesis` into explicit integer step schedules
achieving prescribed binary precision `2 ^ (-K)`:
1. **Elementary exponential & geometric decay bridges**:
   - `1 - γ ≤ exp(-γ)` and `(1 - γ)^t ≤ exp(-t * γ)` for `0 ≤ γ ≤ 1`.
   - `exp(-1) ≤ 1 / 2` and `exp(-M) ≤ (1 / 2)^M` for `M : ℕ`.
   - Whenever `(M : ℝ) ≤ (t : ℝ) * γ`, `(1 - γ)^t ≤ (1 / 2)^M`.
2. **Explicit quantitative step schedule (`quantitativeMixingSteps`)**:
   - Defines `quantitativeMixingSteps N_ε B_c K := N_ε * (B_c + 2 * K)`.
   - When `1 ≤ N_ε * γ` and `0 ≤ C_pref ≤ 2 ^ B_c`, `t := quantitativeMixingSteps N_ε B_c K`
     guarantees `(1 - γ)^t ≤ (1 / 2)^(B_c + 2 * K)` and
     `√(C_pref * (1 - γ)^t) = √C_pref * √((1 - γ)^t) ≤ (1 / 2)^K`.
3. **General arbitrary-density quantitative step complexity & physical hybrid error**:
   - At `t := quantitativeMixingSteps N_ε B_c K`, any CP coupling channel with
     step-1 off-diagonal survival `≤ 1 - γ` and stationary domination `C_dom ≤ 2 ^ B_c`
     drives every initial density matrix `A` within trace distance `(1 / 2)^K` of
     `sourceTarget π` (and within `(1 / 2)^(K + 1)` at `quantitativeMixingSteps N_ε B_c (K + 1)`).
   - Combines ideal mixing with an approximate physical implementation `Φ_phys_t`
     accumulating per-step trace-norm error `δ_step`: if `t * δ_step ≤ (1 / 2)^(K + 1)`
     at `t := quantitativeMixingSteps N_ε B_c (K + 1)`, total trace distance to
     `Enc (sourceTarget π)` is at most `(1 / 2)^K`.
4. **Explicit quantitative step complexity for perturbed 3-state swap models**:
   - Specializes the schedule (`B_c = 2`, since `C_dom = 3 ≤ 2 ^ 2`) to
     `swapCoalescingConvexSource3` (`1 ≤ N_ε * ε`) and `swapIndependentConvexSource3`
     (`3 ≤ N_ε * ε`).
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Elementary exponential & geometric decay bridges -/

/-- Standard elementary inequality `1 - γ ≤ exp(-γ)`. -/
theorem one_sub_le_exp_neg (γ : ℝ) : 1 - γ ≤ Real.exp (-γ) :=
  Real.one_sub_le_exp_neg γ

/-- Multi-step exponential upper bound `(1 - γ)^t ≤ exp(-t * γ)` for `0 ≤ γ ≤ 1`. -/
theorem one_sub_pow_le_exp_neg_mul {γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (t : ℕ) :
    (1 - γ) ^ t ≤ Real.exp (-(t : ℝ) * γ) := by
  calc
    (1 - γ) ^ t ≤ (Real.exp (-γ)) ^ t :=
      pow_le_pow_left₀ (sub_nonneg.mpr hγ1) (one_sub_le_exp_neg γ) t
    _ = Real.exp (-(t : ℝ) * γ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Elementary bound `exp(-1) ≤ 1 / 2`, derived from `2 = 1 + 1 ≤ exp(1)`. -/
theorem exp_neg_one_le_half : Real.exp (-1 : ℝ) ≤ (1 : ℝ) / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : Real.exp (-1 : ℝ) * Real.exp 1 ≤ ((1 : ℝ) / 2) * Real.exp 1 := by
    calc
      Real.exp (-1 : ℝ) * Real.exp 1 = Real.exp (-1 + 1) := (Real.exp_add (-1) 1).symm
      _ = 1 := by norm_num
      _ ≤ ((1 : ℝ) / 2) * Real.exp 1 := by linarith
  exact le_of_mul_le_mul_right hmul (Real.exp_pos 1)

/-- For any natural number `M`, `exp(-M) ≤ (1 / 2)^M`. -/
theorem exp_neg_nat_le_half_pow (M : ℕ) :
    Real.exp (-(M : ℝ)) ≤ (1 / 2 : ℝ) ^ M := by
  have h : Real.exp (-(M : ℝ)) = (Real.exp (-1 : ℝ)) ^ M := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos (-1))) exp_neg_one_le_half M

/-- Whenever `(M : ℝ) ≤ (t : ℝ) * γ` with `0 ≤ γ ≤ 1`, `(1 - γ)^t ≤ (1 / 2)^M`. -/
theorem one_sub_pow_le_half_pow_of_le_mul {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {M t : ℕ} (ht : (M : ℝ) ≤ (t : ℝ) * γ) :
    (1 - γ) ^ t ≤ (1 / 2 : ℝ) ^ M := by
  calc
    (1 - γ) ^ t ≤ Real.exp (-(t : ℝ) * γ) := one_sub_pow_le_exp_neg_mul hγ0 hγ1 t
    _ ≤ Real.exp (-(M : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1 / 2 : ℝ) ^ M := exp_neg_nat_le_half_pow M

/-! ## 2. Explicit quantitative step schedule (`quantitativeMixingSteps`) -/

/-- Explicit integer step schedule `N_ε * (B_c + 2 * K)`, where `N_ε` is an integer
ceiling for `1 / γ` (`1 ≤ N_ε * γ`), `B_c` bounds the binary log of the prefactor
(`C_pref ≤ 2 ^ B_c`), and `K` is the target binary precision exponent (`(1 / 2)^K`). -/
def quantitativeMixingSteps (N_ε B_c K : ℕ) : ℕ :=
  N_ε * (B_c + 2 * K)

/-- At `t := quantitativeMixingSteps N_ε B_c K`, `(1 - γ)^t ≤ (1 / 2)^(B_c + 2 * K)`
whenever `1 ≤ N_ε * γ`. -/
theorem one_sub_pow_quantitativeMixingSteps_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (B_c K : ℕ) :
    (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K) ≤ (1 / 2 : ℝ) ^ (B_c + 2 * K) := by
  apply one_sub_pow_le_half_pow_of_le_mul hγ0 hγ1
  rw [quantitativeMixingSteps, Nat.cast_mul]
  calc
    ((B_c + 2 * K : ℕ) : ℝ) = ((B_c + 2 * K : ℕ) : ℝ) * 1 := (mul_one _).symm
    _ ≤ ((B_c + 2 * K : ℕ) : ℝ) * ((N_ε : ℝ) * γ) :=
      mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
    _ = (N_ε : ℝ) * ((B_c + 2 * K : ℕ) : ℝ) * γ := by ring

/-- Product bound `C_pref * (1 - γ)^(quantitativeMixingSteps N_ε B_c K) ≤ ((1 / 2)^K)^2`
when `0 ≤ C_pref ≤ 2 ^ B_c` and `1 ≤ N_ε * γ`. -/
theorem prefactor_mul_pow_quantitativeMixingSteps_le_sq
    {γ C_pref : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (_hC0 : 0 ≤ C_pref) (hCB : C_pref ≤ (2 : ℝ) ^ B_c) (K : ℕ) :
    C_pref * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K) ≤ ((1 / 2 : ℝ) ^ K) ^ 2 := by
  have hpow := one_sub_pow_quantitativeMixingSteps_le hγ0 hγ1 hN B_c K
  have hnonneg : 0 ≤ (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K) :=
    pow_nonneg (sub_nonneg.mpr hγ1) _
  calc
    C_pref * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K) ≤
        (2 : ℝ) ^ B_c * (1 / 2 : ℝ) ^ (B_c + 2 * K) :=
      mul_le_mul hCB hpow hnonneg (by positivity)
    _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ B_c * (1 / 2 : ℝ) ^ (2 * K) := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
    _ = ((1 / 2 : ℝ) ^ K) ^ 2 := by
      have h1 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1, one_pow, one_mul, mul_comm 2 K, pow_mul]

/-- Square-root decay bound `√(C_pref * (1 - γ)^t) ≤ (1 / 2)^K` at
`t := quantitativeMixingSteps N_ε B_c K`. -/
theorem sqrt_mul_pow_quantitativeMixingSteps_le
    {γ C_pref : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_pref) (hCB : C_pref ≤ (2 : ℝ) ^ B_c) (K : ℕ) :
    Real.sqrt (C_pref * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K)) ≤
      (1 / 2 : ℝ) ^ K := by
  calc
    Real.sqrt (C_pref * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K)) ≤
        Real.sqrt (((1 / 2 : ℝ) ^ K) ^ 2) :=
      Real.sqrt_le_sqrt (prefactor_mul_pow_quantitativeMixingSteps_le_sq hγ0 hγ1 hN hC0 hCB K)
    _ = (1 / 2 : ℝ) ^ K := Real.sqrt_sq (by positivity)

/-- Factored square-root decay bound `√C_pref * √((1 - γ)^t) ≤ (1 / 2)^K` at
`t := quantitativeMixingSteps N_ε B_c K`. -/
theorem sqrt_prefactor_mul_pow_quantitativeMixingSteps_le
    {γ C_pref : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_pref) (hCB : C_pref ≤ (2 : ℝ) ^ B_c) (K : ℕ) :
    Real.sqrt C_pref * Real.sqrt ((1 - γ) ^ (quantitativeMixingSteps N_ε B_c K)) ≤
      (1 / 2 : ℝ) ^ K := by
  rw [← Real.sqrt_mul hC0]
  exact sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hC0 hCB K

/-! ## 3. General arbitrary-density quantitative step complexity & physical hybrid error -/

/-- General quantitative step-complexity theorem for arbitrary initial density operators:
at `t := quantitativeMixingSteps N_ε B_c K`, the half trace distance between
`((weightedLift S π)^[t]) A` and `sourceTarget π` is at most `(1 / 2)^K` (and at
`t := quantitativeMixingSteps N_ε B_c (K + 1)`, at most `(1 / 2)^(K + 1)`). -/
theorem density_trace_distance_at_quantitativeMixingSteps {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (K : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm
        (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c K]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) := by
  refine ⟨?_, ?_⟩
  · exact (density_trace_distance_of_step_one_le S π hCP (sub_nonneg.mpr hγ1) hstep1
      (quantitativeMixingSteps N_ε B_c K) A hA htr C_dom hC0 hmass).trans
      (sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hC0 hCB K)
  · exact (density_trace_distance_of_step_one_le S π hCP (sub_nonneg.mpr hγ1) hstep1
      (quantitativeMixingSteps N_ε B_c (K + 1)) A hA htr C_dom hC0 hmass).trans
      (sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hC0 hCB (K + 1))

/-- Triangle inequality splitting total half trace-norm error between a physical output
`Φ_phys_t` and an encoded target `Enc Q` into physical-vs-encoded-ideal error plus
ideal mixing error, under any trace-norm-preserving linear encoding `Enc`. -/
theorem iterated_channel_traceNorm_error_le {n D : ℕ}
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_phys_t : Operator D) (B_t Q : Operator n) :
    Matrix.traceNorm (Φ_phys_t - Enc Q) / 2 ≤
      Matrix.traceNorm (Φ_phys_t - Enc B_t) / 2 +
        Matrix.traceNorm (B_t - Q) / 2 := by
  have htri :
      Matrix.traceNorm (Φ_phys_t - Enc Q) ≤
        Matrix.traceNorm (Φ_phys_t - Enc B_t) + Matrix.traceNorm (Enc B_t - Enc Q) := by
    rw [← sub_add_sub_cancel Φ_phys_t (Enc B_t) (Enc Q)]
    exact Matrix.traceNorm_add_le (Φ_phys_t - Enc B_t) (Enc B_t - Enc Q)
  rw [← map_sub, hEnc] at htri
  linarith

/-- Hybrid physical + ideal trace-distance bound after `t` steps: combines a linear-in-`t`
physical implementation error `(t : ℝ) * δ_step` with the ideal Doeblin mixing bound
`√(C_dom * u^t)`. -/
theorem physical_channel_total_trace_distance_of_step_one_le {n D : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    {u C_dom δ_step : ℝ} (hu : 0 ≤ u)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ u)
    (hC0 : 0 ≤ C_dom) (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (t : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Φ_phys_t : Operator D)
    (hphys :
      Matrix.traceNorm (Φ_phys_t - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
        (t : ℝ) * δ_step) :
    Matrix.traceNorm (Φ_phys_t - Enc (sourceTarget π)) / 2 ≤
      (t : ℝ) * δ_step + Real.sqrt (C_dom * u ^ t) := by
  have hsplit := iterated_channel_traceNorm_error_le Enc hEnc Φ_phys_t
    (((weightedLift S π)^[t]) A) (sourceTarget π)
  have hideal := density_trace_distance_of_step_one_le S π hCP hu hstep1 t A hA htr
    C_dom hC0 hmass
  linarith

/-- End-to-end `(1 / 2)^K` total precision theorem at `t := quantitativeMixingSteps N_ε B_c (K + 1)`:
if the physical implementation error at step `t` is at most `(t : ℝ) * δ_step` and
`(t : ℝ) * δ_step ≤ (1 / 2)^(K + 1)`, while ideal mixing achieves `≤ (1 / 2)^(K + 1)`,
then the physical output `Φ_phys_t` is within half trace distance `(1 / 2)^K` of
`Enc (sourceTarget π)`. -/
theorem physical_channel_total_precision_at_quantitativeMixingSteps {n D : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    {γ C_dom δ_step : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (K : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Φ_phys_t : Operator D)
    (hphys :
      Matrix.traceNorm
          (Φ_phys_t -
            Enc (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A)) / 2 ≤
        (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) * δ_step)
    (hδ :
      (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) * δ_step ≤
        (1 / 2 : ℝ) ^ (K + 1)) :
    Matrix.traceNorm (Φ_phys_t - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  have htot := physical_channel_total_trace_distance_of_step_one_le S π hCP Enc hEnc
    (sub_nonneg.mpr hγ1) hstep1 hC0 hmass (quantitativeMixingSteps N_ε B_c (K + 1))
    A hA htr Φ_phys_t hphys
  have hideal := sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hC0 hCB (K + 1)
  have hhalf : (1 / 2 : ℝ) ^ (K + 1) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ]
    ring
  linarith

/-! ## 4. Explicit quantitative step complexity for perturbed 3-state swap models -/

/-- Stationary law `π ≡ 1/3` for `swapIndependentConvexSource3`. -/
noncomputable abbrev swapIndependentConvexLaw3 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    StationaryLaw (swapIndependentConvexSource3 ε hε0 hε1) :=
  swapLaw3.toConvex swapSource3_kernel_eq_independent ε hε0 hε1

/-- Explicit quantitative step complexity for `swapCoalescingConvexSource3`:
since `C_dom = 3 ≤ 2 ^ 2` (`B_c = 2`), whenever `1 ≤ N_ε * ε`,
`t := quantitativeMixingSteps N_ε 2 K = N_ε * (2 + 2 * K)` steps suffice for every
3-state density `A` to reach half trace distance `≤ (1 / 2)^K` from `sourceTarget`,
and `quantitativeMixingSteps N_ε 2 (K + 1)` steps achieve `≤ (1 / 2)^(K + 1)`. -/
theorem swapCoalescingConvexSource3_quantitative_step_complexity
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * ε)
    (K : ℕ) (A : Operator 3) (hA : IsDensityOperator A) :
    Matrix.traceNorm
        (((weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
            (swapCoalescingConvexLaw3 ε hε0 hε1))^[quantitativeMixingSteps N_ε 2 K]) A -
          sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1)) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
            (swapCoalescingConvexLaw3 ε hε0 hε1))^[quantitativeMixingSteps N_ε 2 (K + 1)]) A -
          sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1)) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) := by
  have hstep1 : ∀ x y : Fin 3, x ≠ y →
      SourcePair.survival (swapCoalescingConvexSource3 ε hε0 hε1) 1 x y ≤ 1 - ε := by
    intro x y hxy
    rw [survival_swapCoalescingConvexSource3, if_neg hxy, pow_one]
  have hmass : ∀ x : Fin 3,
      1 ≤ (3 : ℝ) * (swapCoalescingConvexLaw3 ε hε0 hε1).prob x := by
    intro x
    norm_num [swapCoalescingConvexLaw3, StationaryLaw.toConvex, swapLaw3]
  exact density_trace_distance_at_quantitativeMixingSteps
    (swapCoalescingConvexSource3 ε hε0 hε1)
    (swapCoalescingConvexLaw3 ε hε0 hε1)
    (swapCoalescingConvexSource3_completelyPositive ε hε0 hε1)
    hε0 hε1 hstep1 hN (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2)
    hmass K A hA.1 hA.2

/-- Explicit quantitative step complexity for `swapIndependentConvexSource3`:
since its step-1 coalescence margin is `ε / 3`, whenever `3 ≤ N_ε * ε`,
`t := quantitativeMixingSteps N_ε 2 K` steps guarantee:
1. Off-diagonal pair survival `≤ (1 / 2)^(2 + 2 * K)`,
2. Diagonal-target overlap deficit `≤ (2 / 3) * (1 / 2)^(2 + 2 * K)`, and
3. Under complete positivity of `weightedMap`, arbitrary-density half trace distance
   `≤ (1 / 2)^K`. -/
theorem swapIndependentConvexSource3_quantitative_step_complexity
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {N_ε : ℕ} (hN3 : (3 : ℝ) ≤ (N_ε : ℝ) * ε) (K : ℕ) :
    let S_ε := swapIndependentConvexSource3 ε hε0 hε1
    let π_ε := swapIndependentConvexLaw3 ε hε0 hε1
    let t := quantitativeMixingSteps N_ε 2 K
    (∀ x y : Fin 3, SourcePair.survival S_ε t x y ≤ (1 / 2 : ℝ) ^ (2 + 2 * K)) ∧
    1 - (Matrix.trace (sourceTarget π_ε * ((weightedLift S_ε π_ε)^[t]) (diagonalTarget π_ε))).re ≤
      (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (2 + 2 * K) ∧
    (CompletelyPositive (weightedMap S_ε π_ε) →
      ∀ A : Operator 3, IsDensityOperator A →
        Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) A - sourceTarget π_ε) / 2 ≤
          (1 / 2 : ℝ) ^ K) := by
  dsimp only
  have hγ0 : 0 ≤ ε / 3 := by linarith
  have hγ1 : ε / 3 ≤ 1 := by linarith
  have hN : (1 : ℝ) ≤ (N_ε : ℝ) * (ε / 3) := by linarith
  have hpow := one_sub_pow_quantitativeMixingSteps_le hγ0 hγ1 hN 2 K
  have hstep1 : ∀ x y : Fin 3, x ≠ y →
      SourcePair.survival (swapIndependentConvexSource3 ε hε0 hε1) 1 x y ≤ 1 - ε / 3 := by
    intro x y hxy
    rw [survival_swapIndependentConvexSource3, if_neg hxy, pow_one]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [survival_swapIndependentConvexSource3]
    split_ifs
    · positivity
    · exact hpow
  · have hrate := (diagonalTarget_mixing_rate_of_step_one_le
      (swapIndependentConvexSource3 ε hε0 hε1)
      (swapIndependentConvexLaw3 ε hε0 hε1)
      (sub_nonneg.mpr hγ1) hstep1 (quantitativeMixingSteps N_ε 2 K)).1
    have hsum :
        1 - ∑ x : Fin 3, ((swapIndependentConvexLaw3 ε hε0 hε1).prob x) ^ 2 =
          (2 / 3 : ℝ) := by
      norm_num [swapIndependentConvexLaw3, StationaryLaw.toConvex, swapLaw3, Fin.sum_univ_three]
    rw [hsum] at hrate
    exact hrate.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  · intro hCP A hA
    have hmass : ∀ x : Fin 3,
        1 ≤ (3 : ℝ) * (swapIndependentConvexLaw3 ε hε0 hε1).prob x := by
      intro x
      norm_num [swapIndependentConvexLaw3, StationaryLaw.toConvex, swapLaw3]
    exact (density_trace_distance_at_quantitativeMixingSteps
      (swapIndependentConvexSource3 ε hε0 hε1)
      (swapIndependentConvexLaw3 ε hε0 hε1)
      hCP hγ0 hγ1 hstep1 hN (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2) hmass K A hA.1 hA.2).1

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantitativeStepComplexity

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (one_sub_le_exp_neg
   one_sub_pow_le_exp_neg_mul
   exp_neg_one_le_half
   exp_neg_nat_le_half_pow
   one_sub_pow_le_half_pow_of_le_mul
   quantitativeMixingSteps
   one_sub_pow_quantitativeMixingSteps_le
   prefactor_mul_pow_quantitativeMixingSteps_le_sq
   sqrt_mul_pow_quantitativeMixingSteps_le
   sqrt_prefactor_mul_pow_quantitativeMixingSteps_le
   density_trace_distance_at_quantitativeMixingSteps
   iterated_channel_traceNorm_error_le
   physical_channel_total_trace_distance_of_step_one_le
   physical_channel_total_precision_at_quantitativeMixingSteps
   swapIndependentConvexLaw3
   swapCoalescingConvexSource3_quantitative_step_complexity
   swapIndependentConvexSource3_quantitative_step_complexity)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantitativeStepComplexity
