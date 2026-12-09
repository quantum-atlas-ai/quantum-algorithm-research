import Mathlib.Analysis.Complex.Trigonometric
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiasedRun
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallelLedger
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.InstrumentPureDistance
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Actual biased constant-error query order lower and upper bounds (Gap C)

This module closes Gap C from `fresh-device-discrimination.md` §5 (lines 308–394) and
`R56.md` §9 (lines 718–800), establishing the matching constant-error query order
`Θ(min(delta⁻², (m * delta)⁻¹))` for both canonical coherent and late-classical biased
fresh-sign devices:

1. **Operator-Level Single-Step & `T`-Step Biased `queryRun` Overlap Lower Bound**:
   - Decomposes `biasedGram2 p delta = (cos delta) • 1 + ((2p - 1) sin delta) • skewGen2`.
   - Proves that in every single step on `Space R 2 n` (and on any Hilbert space with the
     biased cross-Gram), the real part of the inner product between any two unit vectors
     drops by at most `biasedStepDefect p delta = 1 - cos delta + |2p - 1| * |sin delta|
     ≤ delta^2 / 2 + |2p - 1| * |delta|`.
   - Deduces by induction on `T` that for any common isometric controls and unit initial state,
     `1 - T * (delta^2 / 2 + m * delta) ≤ (inner ℂ (queryRun ... theta T) (queryRun ... phi T)).re`,
     whence `1 - ‖inner ℂ ...‖^2 ≤ T * (delta^2 + 2 * m * delta)`.
   - Combines with `instrument_euclidean_tv_le_sqrt_fidelity` to prove that any terminal
     `Instrument` on the actual `T`-step biased `queryRun` reaching TV `≥ 1/3` requires
     `1 / (9 * (delta^2 + 2 * m * delta)) ≤ T` and `1 / 27 ≤ T * max (delta^2) (m * delta)`.

2. **Weak-Bias Full Attainment Chain (`m < 16 * delta`)**:
   - Proves `delta / 2 ≤ Real.sin delta` for `0 < delta ≤ 1 / 8`, the elementary inequality
     `(1 - x)^T * (1 + T * x) ≤ 1` for `0 ≤ x ≤ 1`, and the chain
     `cos(delta)^(2T) = (1 - sin^2 delta)^T ≤ 1 / (1 + T * sin^2 delta) ≤ 4 / 5` for
     `1 / delta^2 ≤ T`.
   - Connects `T = ⌈1 / delta^2⌉` directly to the actual binary total variation distance of
     `FreshDeviceQubitFeedback.protocolInstrument2` and
     `FreshDeviceParallelLedger.parallelBinaryBornMass`, proving TV `> 1 / 3` with
     `T ≤ 2 / delta^2 ≤ 32 * min (1 / delta^2) (1 / (m * delta))`.

3. **Strong-Bias Full Attainment Chain (`16 * delta ≤ m ≤ 1`)**:
   - Defines `signValue`, `signedWalkSum`, and `biasedHistoryProb` on `FreshDeviceKraus.History T`
     (together with `historyAt` and the `Fin T` sum/product equivalences).
   - Proves nonnegativity, normalization `∑ h, biasedHistoryProb p T h = 1`, exact first moment
     `(2p - 1) * T`, and exact centered variance `4 * p * (1 - p) * T ≤ T` by induction on `T`.
   - Proves the Cauchy–Schwarz / Jensen L1 deviation bound
     `(∑ h, w h * |f h|)^2 ≤ ∑ h, w h * (f h)^2`, global 1-Lipschitz continuity of `|sin ·|`,
     and `5 / 6 ≤ sin μ` on `[1, 17 / 16]`, concluding that for `T = ⌈1 / (m * delta)⌉`,
     `∑ h, biasedHistoryProb p T h * |sin (delta * signedWalkSum T h)| > 25 / 48 > 1 / 3`
     while `T ≤ 2 / (m * delta)`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiasedOrder

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open FreshDeviceAttainment FreshDeviceFeedback FreshDeviceKraus
open FreshDeviceQubitFeedback FreshDeviceTraceNorm FreshDeviceBiased
open FreshDeviceBiasedRun FreshDeviceParallelLedger
open scoped BigOperators Kronecker InnerProductSpace

/-! ## 1. Operator-Level Single-Step & `T`-Step Biased `queryRun` Lower Bound -/

/-- Real skew-symmetric orthogonal generator `!![0, -1; 1, 0] = -i Y` on `Fin 2`. -/
def skewGen2 : M2 :=
  !![0, -1;
     1, 0]

theorem skewGen2_isometry : skewGen2ᴴ * skewGen2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [skewGen2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply]

/-- Decomposition of `biasedGram2 p delta` into `(cos delta) • 1 + ((2p - 1) sin delta) • skewGen2`. -/
theorem biasedGram2_eq_cos_add_skewGen2 (p delta : ℝ) :
    biasedGram2 p delta =
      (Real.cos delta : ℂ) • (1 : M2) +
        (((2 * p - 1) * Real.sin delta : ℝ) : ℂ) • skewGen2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [biasedGram2, rotation2, skewGen2, Matrix.smul_apply] <;> ring

/-- Exact per-step real-overlap defect bound `a_* = 1 - cos delta + |2p - 1| * |sin delta|`
from `fresh-device-discrimination.md` §5 (line 329). -/
def biasedStepDefect (p delta : ℝ) : ℝ :=
  1 - Real.cos delta + |2 * p - 1| * |Real.sin delta|

theorem biasedStepDefect_nonneg (p delta : ℝ) :
    0 ≤ biasedStepDefect p delta := by
  unfold biasedStepDefect
  have hcos : Real.cos delta ≤ 1 := Real.cos_le_one delta
  have hprod : 0 ≤ |2 * p - 1| * |Real.sin delta| :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

/-- Quadratic-plus-linear upper bound `1 - cos delta + |2p - 1| * |sin delta| ≤ delta^2 / 2 + |2p - 1| * |delta|`
(`fresh-device-discrimination.md` §5, line 330). -/
theorem biasedStepDefect_le_quad_add_lin (p delta : ℝ) :
    biasedStepDefect p delta ≤ delta ^ 2 / 2 + |2 * p - 1| * |delta| := by
  unfold biasedStepDefect
  have hcos : 1 - delta ^ 2 / 2 ≤ Real.cos delta := Real.one_sub_sq_div_two_le_cos
  have hsin : |Real.sin delta| ≤ |delta| := Real.abs_sin_le_abs
  have hm : 0 ≤ |2 * p - 1| := abs_nonneg (2 * p - 1)
  have hmul : |2 * p - 1| * |Real.sin delta| ≤ |2 * p - 1| * |delta| :=
    mul_le_mul_of_nonneg_left hsin hm
  linarith

section HilbertRealOverlapStep

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Single-step real-part overlap drop bound for any pair of unit vectors `x, y : E`:
under the biased cross-Gram identity `⟨W₀ x, W₁ y⟩ = cos delta ⟨x, y⟩ - i (2p - 1) sin delta ⟨x, Y y⟩`,
the real part of the inner product drops by at most `biasedStepDefect p delta ≤ delta^2 / 2 + |2p - 1| * |delta|`. -/
theorem biased_cross_re_step_lower
    (p delta : ℝ)
    (W₀ W₁ : E →ₗᵢ[ℂ] F) (Y : E →ₗᵢ[ℂ] E)
    (hcross : ∀ u v : E, inner ℂ (W₀ u) (W₁ v) =
      (Real.cos delta : ℂ) * inner ℂ u v -
        Complex.I * ((2 * p - 1 : ℝ) : ℂ) * (Real.sin delta : ℂ) * inner ℂ u (Y v))
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (inner ℂ x y).re - biasedStepDefect p delta ≤ (inner ℂ (W₀ x) (W₁ y)).re ∧
      (inner ℂ x y).re - (delta ^ 2 / 2 + |2 * p - 1| * |delta|) ≤
        (inner ℂ (W₀ x) (W₁ y)).re := by
  let z : ℂ := inner ℂ x y
  let w : ℂ := Complex.I * ((2 * p - 1 : ℝ) : ℂ) * (Real.sin delta : ℂ) * inner ℂ x (Y y)
  have hz_norm : ‖z‖ ≤ 1 := by
    calc
      ‖z‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
      _ = 1 := by rw [hx, hy, mul_one]
  have hz_re : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz_norm
  have hz_re_le : z.re ≤ 1 := (le_abs_self z.re).trans hz_re
  have hcos_le : Real.cos delta ≤ 1 := Real.cos_le_one delta
  have hcos_diff : (1 - Real.cos delta) * z.re ≤ (1 - Real.cos delta) * 1 :=
    mul_le_mul_of_nonneg_left hz_re_le (by linarith)
  have hYy_norm : ‖inner ℂ x (Y y)‖ ≤ 1 := by
    calc
      ‖inner ℂ x (Y y)‖ ≤ ‖x‖ * ‖Y y‖ := norm_inner_le_norm x (Y y)
      _ = 1 := by rw [hx, LinearIsometry.norm_map, hy, mul_one]
  have hw_norm : ‖w‖ ≤ |2 * p - 1| * |Real.sin delta| := by
    dsimp only [w]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hYy_norm (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hw_re : w.re ≤ |2 * p - 1| * |Real.sin delta| :=
    (le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans hw_norm)
  have hre_eq : (inner ℂ (W₀ x) (W₁ y)).re = Real.cos delta * z.re - w.re := by
    rw [hcross x y]
    change ((Real.cos delta : ℂ) * z - w).re = _
    simp only [Complex.sub_re, Complex.re_ofReal_mul]
  have hprod : (1 - Real.cos delta) * z.re = z.re - Real.cos delta * z.re := by ring
  have hprod1 : (1 - Real.cos delta) * 1 = 1 - Real.cos delta := by ring
  have hstep1 : z.re - biasedStepDefect p delta ≤ (inner ℂ (W₀ x) (W₁ y)).re := by
    rw [hre_eq]
    unfold biasedStepDefect
    linarith [hcos_diff, hprod, hprod1, hw_re]
  have hdef := biasedStepDefect_le_quad_add_lin p delta
  exact ⟨hstep1, by linarith⟩

/-- Same-state single-step real-part overlap lower bound (`y = x`, `‖x‖ = 1`). -/
theorem biased_cross_re_self_lower
    (p delta : ℝ)
    (W₀ W₁ : E →ₗᵢ[ℂ] F) (Y : E →ₗᵢ[ℂ] E)
    (hcross : ∀ u v : E, inner ℂ (W₀ u) (W₁ v) =
      (Real.cos delta : ℂ) * inner ℂ u v -
        Complex.I * ((2 * p - 1 : ℝ) : ℂ) * (Real.sin delta : ℂ) * inner ℂ u (Y v))
    (x : E) (hx : ‖x‖ = 1) :
    1 - biasedStepDefect p delta ≤ (inner ℂ (W₀ x) (W₁ x)).re ∧
      1 - (delta ^ 2 / 2 + |2 * p - 1| * |delta|) ≤ (inner ℂ (W₀ x) (W₁ x)).re := by
  have h := biased_cross_re_step_lower p delta W₀ W₁ Y hcross x x hx hx
  have hxx : (inner ℂ x x).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    simp
  rwa [hxx] at h

end HilbertRealOverlapStep

section BiasedReferenceOrderLower

variable (R : Type) [Fintype R] [DecidableEq R]

/-- Single-step real-part overlap drop bound for `biasedQueryIso2` on `Space R 2 n`. -/
theorem biasedQueryIso2_re_step_lower
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (n : ℕ) (x y : Space R 2 n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (inner ℂ x y).re - biasedStepDefect p (phi - theta) ≤
        (inner ℂ (biasedQueryIso2 R p hp0 hp1 K hK theta n x)
          (biasedQueryIso2 R p hp0 hp1 K hK phi n y)).re ∧
      (inner ℂ x y).re - ((phi - theta) ^ 2 / 2 + |2 * p - 1| * |phi - theta|) ≤
        (inner ℂ (biasedQueryIso2 R p hp0 hp1 K hK theta n x)
          (biasedQueryIso2 R p hp0 hp1 K hK phi n y)).re :=
  biased_cross_re_step_lower p (phi - theta)
    (biasedQueryIso2 R p hp0 hp1 K hK theta n)
    (biasedQueryIso2 R p hp0 hp1 K hK phi n)
    (yOp R n)
    (biasedQueryIso2_cross R p hp0 hp1 K hK theta phi n)
    x y hx hy

/-- Single-step same-state real-part overlap lower bound for `biasedQueryIso2` on `Space R 2 n`. -/
theorem biasedQueryIso2_re_self_lower
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (n : ℕ) (x : Space R 2 n) (hx : ‖x‖ = 1) :
    1 - biasedStepDefect p (phi - theta) ≤
        (inner ℂ (biasedQueryIso2 R p hp0 hp1 K hK theta n x)
          (biasedQueryIso2 R p hp0 hp1 K hK phi n x)).re ∧
      1 - ((phi - theta) ^ 2 / 2 + |2 * p - 1| * |phi - theta|) ≤
        (inner ℂ (biasedQueryIso2 R p hp0 hp1 K hK theta n x)
          (biasedQueryIso2 R p hp0 hp1 K hK phi n x)).re :=
  biased_cross_re_self_lower p (phi - theta)
    (biasedQueryIso2 R p hp0 hp1 K hK theta n)
    (biasedQueryIso2 R p hp0 hp1 K hK phi n)
    (yOp R n)
    (biasedQueryIso2_cross R p hp0 hp1 K hK theta phi n)
    x hx

/-- `T`-step `queryRun` real-part overlap lower bound (`fresh-device-discrimination.md` §5, line 336):
for any common isometric controls and unit initial state on `Space R 2 0`,
`Re ⟨Ψ_θ(T), Ψ_φ(T)⟩ ≥ 1 - T * biasedStepDefect p (phi - theta) ≥ 1 - T * (delta^2 / 2 + m * delta)`. -/
theorem actual_biased_coherent_run_re_lower
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    1 - (T : ℝ) * biasedStepDefect p (phi - theta) ≤
        (inner ℂ (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T)
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T)).re ∧
      1 - (T : ℝ) * ((phi - theta) ^ 2 / 2 + |2 * p - 1| * |phi - theta|) ≤
        (inner ℂ (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T)
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T)).re := by
  have h1 : 1 - (T : ℝ) * biasedStepDefect p (phi - theta) ≤
      (inner ℂ (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T)
        (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T)).re := by
    induction T with
    | zero =>
        simp only [queryRun, Nat.cast_zero, zero_mul, sub_zero]
        rw [inner_self_eq_norm_sq_to_K, hnorm]
        simp
    | succ n ih =>
        let x_n := control n (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial n)
        let y_n := control n (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial n)
        have hx_n : ‖x_n‖ = 1 := by
          dsimp only [x_n]
          rw [LinearIsometry.norm_map, queryRun_norm, hnorm]
        have hy_n : ‖y_n‖ = 1 := by
          dsimp only [y_n]
          rw [LinearIsometry.norm_map, queryRun_norm, hnorm]
        have hstep := (biasedQueryIso2_re_step_lower R p hp0 hp1 K hK theta phi n x_n y_n hx_n hy_n).1
        have hinner_eq : inner ℂ x_n y_n =
            inner ℂ (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial n)
              (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial n) :=
          LinearIsometry.inner_map_map (control n) _ _
        rw [hinner_eq] at hstep
        simp only [queryRun, Nat.cast_add, Nat.cast_one]
        linarith
  have hdef := biasedStepDefect_le_quad_add_lin p (phi - theta)
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hmul : (T : ℝ) * biasedStepDefect p (phi - theta) ≤
      (T : ℝ) * ((phi - theta) ^ 2 / 2 + |2 * p - 1| * |phi - theta|) :=
    mul_le_mul_of_nonneg_left hdef hT_nonneg
  exact ⟨h1, by linarith⟩

/-- Fidelity-defect upper bound on the actual `T`-step biased `queryRun`:
`1 - ‖⟨Ψ_θ(T), Ψ_φ(T)⟩‖^2 ≤ T * ((phi - theta)^2 + 2 * |2p - 1| * |phi - theta|)`. -/
theorem actual_biased_coherent_run_one_sub_norm_sq_le
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    1 - ‖inner ℂ (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T)
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T)‖ ^ 2 ≤
      (T : ℝ) * ((phi - theta) ^ 2 + 2 * |2 * p - 1| * |phi - theta|) := by
  let z : ℂ := inner ℂ (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T)
    (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T)
  let A : ℝ := (T : ℝ) * ((phi - theta) ^ 2 / 2 + |2 * p - 1| * |phi - theta|)
  have hre_low : 1 - A ≤ z.re :=
    (actual_biased_coherent_run_re_lower R p hp0 hp1 K hK theta phi control initial hnorm T).2
  have hA_nonneg : 0 ≤ A := by
    dsimp only [A]
    have : 0 ≤ (phi - theta) ^ 2 / 2 + |2 * p - 1| * |phi - theta| :=
      add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact mul_nonneg (Nat.cast_nonneg T) this
  have h2A : 2 * A = (T : ℝ) * ((phi - theta) ^ 2 + 2 * |2 * p - 1| * |phi - theta|) := by
    dsimp only [A]
    ring
  rw [← h2A]
  by_cases h1A : 0 ≤ 1 - A
  · have hnorm_ge : 1 - A ≤ ‖z‖ :=
      hre_low.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
    have hsq : (1 - A) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ h1A hnorm_ge 2
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
    linarith
  · have hnorm2 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    linarith

/-- Any terminal `Instrument` on the actual `T`-step biased `queryRun` has output total
variation distance at most `sqrt (T * ((phi - theta)^2 + 2 * |2p - 1| * |phi - theta|))`
(`fresh-device-discrimination.md` §5, lines 338–340). -/
theorem actual_biased_coherent_run_tv_le_sqrt_order
    (O : Type) [Fintype O] [DecidableEq O] (D E : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T).ofLp)) o| ≤
      Real.sqrt ((T : ℝ) * ((phi - theta) ^ 2 + 2 * |2 * p - 1| * |phi - theta|)) := by
  let x := queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T
  let y := queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T
  have hx : ‖x‖ = 1 := by rw [queryRun_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [queryRun_norm, hnorm]
  have htv := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity e I x y hx hy
  have hfid := actual_biased_coherent_run_one_sub_norm_sq_le R p hp0 hp1 K hK theta phi control initial hnorm T
  exact htv.trans (Real.sqrt_le_sqrt hfid)

/-- Operator-level constant-error query lower bound on the actual `T`-step biased `queryRun`
(`fresh-device-discrimination.md` §5, Eq. (6) lower bound, lines 344–347):
if any terminal `Instrument` achieves total variation distance `≥ 1 / 3` between `theta` and `phi`
(`theta ≠ phi`), then `1 / (9 * (delta^2 + 2 * m * delta)) ≤ T` and
`1 / 27 ≤ T * max (delta^2) (m * delta)` for `delta = |phi - theta|` and `m = |2p - 1|`. -/
theorem actual_biased_coherent_run_constant_error_query_lower
    (O : Type) [Fintype O] [DecidableEq O] (D E : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hne : theta ≠ phi)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Instrument O D E)
    (htv : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T).ofLp)) o|) :
    let delta : ℝ := |phi - theta|
    let m : ℝ := |2 * p - 1|
    1 / (9 * (delta ^ 2 + 2 * m * delta)) ≤ (T : ℝ) ∧
      (1 / 27 : ℝ) ≤ (T : ℝ) * max (delta ^ 2) (m * delta) := by
  dsimp only
  let delta : ℝ := |phi - theta|
  let m : ℝ := |2 * p - 1|
  have hdelta_pos : 0 < delta := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hm_nonneg : 0 ≤ m := abs_nonneg (2 * p - 1)
  have hupper := actual_biased_coherent_run_tv_le_sqrt_order R O D E p hp0 hp1 K hK theta phi
    control initial hnorm T e I
  have hsq_abs : (phi - theta) ^ 2 = delta ^ 2 := (sq_abs (phi - theta)).symm
  rw [hsq_abs] at hupper
  exact biased_constant_error_query_lower delta m T hdelta_pos hm_nonneg (htv.trans hupper)

end BiasedReferenceOrderLower

/-! ## 2. Weak-Bias Full Attainment Chain (`m < 16 * delta`) -/

/-- For `0 < delta ≤ 1 / 8`, `delta / 2 ≤ Real.sin delta` (`fresh-device-discrimination.md` §5, line 355). -/
theorem half_le_sin_of_pos_of_le_one_eighth (delta : ℝ)
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1 / 8) :
    delta / 2 ≤ Real.sin delta := by
  have hsin_gt : delta - delta ^ 3 / 6 < Real.sin delta :=
    Real.sin_gt_sub_cube hdelta0
  have hcube : delta ^ 3 / 6 ≤ delta / 2 := by
    have : delta ^ 2 ≤ 3 := by nlinarith
    nlinarith
  linarith

/-- Elementary Bernoulli-type product bound `(1 - x) ^ T * (1 + T * x) ≤ 1` for `0 ≤ x ≤ 1`. -/
theorem pow_one_sub_mul_one_add_le_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : ℕ) :
    (1 - x) ^ T * (1 + (T : ℝ) * x) ≤ 1 := by
  induction T with
  | zero => simp
  | succ n ih =>
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hp : 0 ≤ (1 - x) ^ n := pow_nonneg h1x n
      have hx2 : 0 ≤ x ^ 2 := by
        rw [sq]
        exact mul_nonneg hx0 hx0
      have hnonneg : 0 ≤ (1 - x) ^ n * (((n : ℝ) + 1) * x ^ 2) :=
        mul_nonneg hp (mul_nonneg (by positivity) hx2)
      have hid :
          (1 - x) ^ (n + 1) * (1 + ((n : ℝ) + 1) * x) =
            (1 - x) ^ n * (1 + (n : ℝ) * x) - (1 - x) ^ n * (((n : ℝ) + 1) * x ^ 2) := by
        rw [pow_succ]
        ring
      rw [Nat.cast_add, Nat.cast_one, hid]
      linarith

/-- Rational upper bound `(1 - x) ^ T ≤ 1 / (1 + T * x)` for `0 ≤ x ≤ 1` (`fresh-device-discrimination.md` §5, line 358). -/
theorem pow_one_sub_le_inv_one_add (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : ℕ) :
    (1 - x) ^ T ≤ 1 / (1 + (T : ℝ) * x) := by
  have hpos : 0 < 1 + (T : ℝ) * x := by
    have : 0 ≤ (T : ℝ) * x := mul_nonneg (Nat.cast_nonneg T) hx0
    linarith
  rw [le_div_iff₀ hpos]
  exact pow_one_sub_mul_one_add_le_one x hx0 hx1 T

/-- Complete weak-bias analytical chain (`fresh-device-discrimination.md` §5, lines 355–361):
for `0 < delta ≤ 1 / 8` and `1 / delta^2 ≤ T`,
`cos(delta)^(2T) = (1 - sin^2 delta)^T ≤ 1 / (1 + T * sin^2 delta) ≤ 4 / 5`,
and hence `1 / 3 < sqrt(1 - cos(delta)^(2T))`. -/
theorem cos_pow_two_mul_le_four_fifths (delta : ℝ) (T : ℕ)
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1 / 8)
    (hT : 1 / delta ^ 2 ≤ (T : ℝ)) :
    Real.cos delta ^ (2 * T) = (1 - Real.sin delta ^ 2) ^ T ∧
      (1 - Real.sin delta ^ 2) ^ T ≤ 1 / (1 + (T : ℝ) * Real.sin delta ^ 2) ∧
      1 / (1 + (T : ℝ) * Real.sin delta ^ 2) ≤ 4 / 5 ∧
      (1 / 3 : ℝ) < Real.sqrt (1 - Real.cos delta ^ (2 * T)) := by
  have hpow_eq : Real.cos delta ^ (2 * T) = (1 - Real.sin delta ^ 2) ^ T := by
    rw [pow_mul, Real.cos_sq']
  have hx0 : 0 ≤ Real.sin delta ^ 2 := sq_nonneg _
  have hx1 : Real.sin delta ^ 2 ≤ 1 := Real.sin_sq_le_one delta
  have hstep1 : (1 - Real.sin delta ^ 2) ^ T ≤ 1 / (1 + (T : ℝ) * Real.sin delta ^ 2) :=
    pow_one_sub_le_inv_one_add (Real.sin delta ^ 2) hx0 hx1 T
  have hsin_half : delta / 2 ≤ Real.sin delta :=
    half_le_sin_of_pos_of_le_one_eighth delta hdelta0 hdelta1
  have hsin_sq_lower : delta ^ 2 / 4 ≤ Real.sin delta ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsin_half 2
    linarith
  have hTx_lower : (1 / 4 : ℝ) ≤ (T : ℝ) * Real.sin delta ^ 2 := by
    have hdelta2_pos : 0 < delta ^ 2 := sq_pos_of_pos hdelta0
    have hdelta2_ne : delta ^ 2 ≠ 0 := ne_of_gt hdelta2_pos
    calc
      (1 / 4 : ℝ) = (1 / delta ^ 2) * (delta ^ 2 / 4) := by
        field_simp [hdelta2_ne]
      _ ≤ (T : ℝ) * (delta ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
      _ ≤ (T : ℝ) * Real.sin delta ^ 2 :=
        mul_le_mul_of_nonneg_left hsin_sq_lower (Nat.cast_nonneg T)
  have hstep2 : 1 / (1 + (T : ℝ) * Real.sin delta ^ 2) ≤ 4 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hc2T_le : Real.cos delta ^ (2 * T) ≤ 4 / 5 := by
    rw [hpow_eq]
    exact hstep1.trans hstep2
  exact ⟨hpow_eq, hstep1, hstep2, biased_weak_regime_tv_gt_one_third _ hc2T_le⟩

/-- Weak-bias budget and constant-error attainment at `T = ⌈1 / delta^2⌉`
(`fresh-device-discrimination.md` §5, lines 355–366):
for `0 < delta ≤ 1 / 8` and `0 < m < 16 * delta`, `T = Nat.ceil (1 / delta^2)` satisfies
`1 / delta^2 ≤ T ≤ 2 / delta^2 ≤ 32 * min (1 / delta^2) (1 / (m * delta))` and
`1 / 3 < sqrt(1 - cos(delta)^(2T))`. -/
theorem weak_bias_ceil_budget_bounds (delta m : ℝ)
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1 / 8)
    (hm0 : 0 < m) (hweak : m < 16 * delta) :
    let T : ℕ := Nat.ceil (1 / delta ^ 2)
    1 / delta ^ 2 ≤ (T : ℝ) ∧
      (T : ℝ) ≤ 2 / delta ^ 2 ∧
      2 / delta ^ 2 ≤ 32 * min (1 / delta ^ 2) (1 / (m * delta)) ∧
      (1 / 3 : ℝ) < Real.sqrt (1 - Real.cos delta ^ (2 * T)) := by
  dsimp only
  let T : ℕ := Nat.ceil (1 / delta ^ 2)
  have hdelta2_pos : 0 < delta ^ 2 := sq_pos_of_pos hdelta0
  have hT_ge : 1 / delta ^ 2 ≤ (T : ℝ) := Nat.le_ceil (1 / delta ^ 2)
  have hdelta2_le : delta ^ 2 ≤ 1 / 64 := by
    have hsq := pow_le_pow_left₀ (le_of_lt hdelta0) hdelta1 2
    linarith
  have hone_le_inv : 1 ≤ 1 / delta ^ 2 := by
    rw [le_div_iff₀ hdelta2_pos]
    linarith
  have hT_lt : (T : ℝ) < 1 / delta ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2div : 2 / delta ^ 2 = 1 / delta ^ 2 + 1 / delta ^ 2 := by ring
  have hT_le_two : (T : ℝ) ≤ 2 / delta ^ 2 := by linarith
  have hmd_pos : 0 < m * delta := mul_pos hm0 hdelta0
  have hmd_lt : m * delta < 16 * delta ^ 2 := by nlinarith
  have h32_right : 2 / delta ^ 2 ≤ 32 * (1 / (m * delta)) := by
    rw [show 32 * (1 / (m * delta)) = 32 / (m * delta) by ring,
      div_le_div_iff₀ hdelta2_pos hmd_pos]
    linarith
  have h32_left : 2 / delta ^ 2 ≤ 32 * (1 / delta ^ 2) := by
    have hpos : 0 ≤ 1 / delta ^ 2 := by positivity
    have hid : 32 * (1 / delta ^ 2) - 2 / delta ^ 2 = 30 * (1 / delta ^ 2) := by ring
    linarith
  have h32_min : 2 / delta ^ 2 ≤ 32 * min (1 / delta ^ 2) (1 / (m * delta)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 32)]
    exact le_min h32_left h32_right
  have htv := (cos_pow_two_mul_le_four_fifths delta T hdelta0 hdelta1 hT_ge).2.2.2
  exact ⟨hT_ge, hT_le_two, h32_min, htv⟩

/-- Operator-level weak-bias attainment consumer connecting `T = ⌈1 / (phi - theta)^2⌉`
directly to the actual `T`-step qubit protocol instrument `protocolInstrument2` and
parallel binary readout `parallelBinaryBornMass`:
when `0 < phi - theta ≤ 1 / 8`, both protocols attain binary total variation distance
`sqrt(1 - cos(phi - theta)^(2T)) > 1 / 3`. -/
theorem actual_weak_bias_protocol_attainment
    (K2 : M2) (hK2 : K2 ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (K3 : M3) (hK3 : K3 ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hdelta0 : 0 < phi - theta) (hdelta1 : phi - theta ≤ 1 / 8)
    (hc0 : 0 ≤ Real.cos (phi - theta)) :
    let delta : ℝ := phi - theta
    let T : ℕ := Nat.ceil (1 / delta ^ 2)
    let ρ₀ := outerProduct qubitAnchor
    let I2 := fun eta => protocolInstrument2 K2 hK2 theta phi hc0 eta T
    (1 / 2 : ℝ) * ∑ b : Bool,
        |instrumentProb (I2 theta) ρ₀ b - instrumentProb (I2 phi) ρ₀ b| =
      Real.sqrt (1 - Real.cos delta ^ (2 * T)) ∧
    (1 / 2 : ℝ) * ∑ b : Bool,
        |parallelBinaryBornMass K3 hK3 theta phi hc0 b theta T -
          parallelBinaryBornMass K3 hK3 theta phi hc0 b phi T| =
      Real.sqrt (1 - Real.cos delta ^ (2 * T)) ∧
    (1 / 3 : ℝ) < Real.sqrt (1 - Real.cos delta ^ (2 * T)) := by
  dsimp only
  let delta : ℝ := phi - theta
  let T : ℕ := Nat.ceil (1 / delta ^ 2)
  let r : ℝ := Real.cos delta ^ T
  have hpow : r ^ 2 = Real.cos delta ^ (2 * T) := by
    dsimp only [r]
    rw [← pow_mul, Nat.mul_comm T 2]
  have hq := actual_late_classical_qubit_fullcurve K2 hK2 theta phi hc0 T
  have hq_theta : instrumentProb (protocolInstrument2 K2 hK2 theta phi hc0 theta T)
      (outerProduct qubitAnchor) true +
      instrumentProb (protocolInstrument2 K2 hK2 theta phi hc0 theta T)
        (outerProduct qubitAnchor) false = 1 := by
    rw [hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1]
    ring
  have hq_phi : instrumentProb (protocolInstrument2 K2 hK2 theta phi hc0 phi T)
      (outerProduct qubitAnchor) true +
      instrumentProb (protocolInstrument2 K2 hK2 theta phi hc0 phi T)
        (outerProduct qubitAnchor) false = 1 := by
    rw [hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2]
    ring
  have htv_q :
      (1 / 2 : ℝ) * ∑ b : Bool,
        |instrumentProb (protocolInstrument2 K2 hK2 theta phi hc0 theta T)
            (outerProduct qubitAnchor) b -
          instrumentProb (protocolInstrument2 K2 hK2 theta phi hc0 phi T)
            (outerProduct qubitAnchor) b| =
        Real.sqrt (1 - Real.cos delta ^ (2 * T)) := by
    rw [binary_tv_eq_abs_true _ _ hq_theta hq_phi, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1]
    have hdiff :
        (1 + Real.sqrt (1 - Real.cos delta ^ (2 * T))) / 2 -
          (1 - Real.sqrt (1 - Real.cos delta ^ (2 * T))) / 2 =
          Real.sqrt (1 - Real.cos delta ^ (2 * T)) := by ring
    rw [hdiff, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp := actual_parallel_binary_fullcurve K3 hK3 theta phi hc0 T
  have hp_theta : parallelBinaryBornMass K3 hK3 theta phi hc0 true theta T +
      parallelBinaryBornMass K3 hK3 theta phi hc0 false theta T = 1 := by
    rw [hp.1, hp.2.2.1]
    exact successProbability_add_failureProbability r
  have hp_phi : parallelBinaryBornMass K3 hK3 theta phi hc0 true phi T +
      parallelBinaryBornMass K3 hK3 theta phi hc0 false phi T = 1 := by
    rw [hp.2.1, hp.2.2.2]
    exact failureProbability_add_successProbability r
  have htv_p :
      (1 / 2 : ℝ) * ∑ b : Bool,
        |parallelBinaryBornMass K3 hK3 theta phi hc0 b theta T -
          parallelBinaryBornMass K3 hK3 theta phi hc0 b phi T| =
        Real.sqrt (1 - Real.cos delta ^ (2 * T)) := by
    rw [binary_tv_eq_abs_true _ _ hp_theta hp_phi, hp.1, hp.2.1,
      abs_successProbability_sub_failureProbability, hpow]
  have hT_ge : 1 / delta ^ 2 ≤ (T : ℝ) := Nat.le_ceil (1 / delta ^ 2)
  have hgt := (cos_pow_two_mul_le_four_fifths delta T hdelta0 hdelta1 hT_ge).2.2.2
  exact ⟨htv_q, htv_p, hgt⟩

/-! ## 3. Strong-Bias Full Attainment Chain (`16 * delta ≤ m ≤ 1`) -/

/-- Sign value `σ_b ∈ {-1, +1}` of a returned Boolean label (`false ↦ +1`, `true ↦ -1`). -/
def signValue (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Coordinate projection `Fin T → Bool` of a chronological `FreshDeviceKraus.History T`. -/
def historyAt : {T : ℕ} → History T → Fin T → Bool
  | 0, _, i => i.elim0
  | _ + 1, (s, h), i => Fin.cases s (historyAt h) i

/-- Total signed walk displacement `S_T(h) = ∑_{i=0}^{T-1} σ_{h_i}` on `FreshDeviceKraus.History T`. -/
def signedWalkSum : (T : ℕ) → History T → ℝ
  | 0, _ => 0
  | T + 1, (s, h) => signValue s + signedWalkSum T h

/-- Product probability weight `∏_{i=0}^{T-1} p(h_i)` of a sign history `h : History T`
under independent biased signs (`false` with probability `p`, `true` with probability `1 - p`). -/
def biasedHistoryProb (p : ℝ) : (T : ℕ) → History T → ℝ
  | 0, _ => 1
  | T + 1, (s, h) => (if s then 1 - p else p) * biasedHistoryProb p T h

/-- Equivalence of `signedWalkSum T h` with the `Fin T` sum `∑ i : Fin T, signValue (historyAt h i)`. -/
theorem signedWalkSum_eq_sum_fin (T : ℕ) (h : History T) :
    signedWalkSum T h = ∑ i : Fin T, signValue (historyAt h i) := by
  induction T with
  | zero =>
      simp [signedWalkSum]
  | succ n ih =>
      rcases h with ⟨s, h⟩
      rw [Fin.sum_univ_succ]
      simp [signedWalkSum, historyAt, ih h]

/-- Equivalence of `biasedHistoryProb p T h` with the `Fin T` product
`∏ i : Fin T, if historyAt h i then 1 - p else p`. -/
theorem biasedHistoryProb_eq_prod_fin (p : ℝ) (T : ℕ) (h : History T) :
    biasedHistoryProb p T h = ∏ i : Fin T, if historyAt h i then 1 - p else p := by
  induction T with
  | zero =>
      simp [biasedHistoryProb]
  | succ n ih =>
      rcases h with ⟨s, h⟩
      rw [Fin.prod_univ_succ]
      dsimp only [biasedHistoryProb, historyAt]
      rw [ih h]
      rfl

/-- Nonnegativity of `biasedHistoryProb p T h` for `0 ≤ p ≤ 1`. -/
theorem biasedHistoryProb_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℕ) (h : History T) :
    0 ≤ biasedHistoryProb p T h := by
  induction T with
  | zero =>
      norm_num [biasedHistoryProb]
  | succ n ih =>
      rcases h with ⟨s, h⟩
      have hs : 0 ≤ (if s then 1 - p else p) := by
        cases s <;> simp [hp0, sub_nonneg.mpr hp1]
      exact mul_nonneg hs (ih h)

/-- Normalization `∑ h : History T, biasedHistoryProb p T h = 1` over all `2^T` histories. -/
theorem biasedHistoryProb_sum_eq_one (p : ℝ) (T : ℕ) :
    ∑ h : History T, biasedHistoryProb p T h = 1 := by
  induction T with
  | zero =>
      change ∑ _ : PUnit, (1 : ℝ) = 1
      simp
  | succ n ih =>
      change ∑ sh : Bool × History n,
        (if sh.1 then 1 - p else p) * biasedHistoryProb p n sh.2 = 1
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, ih]
      ring

/-- Exact first moment `E[S_T] = (2p - 1) * T` of the biased signed walk
(`fresh-device-discrimination.md` §5, line 376). -/
theorem signedWalkSum_first_moment (p : ℝ) (T : ℕ) :
    ∑ h : History T, biasedHistoryProb p T h * signedWalkSum T h =
      (2 * p - 1) * (T : ℝ) := by
  induction T with
  | zero =>
      change ∑ _ : PUnit, (1 : ℝ) * 0 = (2 * p - 1) * ((0 : ℕ) : ℝ)
      simp
  | succ n ih =>
      change ∑ sh : Bool × History n,
        ((if sh.1 then 1 - p else p) * biasedHistoryProb p n sh.2) *
          (signValue sh.1 + signedWalkSum n sh.2) =
        (2 * p - 1) * ((n + 1 : ℕ) : ℝ)
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue :
          ∑ x : History n,
            (1 - p) * biasedHistoryProb p n x * (-1 + signedWalkSum n x) =
            -(1 - p) * (∑ x : History n, biasedHistoryProb p n x) +
              (1 - p) * (∑ x : History n, biasedHistoryProb p n x * signedWalkSum n x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      have hfalse :
          ∑ x : History n,
            p * biasedHistoryProb p n x * (1 + signedWalkSum n x) =
            p * (∑ x : History n, biasedHistoryProb p n x) +
              p * (∑ x : History n, biasedHistoryProb p n x * signedWalkSum n x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      simp only [signValue, ↓reduceIte, Bool.false_eq_true]
      rw [htrue, hfalse, biasedHistoryProb_sum_eq_one p n, ih, Nat.cast_add, Nat.cast_one]
      ring

/-- Exact centered second moment (variance) `E[(S_T - (2p - 1) T)^2] = 4 * p * (1 - p) * T`
of the biased signed walk. -/
theorem signedWalkSum_variance (p : ℝ) (T : ℕ) :
    ∑ h : History T,
      biasedHistoryProb p T h * (signedWalkSum T h - (2 * p - 1) * (T : ℝ)) ^ 2 =
      4 * p * (1 - p) * (T : ℝ) := by
  induction T with
  | zero =>
      change ∑ _ : PUnit, (1 : ℝ) * (0 - (2 * p - 1) * ((0 : ℕ) : ℝ)) ^ 2 =
        4 * p * (1 - p) * ((0 : ℕ) : ℝ)
      simp
  | succ n ih =>
      change ∑ sh : Bool × History n,
        ((if sh.1 then 1 - p else p) * biasedHistoryProb p n sh.2) *
          (signValue sh.1 + signedWalkSum n sh.2 - (2 * p - 1) * ((n + 1 : ℕ) : ℝ)) ^ 2 =
        4 * p * (1 - p) * ((n + 1 : ℕ) : ℝ)
      rw [Fintype.sum_prod_type_right]
      have hinner (h : History n) :
          (∑ s : Bool,
            ((if s then 1 - p else p) * biasedHistoryProb p n h) *
              (signValue s + signedWalkSum n h - (2 * p - 1) * ((n + 1 : ℕ) : ℝ)) ^ 2) =
            4 * p * (1 - p) * biasedHistoryProb p n h +
              biasedHistoryProb p n h * (signedWalkSum n h - (2 * p - 1) * (n : ℝ)) ^ 2 := by
        rw [Fintype.sum_bool]
        simp only [signValue, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        biasedHistoryProb_sum_eq_one p n, ih, Nat.cast_add, Nat.cast_one]
      ring

/-- Universal variance upper bound `Var(S_T) = 4 * p * (1 - p) * T ≤ T`
(`fresh-device-discrimination.md` §5, line 376). -/
theorem signedWalkSum_variance_le (p : ℝ) (T : ℕ) :
    ∑ h : History T,
      biasedHistoryProb p T h * (signedWalkSum T h - (2 * p - 1) * (T : ℝ)) ^ 2 ≤
      (T : ℝ) := by
  rw [signedWalkSum_variance p T]
  have h4p : 4 * p * (1 - p) ≤ 1 := by
    have : 0 ≤ (2 * p - 1) ^ 2 := sq_nonneg (2 * p - 1)
    linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h4p (Nat.cast_nonneg T)

/-- Cauchy–Schwarz / Jensen L1-vs-L2 inequality for any finite probability distribution `w`:
`(∑ a, w a * |f a|) ^ 2 ≤ ∑ a, w a * (f a) ^ 2`. -/
theorem prob_expectation_abs_sq_le_second_moment
    {α : Type*} [Fintype α] (w f : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    (∑ a, w a * |f a|) ^ 2 ≤ ∑ a, w a * (f a) ^ 2 := by
  let μ : ℝ := ∑ a, w a * |f a|
  have hnonneg : 0 ≤ ∑ a, w a * (|f a| - μ) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (sq_nonneg _)
  have hterm (a : α) :
      w a * (|f a| - μ) ^ 2 =
        w a * (f a) ^ 2 - 2 * μ * (w a * |f a|) + μ ^ 2 * w a := by
    have hsq : |f a| ^ 2 = (f a) ^ 2 := sq_abs (f a)
    linear_combination w a * hsq
  simp_rw [hterm] at hnonneg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hw1] at hnonneg
  change 0 ≤ (∑ a, w a * (f a) ^ 2) - 2 * μ * μ + μ ^ 2 * 1 at hnonneg
  linarith

/-- Square-root form of the L1-vs-L2 deviation bound:
`∑ a, w a * |f a| ≤ sqrt (∑ a, w a * (f a) ^ 2)`. -/
theorem prob_expectation_abs_le_sqrt_second_moment
    {α : Type*} [Fintype α] (w f : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    ∑ a, w a * |f a| ≤ Real.sqrt (∑ a, w a * (f a) ^ 2) := by
  have hl1_nonneg : 0 ≤ ∑ a, w a * |f a| :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (abs_nonneg _)
  rw [← Real.sqrt_sq hl1_nonneg]
  exact Real.sqrt_le_sqrt (prob_expectation_abs_sq_le_second_moment w f hw0 hw1)

/-- L1 mean-deviation bound `E[|S_T - (2p - 1) T|] ≤ sqrt T` for the biased signed walk
(`fresh-device-discrimination.md` §5, line 384). -/
theorem signedWalkSum_l1_deviation_le_sqrt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    ∑ h : History T,
      biasedHistoryProb p T h * |signedWalkSum T h - (2 * p - 1) * (T : ℝ)| ≤
      Real.sqrt (T : ℝ) := by
  have hcs := prob_expectation_abs_le_sqrt_second_moment
    (biasedHistoryProb p T) (fun h => signedWalkSum T h - (2 * p - 1) * (T : ℝ))
    (biasedHistoryProb_nonneg p hp0 hp1 T) (biasedHistoryProb_sum_eq_one p T)
  exact hcs.trans (Real.sqrt_le_sqrt (signedWalkSum_variance_le p T))

/-- Global 1-Lipschitz inequality `|(|sin a| - |sin b|)| ≤ |sin a - sin b| ≤ |a - b|`
(`fresh-device-discrimination.md` §5, line 379). -/
theorem abs_abs_sin_sub_abs_sin_le (a b : ℝ) :
    |(|Real.sin a| - |Real.sin b|)| ≤ |Real.sin a - Real.sin b| ∧
      |Real.sin a - Real.sin b| ≤ |a - b| :=
  ⟨abs_abs_sub_abs_le_abs_sub (Real.sin a) (Real.sin b), Real.abs_sin_sub_sin_le a b⟩

/-- Pointwise lower bound on `|sin (delta * S_T(h))|` via 1-Lipschitz continuity around
the walk mean `(2p - 1) * T` (`fresh-device-discrimination.md` §5, line 383). -/
theorem abs_sin_walk_lower_bound (p delta : ℝ) (hdelta0 : 0 ≤ delta)
    (T : ℕ) (h : History T) :
    |Real.sin (delta * (2 * p - 1) * (T : ℝ))| -
        delta * |signedWalkSum T h - (2 * p - 1) * (T : ℝ)| ≤
      |Real.sin (delta * signedWalkSum T h)| := by
  let a : ℝ := delta * (2 * p - 1) * (T : ℝ)
  let b : ℝ := delta * signedWalkSum T h
  have hlip : |Real.sin a| - |Real.sin b| ≤ |a - b| :=
    (le_abs_self _).trans ((abs_abs_sin_sub_abs_sin_le a b).1.trans (abs_abs_sin_sub_abs_sin_le a b).2)
  have hab : |a - b| = delta * |signedWalkSum T h - (2 * p - 1) * (T : ℝ)| := by
    dsimp only [a, b]
    rw [show delta * (2 * p - 1) * (T : ℝ) - delta * signedWalkSum T h =
        -(delta * (signedWalkSum T h - (2 * p - 1) * (T : ℝ))) by ring,
      abs_neg, abs_mul, abs_of_nonneg hdelta0]
  linarith

/-- Elementary lower bound `5 / 6 ≤ Real.sin 1` (`fresh-device-discrimination.md` §5, line 379). -/
theorem five_sixths_le_sin_one : (5 / 6 : ℝ) ≤ Real.sin 1 := by
  have hb := abs_le.mp (Real.sin_bound (show |(1 / 2 : ℝ)| ≤ 1 by norm_num))
  have hsin_half : (731 / 1536 : ℝ) ≤ Real.sin (1 / 2) := by linarith [hb.1]
  have hcos_quarter : (31 / 32 : ℝ) ≤ Real.cos (1 / 4) := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ))
    linarith
  have hcos_half : (449 / 512 : ℝ) ≤ Real.cos (1 / 2) := by
    rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, Real.cos_two_mul]
    nlinarith
  rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num, Real.sin_two_mul]
  nlinarith

/-- For any `μ ∈ [1, 17 / 16]`, `5 / 6 ≤ Real.sin μ` (`fresh-device-discrimination.md` §5, lines 379–385). -/
theorem five_sixths_le_sin_of_mem_interval (μ : ℝ) (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 17 / 16) :
    (5 / 6 : ℝ) ≤ Real.sin μ := by
  have hdiff : Real.sin μ - Real.sin 1 =
      2 * Real.sin ((μ - 1) / 2) * Real.cos ((μ + 1) / 2) :=
    Real.sin_sub_sin μ 1
  have hsin_nonneg : 0 ≤ Real.sin ((μ - 1) / 2) := by
    have h0 : 0 ≤ (μ - 1) / 2 := by linarith
    have h1 : (μ - 1) / 2 ≤ 1 := by linarith
    rcases eq_or_lt_of_le h0 with h_eq | h_pos
    · rw [← h_eq, Real.sin_zero]
    · exact le_of_lt (Real.sin_pos_of_pos_of_le_one h_pos h1)
  have hcos_quarter : (3 / 4 : ℝ) ≤ Real.cos ((μ + 1) / 4) := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := (μ + 1) / 4)
    have hq_pos : 0 ≤ (μ + 1) / 4 := by linarith
    have hq_le : (μ + 1) / 4 ≤ 33 / 64 := by linarith
    have hsq : ((μ + 1) / 4) ^ 2 ≤ (33 / 64 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hq_pos hq_le 2
    linarith
  have hcos_nonneg : 0 ≤ Real.cos ((μ + 1) / 2) := by
    rw [show (μ + 1) / 2 = 2 * ((μ + 1) / 4) by ring, Real.cos_two_mul]
    nlinarith
  have hprod_nonneg : 0 ≤ 2 * Real.sin ((μ - 1) / 2) * Real.cos ((μ + 1) / 2) := by
    positivity
  linarith [five_sixths_le_sin_one]

/-- Complete strong-bias single-probe attainment theorem
(`fresh-device-discrimination.md` §5, lines 370–392 & `R56.md` §9, lines 773–799):
for `0 ≤ p ≤ 1`, `m = |2p - 1|`, `0 < delta`, and `16 * delta ≤ m`, taking
`T = Nat.ceil (1 / (m * delta))` guarantees:
- `1 / (m * delta) ≤ T ≤ 2 / (m * delta) = 2 * min (1 / delta^2) (1 / (m * delta))`,
- `(5 / 6 : ℝ) - sqrt (delta / m + delta^2) ≤ ∑ h : History T, biasedHistoryProb p T h * |sin (delta * signedWalkSum T h)|`,
- `25 / 48 < ∑ h : History T, biasedHistoryProb p T h * |sin (delta * signedWalkSum T h)|`, and
- `1 / 3 < ∑ h : History T, biasedHistoryProb p T h * |sin (delta * signedWalkSum T h)|`. -/
theorem strong_bias_walk_expectation_gt_one_third
    (p delta : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdelta0 : 0 < delta) (hstrong : 16 * delta ≤ |2 * p - 1|) :
    let m : ℝ := |2 * p - 1|
    let T : ℕ := Nat.ceil (1 / (m * delta))
    let D : ℝ := ∑ h : History T,
      biasedHistoryProb p T h * |Real.sin (delta * signedWalkSum T h)|
    1 / (m * delta) ≤ (T : ℝ) ∧
      (T : ℝ) ≤ 2 / (m * delta) ∧
      2 / (m * delta) ≤ 32 * min (1 / delta ^ 2) (1 / (m * delta)) ∧
      (5 / 6 : ℝ) - Real.sqrt (delta / m + delta ^ 2) ≤ D ∧
      (25 / 48 : ℝ) < D ∧
      (1 / 3 : ℝ) < D := by
  dsimp only
  let m : ℝ := |2 * p - 1|
  let T : ℕ := Nat.ceil (1 / (m * delta))
  let D : ℝ := ∑ h : History T,
    biasedHistoryProb p T h * |Real.sin (delta * signedWalkSum T h)|
  have hm_le_one : m ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm_pos : 0 < m := by linarith
  have hmd_pos : 0 < m * delta := mul_pos hm_pos hdelta0
  have hdelta_le : delta ≤ 1 / 16 := by linarith
  have hmd_le : m * delta ≤ 1 / 16 := by nlinarith
  have hT_ge : 1 / (m * delta) ≤ (T : ℝ) := Nat.le_ceil (1 / (m * delta))
  have hT_lt : (T : ℝ) < 1 / (m * delta) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hone_le_inv : 1 ≤ 1 / (m * delta) := by
    rw [le_div_iff₀ hmd_pos]
    linarith
  have h2div : 2 / (m * delta) = 1 / (m * delta) + 1 / (m * delta) := by ring
  have hT_le_two : (T : ℝ) ≤ 2 / (m * delta) := by linarith
  have hmin_eq : min (1 / delta ^ 2) (1 / (m * delta)) = 1 / (m * delta) := by
    apply min_eq_right
    have hdelta2_pos : 0 < delta ^ 2 := sq_pos_of_pos hdelta0
    rw [div_le_div_iff₀ hmd_pos hdelta2_pos]
    nlinarith
  have h32_min : 2 / (m * delta) ≤ 32 * min (1 / delta ^ 2) (1 / (m * delta)) := by
    rw [hmin_eq]
    have hpos : 0 ≤ 1 / (m * delta) := by positivity
    have hid : 32 * (1 / (m * delta)) - 2 / (m * delta) = 30 * (1 / (m * delta)) := by ring
    linarith
  let μ : ℝ := m * delta * (T : ℝ)
  have hμ1 : 1 ≤ μ := by
    dsimp only [μ]
    have := mul_le_mul_of_nonneg_left hT_ge (le_of_lt hmd_pos)
    rwa [mul_one_div_cancel (ne_of_gt hmd_pos)] at this
  have hμ2 : μ ≤ 17 / 16 := by
    dsimp only [μ]
    have := mul_lt_mul_of_pos_left hT_lt hmd_pos
    rw [mul_add, mul_one_div_cancel (ne_of_gt hmd_pos), mul_one] at this
    linarith
  have hsin_μ_eq : |Real.sin (delta * (2 * p - 1) * (T : ℝ))| = Real.sin μ := by
    have habs_arg : |delta * (2 * p - 1) * (T : ℝ)| = μ := by
      dsimp only [μ, m]
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      rw [abs_mul, abs_mul, abs_of_pos hdelta0, abs_of_nonneg hT0]
      ring
    have habs_sin (x : ℝ) : |Real.sin x| = |Real.sin (|x|)| := by
      rcases abs_choice x with h | h
      · rw [h]
      · rw [h, Real.sin_neg, abs_neg]
    have hsin_nonneg : 0 ≤ Real.sin μ :=
      le_trans (by norm_num) (five_sixths_le_sin_of_mem_interval μ hμ1 hμ2)
    rw [habs_sin, habs_arg, abs_of_nonneg hsin_nonneg]
  have hpointwise (h : History T) :
      biasedHistoryProb p T h *
          (|Real.sin (delta * (2 * p - 1) * (T : ℝ))| -
            delta * |signedWalkSum T h - (2 * p - 1) * (T : ℝ)|) ≤
        biasedHistoryProb p T h * |Real.sin (delta * signedWalkSum T h)| :=
    mul_le_mul_of_nonneg_left
      (abs_sin_walk_lower_bound p delta (le_of_lt hdelta0) T h)
      (biasedHistoryProb_nonneg p hp0 hp1 T h)
  have hsum_low :
      |Real.sin (delta * (2 * p - 1) * (T : ℝ))| -
          delta * (∑ h : History T,
            biasedHistoryProb p T h * |signedWalkSum T h - (2 * p - 1) * (T : ℝ)|) ≤ D := by
    have hsum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hpointwise h
    have hlhs :
        (∑ h : History T,
          biasedHistoryProb p T h *
            (|Real.sin (delta * (2 * p - 1) * (T : ℝ))| -
              delta * |signedWalkSum T h - (2 * p - 1) * (T : ℝ)|)) =
          |Real.sin (delta * (2 * p - 1) * (T : ℝ))| * (∑ h : History T, biasedHistoryProb p T h) -
            delta * (∑ h : History T,
              biasedHistoryProb p T h * |signedWalkSum T h - (2 * p - 1) * (T : ℝ)|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    rw [hlhs, biasedHistoryProb_sum_eq_one p T, mul_one] at hsum
    exact hsum
  have hl1 := signedWalkSum_l1_deviation_le_sqrt p hp0 hp1 T
  have hdelta_l1 :
      delta * (∑ h : History T,
          biasedHistoryProb p T h * |signedWalkSum T h - (2 * p - 1) * (T : ℝ)|) ≤
        delta * Real.sqrt (T : ℝ) :=
    mul_le_mul_of_nonneg_left hl1 (le_of_lt hdelta0)
  have hdelta_sqrtT : delta * Real.sqrt (T : ℝ) ≤ Real.sqrt (delta / m + delta ^ 2) := by
    have h1 : delta ^ 2 * (T : ℝ) ≤ delta / m + delta ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hT_lt) (le_of_lt (sq_pos_of_pos hdelta0))
      have hdiv_eq : delta ^ 2 * (1 / (m * delta)) = delta / m := by
        have hd_ne : delta ≠ 0 := ne_of_gt hdelta0
        have hm_ne : m ≠ 0 := ne_of_gt hm_pos
        field_simp [hd_ne, hm_ne]
      linarith
    calc
      delta * Real.sqrt (T : ℝ) = Real.sqrt (delta ^ 2) * Real.sqrt (T : ℝ) := by
        rw [Real.sqrt_sq (le_of_lt hdelta0)]
      _ = Real.sqrt (delta ^ 2 * (T : ℝ)) :=
        (Real.sqrt_mul (sq_nonneg delta) (T : ℝ)).symm
      _ ≤ Real.sqrt (delta / m + delta ^ 2) := Real.sqrt_le_sqrt h1
  have hsin_μ_ge : (5 / 6 : ℝ) ≤ |Real.sin (delta * (2 * p - 1) * (T : ℝ))| := by
    rw [hsin_μ_eq]
    exact five_sixths_le_sin_of_mem_interval μ hμ1 hμ2
  have hD_lower : (5 / 6 : ℝ) - Real.sqrt (delta / m + delta ^ 2) ≤ D := by
    linarith [hsum_low, hdelta_l1, hdelta_sqrtT, hsin_μ_ge]
  have hstrong_num := biased_strong_regime_tv_gt_one_third delta m hdelta0 hm_le_one hstrong
  exact ⟨hT_ge, hT_le_two, h32_min, hD_lower,
    lt_of_lt_of_le hstrong_num.2 hD_lower,
    lt_trans hstrong_num.1 (lt_of_lt_of_le hstrong_num.2 hD_lower)⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiasedOrder
