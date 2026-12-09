import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCPCompilation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiased
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Hilbert-Space Original-Amplitude Minimax Consumer and Mixed-Ensemble TV Bounds

This module completes two consumer bridges for the fresh sign-labeled device model
(`fresh-device-discrimination.md` §1, lines 77–95):

1. **Explicit Original-Amplitude Operator Construction on `Fin (3 + n)` (Gap D)**:
   On the actual data space `Fin (3 + n)` with anchor
   `freshAnchor n = frame n *ᵥ anchor` (the `0`-th computational basis vector `e_0`)
   and rank-1 coordinate-`0` orthogonal projector `freshProjector n`, we construct the
   explicit full-space calibration unitary `freshCalibrationK n a0 b0` acting as the
   reflection `!![a0, b0; b0, -a0]` on coordinates `0, 1` and as the identity on all
   coordinates `i ≥ 2`. Applying the actual `Fin (3 + n)` ordinary oracle
   `ordinaryOracle n (freshCalibrationK n a0 b0) eta` to `freshAnchor n` and projecting
   with `freshProjector n` yields `(a0 * cos eta + b0 * sin eta) • freshAnchor n`, whose
   Euclidean L2 norm is literally `|freshModelAmplitude a0 b0 eta|`. Combining this
   operator realization with `cp_protocol_fresh_device_tv_bound`,
   `actual_reference_run_instrument_tv`, and `fresh_device_interior_amplitude_minimax_lower`
   yields the end-to-end Hilbert-space interior-amplitude minimax query lower bound
   `T ≥ 1 / (36 * u^2) = b0^2 / (576 * eps^2)`.

2. **Convex Mixture / Finite-Ensemble Mixed Initial State `Instrument` TV Bounds (Gap E)**:
   For any finite ensemble index type `S`, probability weights `w : S → ℝ` (`w s ≥ 0`,
   `∑ s, w s = 1`), and family of pure-state runs (both reference runs `queryRun` and
   Kraus-interleaved `cpRun` / `cpRun2`), the ensemble-averaged output distribution
   (equivalently, the output distribution of the mixed state `∑ s, (w s : ℂ) • ρ s`)
   under any terminal `Instrument O D E` obeys the exact variational-distance upper bound
   `sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)` on `Fin (3 + n)` and
   `sqrt (1 - cos (phi - theta) ^ (2 * T))` on `Fin 2`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAmplitudeConsumer

open Matrix
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open FreshDeviceFeedback FreshDeviceArbitraryDimension FreshDeviceDimensionAttainment
open FreshDeviceTraceNorm FreshDeviceCPCompilation FreshDeviceBiased
open scoped BigOperators Kronecker InnerProductSpace

/-! ## 1. Explicit Original-Amplitude Operator Construction on `Fin (3 + n)` -/

/-- The canonical initial anchor vector `e_0` in `Fin (3 + n)`, embedded from the
three-dimensional anchor `![1, 0, 0]` via the isometric frame `frame n`. -/
def freshAnchor (n : ℕ) : Fin (3 + n) → ℂ :=
  FreshDeviceDimensionAttainment.frame n *ᵥ FreshDeviceFeedback.anchor

/-- Explicit coordinate formula for `freshAnchor n`: `1` at index `0` and `0` elsewhere. -/
theorem freshAnchor_apply (n : ℕ) (i : Fin (3 + n)) :
    freshAnchor n i = if i = 0 then 1 else 0 := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · have hcast : (Fin.castAdd n k = (0 : Fin (3 + n))) ↔ k = 0 :=
      ⟨fun h => Fin.ext (congrArg (Fin.val : Fin (3 + n) → ℕ) h), fun h => h ▸ rfl⟩
    simp only [freshAnchor, Matrix.mulVec, dotProduct,
      FreshDeviceDimensionAttainment.frame_left, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hcast]
    fin_cases k <;> rfl
  · have hne : Fin.natAdd 3 k ≠ (0 : Fin (3 + n)) := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    rw [if_neg hne, freshAnchor, Matrix.mulVec, dotProduct]
    simp [FreshDeviceDimensionAttainment.frame_right]

/-- The `0`-th coordinate of `frame n *ᵥ v` is `v 0`. -/
theorem frame_mulVec_zero (n : ℕ) (v : Fin 3 → ℂ) :
    (FreshDeviceDimensionAttainment.frame n *ᵥ v) 0 = v 0 := by
  have h0 : (0 : Fin (3 + n)) = Fin.castAdd n 0 := rfl
  rw [h0, Matrix.mulVec, dotProduct]
  simp [FreshDeviceDimensionAttainment.frame_left]

/-- The anchor `freshAnchor n` has unit Euclidean L2 norm on `Fin (3 + n)`. -/
theorem freshAnchor_euclidean_norm (n : ℕ) :
    ‖WithLp.toLp 2 (freshAnchor n)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (freshAnchor n)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin (3 + n), ‖freshAnchor n i‖ ^ 2) = 1
    rw [Finset.sum_eq_single (0 : Fin (3 + n))]
    · simp [freshAnchor_apply]
    · intro i _ hi
      simp [freshAnchor_apply, hi]
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin (3 + n))) h0
  nlinarith [norm_nonneg (WithLp.toLp 2 (freshAnchor n))]

/-- Rank-1 orthogonal projector onto coordinate `0` in `Fin (3 + n)`. -/
def freshProjector (n : ℕ) : Matrix (Fin (3 + n)) (Fin (3 + n)) ℂ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

@[simp]
theorem freshProjector_apply (n : ℕ) (i j : Fin (3 + n)) :
    freshProjector n i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- `freshProjector n` is Hermitian. -/
theorem freshProjector_conjTranspose (n : ℕ) :
    (freshProjector n)ᴴ = freshProjector n := by
  ext i j
  simp only [freshProjector, Matrix.conjTranspose_apply]
  by_cases h : j = 0 ∧ i = 0
  · obtain ⟨hj, hi⟩ := h
    simp [hj, hi]
  · have h' : ¬(i = 0 ∧ j = 0) := fun ⟨hi, hj⟩ => h ⟨hj, hi⟩
    simp [h, h']

/-- `freshProjector n` is idempotent. -/
theorem freshProjector_mul_self (n : ℕ) :
    freshProjector n * freshProjector n = freshProjector n := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (3 + n))]
  · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [freshProjector, hi, hj]
  · intro k _ hk
    simp [freshProjector, hk]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin (3 + n))) h0

/-- Applying `freshProjector n` to any vector `x` extracts its `0`-th coordinate along
`freshAnchor n`. -/
theorem freshProjector_mulVec (n : ℕ) (x : Fin (3 + n) → ℂ) :
    freshProjector n *ᵥ x = x 0 • freshAnchor n := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (3 + n))]
  · by_cases hi : i = 0 <;> simp [freshProjector, freshAnchor_apply, hi]
  · intro j _ hj
    simp [freshProjector, hj]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin (3 + n))) h0

/-- Three-dimensional calibration reflection `K_3(a0, b0)` acting as `!![a0, b0; b0, -a0]`
on coordinates `0, 1` and as `1` on coordinate `2`. -/
def freshCalibrationK3 (a0 b0 : ℝ) : M3 :=
  !![(a0 : ℂ), (b0 : ℂ), 0;
     (b0 : ℂ), -(a0 : ℂ), 0;
     0, 0, 1]

/-- Full-space calibration matrix `freshCalibrationK n a0 b0` on `Fin (3 + n)`:
acts as `!![a0, b0; b0, -a0]` on coordinates `0, 1` and as the identity `1` on all
coordinates `i ≥ 2`. -/
def freshCalibrationK (n : ℕ) (a0 b0 : ℝ) : FreshDeviceArbitraryDimension.M n :=
  FreshDeviceArbitraryDimension.block n (freshCalibrationK3 a0 b0) 1

theorem freshCalibrationK3_conjTranspose (a0 b0 : ℝ) :
    (freshCalibrationK3 a0 b0)ᴴ = freshCalibrationK3 a0 b0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freshCalibrationK3, Matrix.conjTranspose_apply]

theorem freshCalibrationK3_mul_self (a0 b0 : ℝ) (hab : a0 ^ 2 + b0 ^ 2 = 1) :
    freshCalibrationK3 a0 b0 * freshCalibrationK3 a0 b0 = 1 := by
  have habC : (a0 : ℂ) ^ 2 + (b0 : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freshCalibrationK3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two]
  · linear_combination habC
  · ring
  · ring
  · linear_combination habC

/-- `freshCalibrationK n a0 b0` is Hermitian. -/
theorem freshCalibrationK_conjTranspose (n : ℕ) (a0 b0 : ℝ) :
    (freshCalibrationK n a0 b0)ᴴ = freshCalibrationK n a0 b0 := by
  rw [freshCalibrationK, FreshDeviceArbitraryDimension.block_star,
    freshCalibrationK3_conjTranspose, Matrix.conjTranspose_one]

/-- `freshCalibrationK n a0 b0` is an involution whenever `a0 ^ 2 + b0 ^ 2 = 1`. -/
theorem freshCalibrationK_mul_self (n : ℕ) (a0 b0 : ℝ) (hab : a0 ^ 2 + b0 ^ 2 = 1) :
    freshCalibrationK n a0 b0 * freshCalibrationK n a0 b0 = 1 := by
  rw [freshCalibrationK, FreshDeviceArbitraryDimension.block_mul,
    freshCalibrationK3_mul_self a0 b0 hab, one_mul,
    FreshDeviceArbitraryDimension.block_one]

/-- `freshCalibrationK n a0 b0` belongs to `Matrix.unitaryGroup (Fin (3 + n)) ℂ`
whenever `a0 ^ 2 + b0 ^ 2 = 1`. -/
theorem freshCalibrationK_unitary (n : ℕ) (a0 b0 : ℝ) (hab : a0 ^ 2 + b0 ^ 2 = 1) :
    freshCalibrationK n a0 b0 ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    freshCalibrationK_conjTranspose, freshCalibrationK_mul_self n a0 b0 hab]

/-- Explicit action of `freshCalibrationK n a0 b0` on the embedded three-frame. -/
theorem freshCalibrationK_frame (n : ℕ) (a0 b0 : ℝ) :
    freshCalibrationK n a0 b0 * FreshDeviceDimensionAttainment.frame n =
      FreshDeviceDimensionAttainment.frame n * freshCalibrationK3 a0 b0 :=
  FreshDeviceDimensionAttainment.block_frame n (freshCalibrationK3 a0 b0) 1

/-- Explicit action of the `Fin (3 + n)` ordinary oracle with calibration `freshCalibrationK`
on the embedded three-frame. -/
theorem ordinaryOracle_freshCalibrationK_frame (n : ℕ) (a0 b0 eta : ℝ) :
    FreshDeviceArbitraryDimension.ordinaryOracle n (freshCalibrationK n a0 b0) eta *
      FreshDeviceDimensionAttainment.frame n =
      FreshDeviceDimensionAttainment.frame n *
        (freshCalibrationK3 a0 b0 * rotation3 eta) := by
  unfold FreshDeviceArbitraryDimension.ordinaryOracle freshCalibrationK
    FreshDeviceArbitraryDimension.rotation
  rw [FreshDeviceArbitraryDimension.block_mul, one_mul,
    FreshDeviceDimensionAttainment.block_frame]

/-- Action of the `Fin 3` calibrated oracle `freshCalibrationK3 a0 b0 * rotation3 eta`
on `anchor = ![1, 0, 0]`. -/
theorem ordinaryOracle3_freshCalibrationK3_anchor (a0 b0 eta : ℝ) :
    (freshCalibrationK3 a0 b0 * rotation3 eta) *ᵥ FreshDeviceFeedback.anchor =
      ![(a0 * Real.cos eta + b0 * Real.sin eta : ℂ),
        (b0 * Real.cos eta - a0 * Real.sin eta : ℂ), 0] := by
  ext i
  fin_cases i <;>
    (simp [freshCalibrationK3, rotation3, FreshDeviceFeedback.anchor,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

/-- Action of the `Fin (3 + n)` ordinary oracle `ordinaryOracle n (freshCalibrationK n a0 b0) eta`
on `freshAnchor n`. -/
theorem ordinaryOracle_freshCalibrationK_anchor (n : ℕ) (a0 b0 eta : ℝ) :
    FreshDeviceArbitraryDimension.ordinaryOracle n (freshCalibrationK n a0 b0) eta *ᵥ
      freshAnchor n =
    FreshDeviceDimensionAttainment.frame n *ᵥ
      ![(a0 * Real.cos eta + b0 * Real.sin eta : ℂ),
        (b0 * Real.cos eta - a0 * Real.sin eta : ℂ), 0] := by
  unfold freshAnchor
  rw [Matrix.mulVec_mulVec, ordinaryOracle_freshCalibrationK_frame,
    ← Matrix.mulVec_mulVec, ordinaryOracle3_freshCalibrationK3_anchor]

/-- Applying the actual `Fin (3 + n)` ordinary oracle with `freshCalibrationK n a0 b0` to
`freshAnchor n`, followed by `freshProjector n`, produces the exact vector
`(a0 * cos eta + b0 * sin eta : ℂ) • freshAnchor n`. -/
theorem freshProjector_ordinaryOracle_anchor (n : ℕ) (a0 b0 eta : ℝ) :
    freshProjector n *ᵥ
      (FreshDeviceArbitraryDimension.ordinaryOracle n (freshCalibrationK n a0 b0) eta *ᵥ
        freshAnchor n) =
    (a0 * Real.cos eta + b0 * Real.sin eta : ℂ) • freshAnchor n := by
  rw [freshProjector_mulVec, ordinaryOracle_freshCalibrationK_anchor,
    frame_mulVec_zero]
  rfl

/-- Equivalent statement in terms of `freshModelAmplitude a0 b0 eta`. -/
theorem freshProjector_ordinaryOracle_anchor_eq_modelAmplitude (n : ℕ) (a0 b0 eta : ℝ) :
    freshProjector n *ᵥ
      (FreshDeviceArbitraryDimension.ordinaryOracle n (freshCalibrationK n a0 b0) eta *ᵥ
        freshAnchor n) =
    (FreshDeviceBiased.freshModelAmplitude a0 b0 eta : ℂ) • freshAnchor n := by
  rw [freshProjector_ordinaryOracle_anchor, FreshDeviceBiased.freshModelAmplitude]
  push_cast
  rfl

/-- True Hilbert-space L2 original amplitude `‖Π U_η v_0‖_2` on `Fin (3 + n)`. -/
def freshTrueAmplitude (n : ℕ) (a0 b0 eta : ℝ) : ℝ :=
  ‖WithLp.toLp 2 (freshProjector n *ᵥ
    (FreshDeviceArbitraryDimension.ordinaryOracle n (freshCalibrationK n a0 b0) eta *ᵥ
      freshAnchor n))‖

/-- The Euclidean L2 norm of the projected oracle state on `Fin (3 + n)` equals
`|freshModelAmplitude a0 b0 eta|`. -/
theorem freshTrueAmplitude_eq_abs_modelAmplitude (n : ℕ) (a0 b0 eta : ℝ) :
    ‖WithLp.toLp 2 (freshProjector n *ᵥ
      (FreshDeviceArbitraryDimension.ordinaryOracle n (freshCalibrationK n a0 b0) eta *ᵥ
        freshAnchor n))‖ =
      |FreshDeviceBiased.freshModelAmplitude a0 b0 eta| := by
  rw [freshProjector_ordinaryOracle_anchor_eq_modelAmplitude]
  change ‖(FreshDeviceBiased.freshModelAmplitude a0 b0 eta : ℂ) •
    WithLp.toLp 2 (freshAnchor n)‖ = _
  rw [norm_smul, freshAnchor_euclidean_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Whenever `0 ≤ freshModelAmplitude a0 b0 eta`, the true Hilbert-space L2 amplitude
equals `freshModelAmplitude a0 b0 eta`. -/
theorem freshTrueAmplitude_eq_modelAmplitude_of_nonneg (n : ℕ) (a0 b0 eta : ℝ)
    (hamp : 0 ≤ FreshDeviceBiased.freshModelAmplitude a0 b0 eta) :
    ‖WithLp.toLp 2 (freshProjector n *ᵥ
      (FreshDeviceArbitraryDimension.ordinaryOracle n (freshCalibrationK n a0 b0) eta *ᵥ
        freshAnchor n))‖ =
      FreshDeviceBiased.freshModelAmplitude a0 b0 eta := by
  rw [freshTrueAmplitude_eq_abs_modelAmplitude, abs_of_nonneg hamp]

/-! ## 2. End-to-End Hilbert-Space Interior-Amplitude Minimax Lower Bounds -/

/-- Midpoint calibration parameters `a0 = (alpha + beta) / 2` and `b0 = sqrt (1 - a0^2)`
satisfy `a0 ^ 2 + b0 ^ 2 = 1` for any interior promise `0 < alpha < beta < 1`. -/
theorem midpoint_calibration_sq_sum {alpha beta : ℝ}
    (halpha : 0 < alpha) (hab : alpha < beta) (hbeta : beta < 1) :
    ((alpha + beta) / 2) ^ 2 +
      (Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)) ^ 2 = 1 := by
  have ha0_pos : 0 < (alpha + beta) / 2 := by linarith
  have ha0_lt1 : (alpha + beta) / 2 < 1 := by linarith
  have hrad : 0 ≤ 1 - ((alpha + beta) / 2) ^ 2 := by nlinarith
  rw [Real.sq_sqrt hrad]
  ring

/-- For any interior promise `0 < alpha < beta < 1`, the midpoint calibration matrix
`freshCalibrationK n a0 b0` is a unitary matrix on `Fin (3 + n)`. -/
theorem freshCalibrationK_midpoint_unitary (n : ℕ) {alpha beta : ℝ}
    (halpha : 0 < alpha) (hab : alpha < beta) (hbeta : beta < 1) :
    freshCalibrationK n ((alpha + beta) / 2)
      (Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)) ∈
      Matrix.unitaryGroup (Fin (3 + n)) ℂ :=
  freshCalibrationK_unitary n _ _ (midpoint_calibration_sq_sum halpha hab hbeta)

/-- For any interior promise `0 < alpha < beta < 1` and accuracy
`0 < eps ≤ b0 * (beta - alpha) / 16`, the angle separation `2 * u` with `u = 4 * eps / b0`
has nonnegative cosine `0 ≤ cos (u - (-u))`. -/
theorem cos_two_u_nonneg {alpha beta eps : ℝ}
    (halpha : 0 < alpha) (hab : alpha < beta) (hbeta : beta < 1)
    (heps0 : 0 < eps)
    (heps_bound : eps ≤ Real.sqrt (1 - ((alpha + beta) / 2) ^ 2) * (beta - alpha) / 16) :
    let a0 : ℝ := (alpha + beta) / 2
    let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
    let u : ℝ := 4 * eps / b0
    0 ≤ Real.cos (u - -u) := by
  dsimp only
  let a0 : ℝ := (alpha + beta) / 2
  let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
  let u : ℝ := 4 * eps / b0
  have ha0_pos : 0 < a0 := by dsimp [a0]; linarith
  have ha0_lt1 : a0 < 1 := by dsimp [a0]; linarith
  have hb0_pos : 0 < b0 := Real.sqrt_pos.mpr (by nlinarith)
  have hu_pos : 0 < u := div_pos (by linarith) hb0_pos
  have hu_le_diff : u ≤ (beta - alpha) / 4 := by
    rw [div_le_iff₀ hb0_pos]
    linarith [heps_bound]
  have hu_le_quarter : u ≤ 1 / 4 := by linarith
  have hcos := Real.one_sub_sq_div_two_le_cos (x := u - -u)
  have hsq : (u - -u) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
  linarith

/-- End-to-end Hilbert-space interior-amplitude minimax lower bound for general
Kraus-interleaved CP protocols (`cpRun`) on `Fin (3 + n)` (`fresh-device-discrimination.md` §1,
lines 77–95):
for any `n : ℕ`, interior promise `0 < alpha < beta < 1`, `a0 = (alpha + beta) / 2`,
`b0 = sqrt (1 - a0^2)`, target accuracy `0 < eps ≤ b0 * (beta - alpha) / 16`, `u = 4 * eps / b0`,
any finite reference `R`, Kraus label type `L`, outcome type `O`, intermediate complete
Kraus families `M`, common isometric controls `control`, unit initial state `initial`,
and terminal `Instrument O D E`:
1. `freshCalibrationK n a0 b0 ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ`,
2. the true Hilbert-space L2 amplitudes `freshTrueAmplitude n a0 b0 (±u)` equal
   `freshModelAmplitude a0 b0 (±u)`, both lie in `[alpha, beta]`, and differ by `> 2 * eps`
   (so no estimate `ahat` is within `eps` of both),
3. if the terminal `Instrument` on the `T`-query `cpRun` achieves total variation distance
   `≥ 1/3` between `eta = -u` and `eta = u`, then
   `1 / (36 * u^2) ≤ T` and `b0^2 / (576 * eps^2) ≤ T`. -/
theorem actual_cp_protocol_interior_amplitude_minimax_lower
    (R L O : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O]
    (n D E T : ℕ) (alpha beta eps ahat : ℝ)
    (halpha : 0 < alpha) (hab : alpha < beta) (hbeta : beta < 1)
    (heps0 : 0 < eps)
    (heps_bound : eps ≤ Real.sqrt (1 - ((alpha + beta) / 2) ^ 2) * (beta - alpha) / 16)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L (3 + n) step →ₗᵢ[ℂ] CPSpace R L (3 + n) step)
    (initial : CPSpace R L (3 + n) 0) (hnorm : ‖initial‖ = 1)
    (e : CPFlagIndex (Fin (3 + n) × R) L T ≃ Fin D) (I : Instrument O D E)
    (htv : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (cpRun R L n
            (freshCalibrationK n ((alpha + beta) / 2)
              (Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)))
            (freshCalibrationK_midpoint_unitary n halpha hab hbeta)
            (-(4 * eps / Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)))
            M hM control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (cpRun R L n
            (freshCalibrationK n ((alpha + beta) / 2)
              (Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)))
            (freshCalibrationK_midpoint_unitary n halpha hab hbeta)
            (4 * eps / Real.sqrt (1 - ((alpha + beta) / 2) ^ 2))
            M hM control initial T).ofLp)) o|) :
    let a0 : ℝ := (alpha + beta) / 2
    let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
    let u : ℝ := 4 * eps / b0
    freshCalibrationK n a0 b0 ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ ∧
      freshTrueAmplitude n a0 b0 u = freshModelAmplitude a0 b0 u ∧
      freshTrueAmplitude n a0 b0 (-u) = freshModelAmplitude a0 b0 (-u) ∧
      alpha ≤ freshTrueAmplitude n a0 b0 u ∧
      freshTrueAmplitude n a0 b0 u ≤ beta ∧
      alpha ≤ freshTrueAmplitude n a0 b0 (-u) ∧
      freshTrueAmplitude n a0 b0 (-u) ≤ beta ∧
      2 * eps < freshTrueAmplitude n a0 b0 u - freshTrueAmplitude n a0 b0 (-u) ∧
      ¬(|ahat - freshTrueAmplitude n a0 b0 u| ≤ eps ∧
        |ahat - freshTrueAmplitude n a0 b0 (-u)| ≤ eps) ∧
      1 / (36 * u ^ 2) ≤ (T : ℝ) ∧
      b0 ^ 2 / (576 * eps ^ 2) ≤ (T : ℝ) := by
  dsimp only
  let a0 : ℝ := (alpha + beta) / 2
  let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
  let u : ℝ := 4 * eps / b0
  have hK : freshCalibrationK n a0 b0 ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ :=
    freshCalibrationK_midpoint_unitary n halpha hab hbeta
  have hc0 : 0 ≤ Real.cos (u - -u) :=
    cos_two_u_nonneg halpha hab hbeta heps0 heps_bound
  have hupper := cp_protocol_fresh_device_tv_bound R L O n D E
    (freshCalibrationK n a0 b0) hK (-u) u hc0 M hM control initial hnorm T e I
  have hcurve : (1 / 3 : ℝ) ≤ Real.sqrt (1 - (overlapFloor (Real.cos (u - -u)) T) ^ 2) :=
    htv.trans hupper
  have hbase := fresh_device_interior_amplitude_minimax_lower
    alpha beta eps ahat T halpha hab hbeta heps0 heps_bound hcurve
  dsimp only at hbase
  rcases hbase with ⟨hpos_ge, hpos_le, hneg_ge, hneg_le, hdiff, hno_est, hT1, hT2⟩
  have htrue_pos : freshTrueAmplitude n a0 b0 u = freshModelAmplitude a0 b0 u :=
    freshTrueAmplitude_eq_modelAmplitude_of_nonneg n a0 b0 u (by linarith)
  have htrue_neg : freshTrueAmplitude n a0 b0 (-u) = freshModelAmplitude a0 b0 (-u) :=
    freshTrueAmplitude_eq_modelAmplitude_of_nonneg n a0 b0 (-u) (by linarith)
  refine ⟨hK, htrue_pos, htrue_neg, ?_, ?_, ?_, ?_, ?_, ?_, hT1, hT2⟩
  · rwa [htrue_pos]
  · rwa [htrue_pos]
  · rwa [htrue_neg]
  · rwa [htrue_neg]
  · rwa [htrue_pos, htrue_neg]
  · rwa [htrue_pos, htrue_neg]

/-- Reference-run (`queryRun`) specialization of the end-to-end Hilbert-space interior-amplitude
minimax lower bound on `Fin (3 + n)`, directly consuming
`FreshDeviceTraceNorm.actual_reference_run_instrument_tv`. -/
theorem actual_reference_run_interior_amplitude_minimax_lower
    (R O : Type) [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (n D E T : ℕ) (alpha beta eps ahat : ℝ)
    (halpha : 0 < alpha) (hab : alpha < beta) (hbeta : beta < 1)
    (heps0 : 0 < eps)
    (heps_bound : eps ≤ Real.sqrt (1 - ((alpha + beta) / 2) ^ 2) * (beta - alpha) / 16)
    (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
    (initial : Space R (3 + n) 0) (hnorm : ‖initial‖ = 1)
    (e : FlagIndex (Fin (3 + n) × R) T ≃ Fin D) (I : Instrument O D E)
    (htv : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (queryRun (FreshDeviceArbitraryDimension.queryIso R n
            (freshCalibrationK n ((alpha + beta) / 2)
              (Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)))
            (freshCalibrationK_midpoint_unitary n halpha hab hbeta)
            (-(4 * eps / Real.sqrt (1 - ((alpha + beta) / 2) ^ 2))))
            control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (queryRun (FreshDeviceArbitraryDimension.queryIso R n
            (freshCalibrationK n ((alpha + beta) / 2)
              (Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)))
            (freshCalibrationK_midpoint_unitary n halpha hab hbeta)
            (4 * eps / Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)))
            control initial T).ofLp)) o|) :
    let a0 : ℝ := (alpha + beta) / 2
    let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
    let u : ℝ := 4 * eps / b0
    freshCalibrationK n a0 b0 ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ ∧
      freshTrueAmplitude n a0 b0 u = freshModelAmplitude a0 b0 u ∧
      freshTrueAmplitude n a0 b0 (-u) = freshModelAmplitude a0 b0 (-u) ∧
      alpha ≤ freshTrueAmplitude n a0 b0 u ∧
      freshTrueAmplitude n a0 b0 u ≤ beta ∧
      alpha ≤ freshTrueAmplitude n a0 b0 (-u) ∧
      freshTrueAmplitude n a0 b0 (-u) ≤ beta ∧
      2 * eps < freshTrueAmplitude n a0 b0 u - freshTrueAmplitude n a0 b0 (-u) ∧
      ¬(|ahat - freshTrueAmplitude n a0 b0 u| ≤ eps ∧
        |ahat - freshTrueAmplitude n a0 b0 (-u)| ≤ eps) ∧
      1 / (36 * u ^ 2) ≤ (T : ℝ) ∧
      b0 ^ 2 / (576 * eps ^ 2) ≤ (T : ℝ) := by
  dsimp only
  let a0 : ℝ := (alpha + beta) / 2
  let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
  let u : ℝ := 4 * eps / b0
  have hK : freshCalibrationK n a0 b0 ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ :=
    freshCalibrationK_midpoint_unitary n halpha hab hbeta
  have hc0 : 0 ≤ Real.cos (u - -u) :=
    cos_two_u_nonneg halpha hab hbeta heps0 heps_bound
  have hupper := actual_reference_run_instrument_tv R O n D E
    (freshCalibrationK n a0 b0) hK (-u) u hc0 control initial hnorm T e I
  have hcurve : (1 / 3 : ℝ) ≤ Real.sqrt (1 - (overlapFloor (Real.cos (u - -u)) T) ^ 2) :=
    htv.trans hupper
  have hbase := fresh_device_interior_amplitude_minimax_lower
    alpha beta eps ahat T halpha hab hbeta heps0 heps_bound hcurve
  dsimp only at hbase
  rcases hbase with ⟨hpos_ge, hpos_le, hneg_ge, hneg_le, hdiff, hno_est, hT1, hT2⟩
  have htrue_pos : freshTrueAmplitude n a0 b0 u = freshModelAmplitude a0 b0 u :=
    freshTrueAmplitude_eq_modelAmplitude_of_nonneg n a0 b0 u (by linarith)
  have htrue_neg : freshTrueAmplitude n a0 b0 (-u) = freshModelAmplitude a0 b0 (-u) :=
    freshTrueAmplitude_eq_modelAmplitude_of_nonneg n a0 b0 (-u) (by linarith)
  refine ⟨hK, htrue_pos, htrue_neg, ?_, ?_, ?_, ?_, ?_, ?_, hT1, hT2⟩
  · rwa [htrue_pos]
  · rwa [htrue_pos]
  · rwa [htrue_neg]
  · rwa [htrue_neg]
  · rwa [htrue_pos, htrue_neg]
  · rwa [htrue_pos, htrue_neg]

/-! ## 3. Convex Mixture / Finite-Ensemble Mixed Initial State `Instrument` TV Bounds (Gap E) -/

/-- Linearity of `instrumentProb` on a real-weighted operator mixture
`∑ s : S, (w s : ℂ) • ρ s`. -/
theorem instrumentProb_sum_smul {S O : Type} [Fintype S] [Fintype O] {D E : ℕ}
    (I : Instrument O D E) (w : S → ℝ) (ρ : S → Operator D) (o : O) :
    instrumentProb I (∑ s : S, (w s : ℂ) • ρ s) o =
      ∑ s : S, w s * instrumentProb I (ρ s) o := by
  unfold instrumentProb
  rw [map_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Convexity of total variation distance for any finite ensemble `S` with probability
weights `w`: if each component pair `(P s, Q s)` has TV at most `B`, then the convex
mixture `(∑ s, w s * P s ·, ∑ s, w s * Q s ·)` also has TV at most `B`. -/
theorem ensemble_tv_le_of_pointwise
    {S O : Type} [Fintype S] [Fintype O]
    (w : S → ℝ) (hw0 : ∀ s : S, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1)
    (P Q : S → O → ℝ) (B : ℝ)
    (hB : ∀ s : S, (1 / 2 : ℝ) * ∑ o : O, |P s o - Q s o| ≤ B) :
    (1 / 2 : ℝ) * ∑ o : O,
      |(∑ s : S, w s * P s o) - (∑ s : S, w s * Q s o)| ≤ B := by
  have ho (o : O) :
      |(∑ s : S, w s * P s o) - (∑ s : S, w s * Q s o)| ≤
        ∑ s : S, w s * |P s o - Q s o| := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ s : S, (w s * P s o - w s * Q s o)|
        ≤ ∑ s : S, |w s * P s o - w s * Q s o| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, w s * |P s o - Q s o| := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 s)]
  have hsum :
      ∑ o : O, |(∑ s : S, w s * P s o) - (∑ s : S, w s * Q s o)| ≤
        ∑ s : S, w s * (∑ o : O, |P s o - Q s o|) := by
    calc
      ∑ o : O, |(∑ s : S, w s * P s o) - (∑ s : S, w s * Q s o)|
        ≤ ∑ o : O, ∑ s : S, w s * |P s o - Q s o| :=
          Finset.sum_le_sum fun o _ => ho o
      _ = ∑ s : S, ∑ o : O, w s * |P s o - Q s o| :=
          Finset.sum_comm
      _ = ∑ s : S, w s * (∑ o : O, |P s o - Q s o|) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
  calc
    (1 / 2 : ℝ) * ∑ o : O, |(∑ s : S, w s * P s o) - (∑ s : S, w s * Q s o)|
      ≤ (1 / 2 : ℝ) * ∑ s : S, w s * (∑ o : O, |P s o - Q s o|) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ∑ s : S, w s * ((1 / 2 : ℝ) * ∑ o : O, |P s o - Q s o|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ s : S, w s * B :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hB s) (hw0 s)
    _ = (∑ s : S, w s) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hw1, one_mul]

/-- Mixed-initial-state / finite-ensemble `Instrument` TV upper bound for the actual
`Fin (3 + n)` fresh-device reference run (`queryRun`):
for any finite ensemble `S`, probability weights `w` (`w s ≥ 0`, `∑ s, w s = 1`),
and family of normalized initial states `initial : S → Space R (3 + n) 0`, the ensemble
output distribution under any terminal `Instrument O D E` has total variation distance
at most `sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem actual_reference_run_ensemble_instrument_tv
    (S R O : Type) [Fintype S] [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (n D E : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
    (w : S → ℝ) (hw0 : ∀ s : S, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1)
    (initial : S → Space R (3 + n) 0) (hnorm : ∀ s : S, ‖initial s‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin (3 + n) × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |(∑ s : S, w s * instrumentProb I (outerProduct (relabelState e
          (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK theta)
            control (initial s) T).ofLp)) o) -
        (∑ s : S, w s * instrumentProb I (outerProduct (relabelState e
          (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK phi)
            control (initial s) T).ofLp)) o)| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) :=
  ensemble_tv_le_of_pointwise w hw0 hw1 _ _ _ fun s =>
    actual_reference_run_instrument_tv R O n D E K hK theta phi hc
      control (initial s) (hnorm s) T e I

/-- Equivalent density-operator form of `actual_reference_run_ensemble_instrument_tv`
on the mixed terminal state `∑ s : S, (w s : ℂ) • outerProduct (...)`. -/
theorem actual_reference_run_mixed_state_instrument_tv
    (S R O : Type) [Fintype S] [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (n D E : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
    (w : S → ℝ) (hw0 : ∀ s : S, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1)
    (initial : S → Space R (3 + n) 0) (hnorm : ∀ s : S, ‖initial s‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin (3 + n) × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I
          (∑ s : S, (w s : ℂ) • outerProduct (relabelState e
            (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK theta)
              control (initial s) T).ofLp)) o -
        instrumentProb I
          (∑ s : S, (w s : ℂ) • outerProduct (relabelState e
            (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK phi)
              control (initial s) T).ofLp)) o| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  simp_rw [instrumentProb_sum_smul]
  exact actual_reference_run_ensemble_instrument_tv S R O n D E K hK theta phi hc
    control w hw0 hw1 initial hnorm T e I

/-- Mixed-initial-state / finite-ensemble `Instrument` TV upper bound for the actual
`Fin 2` qubit fresh-device reference run (`queryRun`):
for any finite ensemble `S`, probability weights `w` (`w s ≥ 0`, `∑ s, w s = 1`),
and family of normalized initial states `initial : S → Space R 2 0`, the ensemble
output distribution under any terminal `Instrument O D E` has total variation distance
at most `sqrt (1 - cos (phi - theta) ^ (2 * T))`. -/
theorem actual_reference_run2_ensemble_instrument_tv
    (S R O : Type) [Fintype S] [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (D E : ℕ) (theta phi : ℝ)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (w : S → ℝ) (hw0 : ∀ s : S, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1)
    (initial : S → Space R 2 0) (hnorm : ∀ s : S, ‖initial s‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |(∑ s : S, w s * instrumentProb I (outerProduct (relabelState e
          (queryRun (queryIso2 R theta) control (initial s) T).ofLp)) o) -
        (∑ s : S, w s * instrumentProb I (outerProduct (relabelState e
          (queryRun (queryIso2 R phi) control (initial s) T).ofLp)) o)| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) :=
  ensemble_tv_le_of_pointwise w hw0 hw1 _ _ _ fun s =>
    actual_reference_run2_instrument_tv R O D E theta phi
      control (initial s) (hnorm s) T e I

/-- Equivalent density-operator form of `actual_reference_run2_ensemble_instrument_tv`
on the mixed terminal state `∑ s : S, (w s : ℂ) • outerProduct (...)`. -/
theorem actual_reference_run2_mixed_state_instrument_tv
    (S R O : Type) [Fintype S] [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (D E : ℕ) (theta phi : ℝ)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (w : S → ℝ) (hw0 : ∀ s : S, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1)
    (initial : S → Space R 2 0) (hnorm : ∀ s : S, ‖initial s‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I
          (∑ s : S, (w s : ℂ) • outerProduct (relabelState e
            (queryRun (queryIso2 R theta) control (initial s) T).ofLp)) o -
        instrumentProb I
          (∑ s : S, (w s : ℂ) • outerProduct (relabelState e
            (queryRun (queryIso2 R phi) control (initial s) T).ofLp)) o| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  simp_rw [instrumentProb_sum_smul]
  exact actual_reference_run2_ensemble_instrument_tv S R O D E theta phi
    control w hw0 hw1 initial hnorm T e I

/-- Mixed-initial-state / finite-ensemble `Instrument` TV upper bound for Kraus-interleaved
CP protocols (`cpRun`) on `Fin (3 + n)`. -/
theorem cp_protocol_ensemble_fresh_device_tv_bound
    (S R L O : Type) [Fintype S] [Fintype R] [DecidableEq R]
    [Fintype L] [DecidableEq L] [Fintype O] [DecidableEq O]
    (n D E : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L (3 + n) step →ₗᵢ[ℂ] CPSpace R L (3 + n) step)
    (w : S → ℝ) (hw0 : ∀ s : S, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1)
    (initial : S → CPSpace R L (3 + n) 0) (hnorm : ∀ s : S, ‖initial s‖ = 1) (T : ℕ)
    (e : CPFlagIndex (Fin (3 + n) × R) L T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |(∑ s : S, w s * instrumentProb I (outerProduct (relabelState e
          (cpRun R L n K hK theta M hM control (initial s) T).ofLp)) o) -
        (∑ s : S, w s * instrumentProb I (outerProduct (relabelState e
          (cpRun R L n K hK phi M hM control (initial s) T).ofLp)) o)| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) :=
  ensemble_tv_le_of_pointwise w hw0 hw1 _ _ _ fun s =>
    cp_protocol_fresh_device_tv_bound R L O n D E K hK theta phi hc0
      M hM control (initial s) (hnorm s) T e I

/-- Mixed-initial-state / finite-ensemble `Instrument` TV upper bound for Kraus-interleaved
qubit CP protocols (`cpRun2`) on `Fin 2`. -/
theorem cp_protocol_ensemble_qubit_fresh_device_tv_bound
    (S R L O : Type) [Fintype S] [Fintype R] [DecidableEq R]
    [Fintype L] [DecidableEq L] [Fintype O] [DecidableEq O]
    (D E : ℕ) (theta phi : ℝ)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L 2 step →ₗᵢ[ℂ] CPSpace R L 2 step)
    (w : S → ℝ) (hw0 : ∀ s : S, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1)
    (initial : S → CPSpace R L 2 0) (hnorm : ∀ s : S, ‖initial s‖ = 1) (T : ℕ)
    (e : CPFlagIndex (Fin 2 × R) L T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |(∑ s : S, w s * instrumentProb I (outerProduct (relabelState e
          (cpRun2 R L theta M hM control (initial s) T).ofLp)) o) -
        (∑ s : S, w s * instrumentProb I (outerProduct (relabelState e
          (cpRun2 R L phi M hM control (initial s) T).ofLp)) o)| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) :=
  ensemble_tv_le_of_pointwise w hw0 hw1 _ _ _ fun s =>
    cp_protocol_qubit_fresh_device_tv_bound R L O D E theta phi
      M hM control (initial s) (hnorm s) T e I

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAmplitudeConsumer
