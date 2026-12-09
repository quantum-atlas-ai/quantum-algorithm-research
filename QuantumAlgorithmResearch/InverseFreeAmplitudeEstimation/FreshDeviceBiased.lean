import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceOverlap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitFeedback
set_option backward.isDefEq.respectTransparency false
/-!
# Biased fresh-sign device kernels, two-query counterexample, and classical caps

This module formalizes the analytical biased-label extensions and small-angle /
minimax lower bound bridges from R56 §§7, 9 and `fresh-device-discrimination.md` §§1, 4:

1. **Biased Coherent Single-Call Kernel & Cross-Gram (`Fin 3`)**:
   For label bias `p ∈ [0, 1]`, `biasedCoherent3 p K eta` weights the two raw
   branches by `sqrt p` and `sqrt (1 - p)`. Its cross Gram is
   `biasedGram3 p (phi - theta) = p • rotation3 delta + (1 - p) • rotation3 (-delta)`,
   and `biasedCoherent3 p K eta` is an isometry.
2. **Two-Query Biased Coherent Counterexample (`p = 3/4, delta = pi/3`)**:
   Under the R56 §9 biased coherent overlap recurrence `biasedOverlapFloor`,
   two queries at `p = 3/4` and `delta = pi/3` reach exact overlap `0`, whereas
   the uniform formula `overlapFloor (cos (pi/3)) 2` remains `1/8 > 0`.
3. **Late-Classical Biased Universal Finite-Budget Obstruction**:
   For `0 < p < 1` and `0 < c ≤ 1`, the purification contraction factor
   `classicalBiasedKappa p c = 2 * min p (1 - p) * c` satisfies `0 < kappa^T`
   and `sqrt(1 - kappa^(2T)) < 1` at every finite budget `T`, together with the
   single-step classical average branch-fidelity lower bound.
4. **2D Qubit Biased Coherent Kernel & Explicit Two-Query Orthogonal State Pair**:
   Formalizes `biasedCoherent2`, the Stinespring classical scalar cross-Gram identity
   `classicalBiased_stinespring_cross`, and the explicit normalized state pair
   `(biasedTwoQueryLeft, biasedTwoQueryRight)` reaching exact orthogonality on `rawBranch2`.
5. **Nonzero-Mean Generator Stability & Biased Constant-Error Query Order**:
   Formalizes the quadratic distance recurrence `nonzero_mean_distance_recurrence` and the
   constant-error query order bounds `biased_constant_error_query_lower`,
   `biased_weak_regime_tv_gt_one_third`, and `biased_strong_regime_tv_gt_one_third`.
6. **Universal Small-Angle TV Bound, Sampling-Scale Threshold, and Original-Amplitude Minimax Lower Bound**:
   Proves `optimalCurve_le_sqrt_queries_mul_abs_diff`, `perfect_threshold_sampling_scale_lower`,
   and `fresh_device_interior_amplitude_minimax_lower`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiased

open Matrix
open FreshDeviceKernel FreshDevice FreshDeviceAttainment
open scoped BigOperators

/-! ## 1. Biased Coherent Single-Call Kernel and Cross-Gram -/

/-- Coherent single-call kernel with fresh sign probabilities `p` and `1 - p`. -/
def biasedCoherent3 (p : ℝ) (K : M3) (eta : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℂ :=
  Matrix.fromRows ((Real.sqrt p : ℂ) • rawBranch3 K eta false)
    ((Real.sqrt (1 - p) : ℂ) • rawBranch3 K eta true)

/-- Biased single-call cross-Gram matrix on `Fin 3`. -/
def biasedGram3 (p : ℝ) (delta : ℝ) : M3 :=
  ((p : ℂ) • rotation3 delta) + (((1 - p : ℝ) : ℂ) • rotation3 (-delta))

private theorem star_sqrt_mul_sqrt (q : ℝ) (hq : 0 ≤ q) :
    star (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [← pow_two]
  exact_mod_cast Real.sq_sqrt hq

private theorem sqrt_mul_star_sqrt (q : ℝ) (hq : 0 ≤ q) :
    (Real.sqrt q : ℂ) * star (Real.sqrt q : ℂ) = (q : ℂ) := by
  rw [mul_comm, star_sqrt_mul_sqrt q hq]

/-- Cross Gram of the biased coherent kernel, canceling arbitrary unitary `K`. -/
theorem biasedCoherent3_cross (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (theta phi : ℝ) :
    (biasedCoherent3 p K theta)ᴴ * biasedCoherent3 p K phi =
      biasedGram3 p (phi - theta) := by
  unfold biasedCoherent3 biasedGram3
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sqrt_mul_star_sqrt p hp0, sqrt_mul_star_sqrt (1 - p) (sub_nonneg.mpr hp1),
    rawBranch3_cross K hK, signBranch3, Bool.false_eq_true, ↓reduceIte]

theorem biasedGram3_zero (p : ℝ) : biasedGram3 p 0 = 1 := by
  unfold biasedGram3
  rw [neg_zero, rotation3_zero, ← add_smul]
  have hp : (p : ℂ) + ((1 - p : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  rw [hp, one_smul]

/-- The biased coherent single-call kernel is an isometry for every `p ∈ [0, 1]`. -/
theorem biasedCoherent3_isometry (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (eta : ℝ) :
    (biasedCoherent3 p K eta)ᴴ * biasedCoherent3 p K eta = 1 := by
  rw [biasedCoherent3_cross p hp0 hp1 K hK, sub_self, biasedGram3_zero]

/-- At uniform bias `p = 1/2`, `biasedGram3` reduces to `activeDormantGram`. -/
theorem biasedGram3_half (delta : ℝ) :
    biasedGram3 (1 / 2) delta = activeDormantGram (Real.cos delta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [biasedGram3, rotation3, activeDormantGram] <;> ring

/-! ## 2. Two-Query Biased Coherent Counterexample (`p = 3/4, delta = pi/3`) -/

/-- Effective bias-sine parameter `|2p - 1| * |sin delta|` from R56 §9. -/
def biasedBeta (p delta : ℝ) : ℝ := |2 * p - 1| * |Real.sin delta|

/-- One-step biased coherent overlap recurrence from R56 §9. -/
def biasedStep (p delta q : ℝ) : ℝ :=
  max 0 (Real.cos delta * q - biasedBeta p delta * Real.sqrt (1 - q ^ 2))

/-- Iterated biased coherent overlap floor starting from `q_0 = 1`. -/
def biasedOverlapFloor (p delta : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => biasedStep p delta (biasedOverlapFloor p delta n)

theorem biasedOverlapFloor_zero (p delta : ℝ) : biasedOverlapFloor p delta 0 = 1 := rfl

theorem biasedOverlapFloor_nonneg (p delta : ℝ) (n : ℕ) :
    0 ≤ biasedOverlapFloor p delta n := by
  cases n with
  | zero => norm_num [biasedOverlapFloor]
  | succ n => exact le_max_left 0 _

theorem biasedOverlapFloor_one_at_three_quarters_pi_div_three :
    biasedOverlapFloor (3 / 4) (Real.pi / 3) 1 = 1 / 2 := by
  simp only [biasedOverlapFloor, biasedStep, Real.cos_pi_div_three]
  norm_num

/-- At `p = 3/4` and `delta = pi/3`, the biased coherent overlap reaches `0` in
two queries, whereas the uniform overlap floor is `1/8 > 0`. -/
theorem biased_two_query_zero_at_three_quarters_pi_div_three :
    biasedOverlapFloor (3 / 4) (Real.pi / 3) 2 = 0 ∧
      overlapFloor (Real.cos (Real.pi / 3)) 2 = 1 / 8 := by
  constructor
  · change biasedStep (3 / 4) (Real.pi / 3) (biasedOverlapFloor (3 / 4) (Real.pi / 3) 1) = 0
    rw [biasedOverlapFloor_one_at_three_quarters_pi_div_three]
    unfold biasedStep biasedBeta
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    have habs1 : |2 * (3 / 4 : ℝ) - 1| = 1 / 2 := by norm_num
    have habs2 : |Real.sqrt 3 / 2| = Real.sqrt 3 / 2 :=
      abs_of_nonneg (by positivity)
    have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [habs1, habs2, hsqrt]
    have hmul : (1 / 2 : ℝ) * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 8 := by
      calc
        (1 / 2 : ℝ) * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) =
            (Real.sqrt 3) ^ 2 / 8 := by ring
        _ = 3 / 8 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hmul]
    norm_num
  · unfold overlapFloor
    rw [Real.cos_pi_div_three]
    norm_num

/-- Active-dormant eigenvalue modulus-squared and two-query clipping check at
`p = 3/4, delta = pi/3` (`beta_b = sqrt 7 / 4`, `(1/2)*(sqrt 7 / 4) - (3/4)*(3/4) < 0`). -/
theorem active_eigenvalue_two_query_neg :
    let c : ℝ := Real.cos (Real.pi / 3)
    let s : ℝ := Real.sin (Real.pi / 3)
    let p : ℝ := 3 / 4
    let beta_b : ℝ := Real.sqrt (c ^ 2 + (2 * p - 1) ^ 2 * s ^ 2)
    beta_b = Real.sqrt 7 / 4 ∧
      c * beta_b - (1 - c ^ 2) * Real.sqrt (1 - beta_b ^ 2) < 0 := by
  dsimp only
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hs3 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hbeta : Real.sqrt ((1 / 2 : ℝ) ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 * (Real.sqrt 3 / 2) ^ 2) =
      Real.sqrt 7 / 4 := by
    rw [hs3, show (1 / 2 : ℝ) ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 * (3 / 4 : ℝ) = 7 / 16 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7),
      show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  refine ⟨hbeta, ?_⟩
  rw [hbeta]
  have hb2 : (Real.sqrt 7 / 4) ^ 2 = (7 / 16 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  have hcomp : Real.sqrt (1 - (Real.sqrt 7 / 4) ^ 2) = 3 / 4 := by
    rw [hb2, show (1 - 7 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  rw [hcomp]
  have hlt7 : Real.sqrt 7 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ## 3. Late-Classical Biased Universal Finite-Budget Obstruction -/

/-- Contraction factor `kappa = 2 * min p (1 - p) * c` for the late-classical
biased purification in R56 §9. -/
def classicalBiasedKappa (p c : ℝ) : ℝ := 2 * min p (1 - p) * c

theorem classicalBiasedKappa_pos (p c : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 < c) :
    0 < classicalBiasedKappa p c := by
  unfold classicalBiasedKappa
  have hmin : 0 < min p (1 - p) := lt_min hp0 (sub_pos.mpr hp1)
  positivity

theorem classicalBiasedKappa_le_c (p c : ℝ) (hc0 : 0 ≤ c) :
    classicalBiasedKappa p c ≤ c := by
  unfold classicalBiasedKappa
  have h1 : min p (1 - p) ≤ p := min_le_left p (1 - p)
  have h2 : min p (1 - p) ≤ 1 - p := min_le_right p (1 - p)
  have h2min : 2 * min p (1 - p) ≤ 1 := by linarith
  calc
    2 * min p (1 - p) * c ≤ 1 * c := mul_le_mul_of_nonneg_right h2min hc0
    _ = c := one_mul c

theorem classicalBiasedKappa_le_one (p c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    classicalBiasedKappa p c ≤ 1 :=
  (classicalBiasedKappa_le_c p c hc0).trans hc1

theorem classicalBiasedKappa_pow_pos (p c : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 < c) (T : ℕ) :
    0 < classicalBiasedKappa p c ^ T :=
  pow_pos (classicalBiasedKappa_pos p c hp0 hp1 hc0) T

/-- Universal finite-budget obstruction for the late-classical biased device:
for `0 < p < 1` and `0 < c`, the TV upper bound `sqrt(1 - kappa^(2T))` is
strictly less than `1` at every finite query budget `T`. -/
theorem classicalBiased_tv_bound_lt_one (p c : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 < c) (T : ℕ) :
    Real.sqrt (1 - classicalBiasedKappa p c ^ (2 * T)) < 1 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
  have hp := classicalBiasedKappa_pow_pos p c hp0 hp1 hc0 (2 * T)
  linarith

private theorem base_rotation_average (eta : ℝ) :
    (1 / 2 : ℂ) • (rotation3 eta + rotation3 (-eta)) =
      activeDormantGram (Real.cos eta) := by
  simpa only [coherent3, flaggedPair_cross, neg_zero, rotation3_zero,
    Matrix.conjTranspose_one, one_mul, sub_zero] using coherent3_cross 0 eta

/-- Algebraic identity connecting the sum of the two raw-branch cross Grams to
`2 • activeDormantGram (cos (phi - theta))`. -/
theorem classical_branch_cross_sum
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (u v : Fin 3 → ℂ) :
    star u ⬝ᵥ (((rawBranch3 K theta false)ᴴ * rawBranch3 K phi false +
        (rawBranch3 K theta true)ᴴ * rawBranch3 K phi true) *ᵥ v) =
      (2 : ℂ) * (star u ⬝ᵥ (activeDormantGram (Real.cos (phi - theta)) *ᵥ v)) := by
  rw [rawBranch3_cross K hK, rawBranch3_cross K hK]
  change star u ⬝ᵥ ((rotation3 (phi - theta) + rotation3 (-(phi - theta))) *ᵥ v) = _
  rw [← base_rotation_average (phi - theta), Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mul_assoc]
  norm_num

/-- Single-step algebraic dominance lemma for the late-classical biased device:
the biased average of the two conditional branch fidelities dominates
`min p (1 - p)` times the norm of the summed branch cross-Gram pairing, which
equals `2 * min p (1 - p)` times the uniform active-dormant Gram pairing. -/
theorem classical_average_branch_fidelity_lower
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (u v : Fin 3 → ℂ) :
    min p (1 - p) *
        ‖star u ⬝ᵥ (((rawBranch3 K theta false)ᴴ * rawBranch3 K phi false +
          (rawBranch3 K theta true)ᴴ * rawBranch3 K phi true) *ᵥ v)‖ =
      2 * min p (1 - p) *
        ‖star u ⬝ᵥ (activeDormantGram (Real.cos (phi - theta)) *ᵥ v)‖ ∧
    2 * min p (1 - p) *
        ‖star u ⬝ᵥ (activeDormantGram (Real.cos (phi - theta)) *ᵥ v)‖ ≤
      p * ‖star (rawBranch3 K theta false *ᵥ u) ⬝ᵥ (rawBranch3 K phi false *ᵥ v)‖ +
        (1 - p) * ‖star (rawBranch3 K theta true *ᵥ u) ⬝ᵥ (rawBranch3 K phi true *ᵥ v)‖ := by
  have heq : min p (1 - p) *
      ‖star u ⬝ᵥ (((rawBranch3 K theta false)ᴴ * rawBranch3 K phi false +
        (rawBranch3 K theta true)ᴴ * rawBranch3 K phi true) *ᵥ v)‖ =
      2 * min p (1 - p) *
        ‖star u ⬝ᵥ (activeDormantGram (Real.cos (phi - theta)) *ᵥ v)‖ := by
    rw [classical_branch_cross_sum K hK theta phi u v, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine ⟨heq, ?_⟩
  rw [← heq]
  let z0 : ℂ := star (rawBranch3 K theta false *ᵥ u) ⬝ᵥ (rawBranch3 K phi false *ᵥ v)
  let z1 : ℂ := star (rawBranch3 K theta true *ᵥ u) ⬝ᵥ (rawBranch3 K phi true *ᵥ v)
  have hzsum : star u ⬝ᵥ (((rawBranch3 K theta false)ᴴ * rawBranch3 K phi false +
      (rawBranch3 K theta true)ᴴ * rawBranch3 K phi true) *ᵥ v) = z0 + z1 := by
    dsimp only [z0, z1]
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  rw [hzsum]
  have hmin0 : 0 ≤ min p (1 - p) := le_min hp0 (sub_nonneg.mpr hp1)
  have htri : min p (1 - p) * ‖z0 + z1‖ ≤ min p (1 - p) * (‖z0‖ + ‖z1‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le z0 z1) hmin0
  have h1 : min p (1 - p) * ‖z0‖ ≤ p * ‖z0‖ :=
    mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) (norm_nonneg z0)
  have h2 : min p (1 - p) * ‖z1‖ ≤ (1 - p) * ‖z1‖ :=
    mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (norm_nonneg z1)
  linarith

/-! ## 4. Qubit Biased Coherent Kernel, Stinespring Cross Identity, and Two-Query Orthogonal Pair -/

/-- Coherent single-call qubit kernel on `Fin 2` with fresh sign probabilities `p` and `1 - p`. -/
def biasedCoherent2 (p : ℝ) (K : M2) (eta : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.fromRows ((Real.sqrt p : ℂ) • FreshDeviceQubitFeedback.rawBranch2 K eta false)
    ((Real.sqrt (1 - p) : ℂ) • FreshDeviceQubitFeedback.rawBranch2 K eta true)

/-- Biased single-call cross-Gram matrix on `Fin 2`. -/
def biasedGram2 (p delta : ℝ) : M2 :=
  ((p : ℂ) • rotation2 delta) + (((1 - p : ℝ) : ℂ) • rotation2 (-delta))

/-- Cross Gram of the biased coherent qubit kernel, canceling arbitrary unitary `K`. -/
theorem biasedCoherent2_cross (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta phi : ℝ) :
    (biasedCoherent2 p K theta)ᴴ * biasedCoherent2 p K phi =
      biasedGram2 p (phi - theta) := by
  unfold biasedCoherent2 biasedGram2
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sqrt_mul_star_sqrt p hp0, sqrt_mul_star_sqrt (1 - p) (sub_nonneg.mpr hp1),
    FreshDeviceQubitFeedback.rawBranch2_cross K hK, FreshDeviceQubitFeedback.signRotation2,
    Bool.false_eq_true, ↓reduceIte]

theorem biasedGram2_zero (p : ℝ) : biasedGram2 p 0 = 1 := by
  unfold biasedGram2
  rw [neg_zero, rotation2_zero, ← add_smul]
  have hp : (p : ℂ) + ((1 - p : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  rw [hp, one_smul]

/-- The biased coherent single-call qubit kernel is an isometry for every `p ∈ [0, 1]`. -/
theorem biasedCoherent2_isometry (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (eta : ℝ) :
    (biasedCoherent2 p K eta)ᴴ * biasedCoherent2 p K eta = 1 := by
  rw [biasedCoherent2_cross p hp0 hp1 K hK, sub_self, biasedGram2_zero]

/-- Late-classical Stinespring purification one-call cross-Gram scalar identity
(`p * lambda_+ e^{-i delta Y} + (1 - p) * lambda_- e^{i delta Y} = kappa_p I`
with `p * lambda_+ = (1 - p) * lambda_- = min p (1 - p)`). -/
theorem classicalBiased_stinespring_cross (p delta : ℝ) :
    ((min p (1 - p) : ℝ) : ℂ) • rotation2 delta +
        ((min p (1 - p) : ℝ) : ℂ) • rotation2 (-delta) =
      (classicalBiasedKappa p (Real.cos delta) : ℂ) • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation2, classicalBiasedKappa, Matrix.smul_apply] <;> ring

/-- Explicit left qubit state `x = (sqrt 3 / 2, -(2 + i sqrt 5) / 6)` before query 2 in the
R56 §9 / `fresh-device-discrimination.md` §4 two-query biased counterexample. -/
def biasedTwoQueryLeft : Fin 2 → ℂ :=
  ![((Real.sqrt 3 / 2 : ℝ) : ℂ), -((2 : ℂ) + Complex.I * (Real.sqrt 5 : ℂ)) / 6]

/-- Explicit right qubit state `y = (sqrt 3 / 2, (2 + i sqrt 5) / 6)` before query 2 in the
R56 §9 / `fresh-device-discrimination.md` §4 two-query biased counterexample. -/
def biasedTwoQueryRight : Fin 2 → ℂ :=
  ![((Real.sqrt 3 / 2 : ℝ) : ℂ), ((2 : ℂ) + Complex.I * (Real.sqrt 5 : ℂ)) / 6]

private theorem sq_sqrt_three_complex : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem sq_sqrt_five_complex : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private theorem biasedTwoQuery_rotation_false :
    star biasedTwoQueryLeft ⬝ᵥ (rotation2 (Real.pi / 3) *ᵥ biasedTwoQueryRight) =
      (-1 / 4 : ℂ) := by
  simp [biasedTwoQueryLeft, biasedTwoQueryRight, rotation2,
    Real.cos_pi_div_three, Real.sin_pi_div_three, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, map_ofNat]
  ring_nf
  simp [sq_sqrt_three_complex, sq_sqrt_five_complex]
  norm_num

private theorem biasedTwoQuery_rotation_true :
    star biasedTwoQueryLeft ⬝ᵥ (rotation2 (-(Real.pi / 3)) *ᵥ biasedTwoQueryRight) =
      (3 / 4 : ℂ) := by
  simp [biasedTwoQueryLeft, biasedTwoQueryRight, rotation2,
    Real.cos_pi_div_three, Real.sin_pi_div_three, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, map_ofNat]
  ring_nf
  simp [sq_sqrt_three_complex, sq_sqrt_five_complex]
  norm_num

/-- Complete algebraic verification of the two-query biased coherent counterexample
(`p = 3/4, delta = pi/3`) on actual `rawBranch2` and `biasedCoherent2` operators:
`(biasedTwoQueryLeft, biasedTwoQueryRight)` are unit vectors with overlap `1/2`,
their two conditional branch inner products at `phi = theta + pi/3` are `-1/4` and `3/4`,
and their biased coherent output states are strictly orthogonal (`inner = 0`). -/
theorem biasedTwoQuery_actual_orthogonality
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta : ℝ) :
    star biasedTwoQueryLeft ⬝ᵥ biasedTwoQueryLeft = 1 ∧
      star biasedTwoQueryRight ⬝ᵥ biasedTwoQueryRight = 1 ∧
      star biasedTwoQueryLeft ⬝ᵥ biasedTwoQueryRight = (1 / 2 : ℂ) ∧
      star (FreshDeviceQubitFeedback.rawBranch2 K theta false *ᵥ biasedTwoQueryLeft) ⬝ᵥ
          (FreshDeviceQubitFeedback.rawBranch2 K (theta + Real.pi / 3) false *ᵥ
            biasedTwoQueryRight) = (-1 / 4 : ℂ) ∧
      star (FreshDeviceQubitFeedback.rawBranch2 K theta true *ᵥ biasedTwoQueryLeft) ⬝ᵥ
          (FreshDeviceQubitFeedback.rawBranch2 K (theta + Real.pi / 3) true *ᵥ
            biasedTwoQueryRight) = (3 / 4 : ℂ) ∧
      star (biasedCoherent2 (3 / 4) K theta *ᵥ biasedTwoQueryLeft) ⬝ᵥ
          (biasedCoherent2 (3 / 4) K (theta + Real.pi / 3) *ᵥ biasedTwoQueryRight) = 0 := by
  have hsub : theta + Real.pi / 3 - theta = Real.pi / 3 := by ring
  have hfalse :
      star (FreshDeviceQubitFeedback.rawBranch2 K theta false *ᵥ biasedTwoQueryLeft) ⬝ᵥ
          (FreshDeviceQubitFeedback.rawBranch2 K (theta + Real.pi / 3) false *ᵥ
            biasedTwoQueryRight) = (-1 / 4 : ℂ) := by
    rw [FreshDeviceQubitFeedback.rawBranch2_inner K hK, hsub]
    simpa only [FreshDeviceQubitFeedback.signRotation2, Bool.false_eq_true, ↓reduceIte] using
      biasedTwoQuery_rotation_false
  have htrue :
      star (FreshDeviceQubitFeedback.rawBranch2 K theta true *ᵥ biasedTwoQueryLeft) ⬝ᵥ
          (FreshDeviceQubitFeedback.rawBranch2 K (theta + Real.pi / 3) true *ᵥ
            biasedTwoQueryRight) = (3 / 4 : ℂ) := by
    rw [FreshDeviceQubitFeedback.rawBranch2_inner K hK, hsub]
    simpa only [FreshDeviceQubitFeedback.signRotation2, ↓reduceIte] using
      biasedTwoQuery_rotation_true
  refine ⟨?_, ?_, ?_, hfalse, htrue, ?_⟩
  · simp [biasedTwoQueryLeft, dotProduct, Fin.sum_univ_two, map_ofNat]
    ring_nf
    simp [sq_sqrt_three_complex, sq_sqrt_five_complex]
    norm_num
  · simp [biasedTwoQueryRight, dotProduct, Fin.sum_univ_two, map_ofNat]
    ring_nf
    simp [sq_sqrt_three_complex, sq_sqrt_five_complex]
    norm_num
  · simp [biasedTwoQueryLeft, biasedTwoQueryRight, dotProduct, Fin.sum_univ_two, map_ofNat]
    ring_nf
    simp [sq_sqrt_three_complex, sq_sqrt_five_complex]
    norm_num
  · calc
      star (biasedCoherent2 (3 / 4) K theta *ᵥ biasedTwoQueryLeft) ⬝ᵥ
          (biasedCoherent2 (3 / 4) K (theta + Real.pi / 3) *ᵥ biasedTwoQueryRight) =
        star biasedTwoQueryLeft ⬝ᵥ
          (((biasedCoherent2 (3 / 4) K theta)ᴴ *
            biasedCoherent2 (3 / 4) K (theta + Real.pi / 3)) *ᵥ biasedTwoQueryRight) := by
        simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star biasedTwoQueryLeft ⬝ᵥ
          (biasedGram2 (3 / 4) (Real.pi / 3) *ᵥ biasedTwoQueryRight) := by
        rw [biasedCoherent2_cross (3 / 4) (by norm_num) (by norm_num) K hK, hsub]
      _ = ((3 / 4 : ℝ) : ℂ) *
            (star biasedTwoQueryLeft ⬝ᵥ (rotation2 (Real.pi / 3) *ᵥ biasedTwoQueryRight)) +
          ((1 - (3 / 4 : ℝ) : ℝ) : ℂ) *
            (star biasedTwoQueryLeft ⬝ᵥ (rotation2 (-(Real.pi / 3)) *ᵥ biasedTwoQueryRight)) := by
        simp only [biasedGram2, Matrix.add_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = 0 := by
        rw [biasedTwoQuery_rotation_false, biasedTwoQuery_rotation_true]
        push_cast
        ring

/-! ## 5. Nonzero-Mean Generator Stability Recurrence (`fresh-device-discrimination.md` §3) -/

/-- Inductive step for the non-commuting nonzero-mean state-distance recurrence
`d_{n+1}^2 ≤ d_n^2 + 2 |t| B d_n + t^2 h^2` (`fresh-device-discrimination.md` §3, Eq. (3)):
the square of the next bound minus the right-hand side is
`t^2 * (B^2 + 2 * n * B * h * (sqrt (n + 1) - sqrt n)) ≥ 0`. -/
theorem nonzero_mean_distance_step (t B h dn dn1 : ℝ)
    (hB : 0 ≤ B) (hh : 0 ≤ h) (hdn : 0 ≤ dn) (hdn1 : 0 ≤ dn1) (n : ℕ) (hn : 1 ≤ n)
    (hrec : dn1 ^ 2 ≤ dn ^ 2 + 2 * |t| * B * dn + t ^ 2 * h ^ 2)
    (hind : dn ≤ |t| * ((n - 1 : ℝ) * B + Real.sqrt n * h)) :
    dn1 ≤ |t| * ((n : ℝ) * B + Real.sqrt (n + 1 : ℝ) * h) := by
  let Rn : ℝ := |t| * ((n - 1 : ℝ) * B + Real.sqrt n * h)
  let Rn1 : ℝ := |t| * ((n : ℝ) * B + Real.sqrt (n + 1 : ℝ) * h)
  have hn1_nonneg : (0 : ℝ) ≤ (n - 1 : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hRn_nonneg : 0 ≤ Rn := by
    dsimp only [Rn]
    positivity
  have hRn1_nonneg : 0 ≤ Rn1 := by
    dsimp only [Rn1]
    positivity
  have hdn_sq : dn ^ 2 ≤ Rn ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hdn, abs_of_nonneg hRn_nonneg]
    exact hind)
  have hdn_lin : 2 * |t| * B * dn ≤ 2 * |t| * B * Rn := by
    have hcoeff : 0 ≤ 2 * |t| * B := by positivity
    exact mul_le_mul_of_nonneg_left hind hcoeff
  have hstep1 : dn1 ^ 2 ≤ Rn ^ 2 + 2 * |t| * B * Rn + t ^ 2 * h ^ 2 := by
    linarith [hrec, hdn_sq, hdn_lin]
  have habs_sq : |t| ^ 2 = t ^ 2 := sq_abs t
  have hsqrtn_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_nonneg
  have hsqrtn1_sq : (Real.sqrt (n + 1 : ℝ)) ^ 2 = (n : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hdiff_id :
      Rn1 ^ 2 - (Rn ^ 2 + 2 * |t| * B * Rn + t ^ 2 * h ^ 2) =
        t ^ 2 * (B ^ 2 + 2 * (n : ℝ) * B * h * (Real.sqrt (n + 1 : ℝ) - Real.sqrt (n : ℝ))) := by
    dsimp only [Rn, Rn1]
    linear_combination
      ((n : ℝ) ^ 2 * B ^ 2 + 2 * (n : ℝ) * Real.sqrt (n + 1 : ℝ) * B * h +
        (Real.sqrt (n + 1 : ℝ)) ^ 2 * h ^ 2 -
        ((n - 1 : ℝ) ^ 2 * B ^ 2 + 2 * (n - 1 : ℝ) * Real.sqrt (n : ℝ) * B * h +
          (Real.sqrt (n : ℝ)) ^ 2 * h ^ 2) -
        2 * B * ((n - 1 : ℝ) * B + Real.sqrt (n : ℝ) * h)) * habs_sq +
      t ^ 2 * h ^ 2 * hsqrtn1_sq - t ^ 2 * h ^ 2 * hsqrtn_sq
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (n + 1 : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hdiff_nonneg :
      0 ≤ t ^ 2 * (B ^ 2 + 2 * (n : ℝ) * B * h * (Real.sqrt (n + 1 : ℝ) - Real.sqrt (n : ℝ))) := by
    have hsub_nonneg : 0 ≤ Real.sqrt (n + 1 : ℝ) - Real.sqrt (n : ℝ) :=
      sub_nonneg.mpr hsqrt_le
    positivity
  have hRn1_sq : dn1 ^ 2 ≤ Rn1 ^ 2 := by
    linarith [hstep1, hdiff_id, hdiff_nonneg]
  have habs_le := sq_le_sq.mp hRn1_sq
  rwa [abs_of_nonneg hdn1, abs_of_nonneg hRn1_nonneg] at habs_le

/-- Closed state-distance bound `d_T ≤ |t| * ((T - 1) * B + sqrt T * h)` for all `T ≥ 1`
under the nonzero-mean recurrence (`fresh-device-discrimination.md` §3, Eq. (1) & (3)). -/
theorem nonzero_mean_distance_recurrence (t B h : ℝ) (d : ℕ → ℝ)
    (hB : 0 ≤ B) (hh : 0 ≤ h) (hd_nonneg : ∀ n, 0 ≤ d n)
    (hd1 : d 1 ≤ |t| * h)
    (hstep : ∀ n, 1 ≤ n → (d (n + 1)) ^ 2 ≤ (d n) ^ 2 + 2 * |t| * B * (d n) + t ^ 2 * h ^ 2)
    (T : ℕ) (hT : 1 ≤ T) :
    d T ≤ |t| * ((T - 1 : ℝ) * B + Real.sqrt T * h) := by
  induction T with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simpa using hd1
      | succ m =>
          have hk1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
          have hprev := ih hk1
          have hnext := nonzero_mean_distance_step t B h (d (m + 1)) (d (m + 1 + 1))
            hB hh (hd_nonneg (m + 1)) (hd_nonneg (m + 1 + 1)) (m + 1) hk1
            (hstep (m + 1) hk1) hprev
          simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hnext

/-! ## 6. Biased Constant-Error Query Order Bounds (`fresh-device-discrimination.md` §5) -/

/-- Universal adaptive query lower bound for constant-error biased discrimination
(`fresh-device-discrimination.md` §5, lines 345–347):
if `1 / 3 ≤ sqrt (T * (delta^2 + 2 * m * delta))`, then
`T ≥ 1 / (9 * (delta^2 + 2 * m * delta)) ≥ (1 / 27) * (max (delta^2) (m * delta))⁻¹`. -/
theorem biased_constant_error_query_lower (delta m : ℝ) (T : ℕ)
    (hdelta : 0 < delta) (hm : 0 ≤ m)
    (htv : (1 / 3 : ℝ) ≤ Real.sqrt ((T : ℝ) * (delta ^ 2 + 2 * m * delta))) :
    1 / (9 * (delta ^ 2 + 2 * m * delta)) ≤ (T : ℝ) ∧
      (1 / 27 : ℝ) ≤ (T : ℝ) * max (delta ^ 2) (m * delta) := by
  have hD_pos : 0 < delta ^ 2 + 2 * m * delta := by
    have : 0 < delta ^ 2 := sq_pos_of_pos hdelta
    have : 0 ≤ 2 * m * delta := by positivity
    linarith
  have hTD_nonneg : 0 ≤ (T : ℝ) * (delta ^ 2 + 2 * m * delta) := by positivity
  have hsq : (1 / 3 : ℝ) ^ 2 ≤ (Real.sqrt ((T : ℝ) * (delta ^ 2 + 2 * m * delta))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) htv 2
  rw [Real.sq_sqrt hTD_nonneg] at hsq
  have h9 : (1 : ℝ) ≤ 9 * ((T : ℝ) * (delta ^ 2 + 2 * m * delta)) := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · have hmax1 : delta ^ 2 ≤ max (delta ^ 2) (m * delta) := le_max_left _ _
    have hmax2 : m * delta ≤ max (delta ^ 2) (m * delta) := le_max_right _ _
    have hD_le : delta ^ 2 + 2 * m * delta ≤ 3 * max (delta ^ 2) (m * delta) := by linarith
    have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    have hT_mul : (T : ℝ) * (delta ^ 2 + 2 * m * delta) ≤
        (T : ℝ) * (3 * max (delta ^ 2) (m * delta)) :=
      mul_le_mul_of_nonneg_left hD_le hT_nonneg
    linarith

/-- Weak-bias regime (`m < 16 * delta`) constant-error threshold check
(`fresh-device-discrimination.md` §5, lines 358–361):
once `c^(2T) ≤ 4/5`, the attained Helstrom total-variation distance
`sqrt(1 - c^(2T))` is strictly greater than `1/3`. -/
theorem biased_weak_regime_tv_gt_one_third (c2T : ℝ)
    (hc : c2T ≤ 4 / 5) :
    (1 / 3 : ℝ) < Real.sqrt (1 - c2T) := by
  rw [show (1 / 3 : ℝ) = Real.sqrt ((1 / 3 : ℝ) ^ 2) by
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- Strong-bias regime (`m ≥ 16 * delta`) constant-error threshold check
(`fresh-device-discrimination.md` §5, lines 379–388):
for `0 < delta`, `m ≤ 1`, and `16 * delta ≤ m`, the single-probe lower bound
`5/6 - sqrt(delta / m + delta^2)` exceeds `25/48 > 1/3`. -/
theorem biased_strong_regime_tv_gt_one_third (delta m : ℝ)
    (hdelta0 : 0 < delta) (hm1 : m ≤ 1) (hstrong : 16 * delta ≤ m) :
    (1 / 3 : ℝ) < (25 / 48 : ℝ) ∧
      (25 / 48 : ℝ) < (5 / 6 : ℝ) - Real.sqrt (delta / m + delta ^ 2) := by
  refine ⟨by norm_num, ?_⟩
  have hm_pos : 0 < m := by linarith
  have hdiv : delta / m ≤ 1 / 16 := by
    rw [div_le_iff₀ hm_pos]
    linarith
  have hdelta_le : delta ≤ 1 / 16 := by linarith
  have hsq : delta ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hdelta0) hdelta_le 2
  have hsum : delta / m + delta ^ 2 < (5 / 16 : ℝ) ^ 2 := by linarith
  have hsqrt : Real.sqrt (delta / m + delta ^ 2) < 5 / 16 := by
    rw [show (5 / 16 : ℝ) = Real.sqrt ((5 / 16 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 16)]]
    exact Real.sqrt_lt_sqrt (by positivity) hsum
  linarith

/-! ## 7. Small-Angle TV Bound, Sampling-Scale Threshold, and Original-Amplitude Minimax Lower Bound -/

/-- Bernoulli-type lower bound `1 - T * (1 - a) ≤ a ^ T` for all `0 ≤ a` and `T : ℕ`. -/
theorem one_sub_mul_le_pow (a : ℝ) (ha0 : 0 ≤ a) (T : ℕ) :
    1 - (T : ℝ) * (1 - a) ≤ a ^ T := by
  induction T with
  | zero => simp
  | succ n ih =>
      have hmul : a * (1 - (n : ℝ) * (1 - a)) ≤ a * a ^ n :=
        mul_le_mul_of_nonneg_left ih ha0
      have hsq : 0 ≤ (n : ℝ) * (1 - a) ^ 2 := by positivity
      have hid : a * (1 - (n : ℝ) * (1 - a)) - (1 - ((n : ℝ) + 1) * (1 - a)) =
          (n : ℝ) * (1 - a) ^ 2 := by ring
      rw [Nat.cast_add, Nat.cast_one, pow_succ']
      linarith

/-- Half-angle cosine-defect bound `1 - (1 + cos t) / 2 ≤ t ^ 2 / 4` (`R56.md` §7, Eq. (26)). -/
theorem one_sub_half_one_add_cos_le (t : ℝ) :
    1 - (1 + Real.cos t) / 2 ≤ t ^ 2 / 4 := by
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  linarith

/-- Lower bound `1 - T * (phi - theta)^2 / 2 ≤ overlapFloor (cos (phi - theta)) T`
connecting the exact two-band overlap recurrence to the quadratic generator defect. -/
theorem one_sub_queries_mul_sq_div_two_le_overlapFloor (theta phi : ℝ) (T : ℕ) :
    1 - (T : ℝ) * (phi - theta) ^ 2 / 2 ≤ overlapFloor (Real.cos (phi - theta)) T := by
  let t : ℝ := phi - theta
  let c : ℝ := Real.cos t
  let a : ℝ := (1 + c) / 2
  have hc_ge : -1 ≤ c := Real.neg_one_le_cos t
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hpow := one_sub_mul_le_pow a ha0 T
  have hdef : 1 - a ≤ t ^ 2 / 4 := one_sub_half_one_add_cos_le t
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hT_def : (T : ℝ) * (1 - a) ≤ (T : ℝ) * (t ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hdef hT_nonneg
  have h2a : 1 - (T : ℝ) * t ^ 2 / 2 ≤ 2 * a ^ T - 1 := by linarith
  exact h2a.trans (le_max_right 0 (2 * a ^ T - 1))

/-- Universal small-angle upper bound on the exact fresh-device curve
(`R56.md` §7, line 478 & `fresh-device-discrimination.md` §1, line 72):
`sqrt(1 - q_T^2) ≤ sqrt T * |phi - theta|`. -/
theorem optimalCurve_le_sqrt_queries_mul_abs_diff (theta phi : ℝ) (T : ℕ) :
    Real.sqrt (1 - overlapFloor (Real.cos (phi - theta)) T ^ 2) ≤
      Real.sqrt (T : ℝ) * |phi - theta| := by
  let t : ℝ := phi - theta
  let c : ℝ := Real.cos t
  let q : ℝ := overlapFloor c T
  have hq0 : 0 ≤ q := overlapFloor_nonneg c T
  have ha0 : 0 ≤ (1 + c) / 2 := by
    have := Real.neg_one_le_cos t
    linarith
  have ha1 : (1 + c) / 2 ≤ 1 := by
    have := Real.cos_le_one t
    linarith
  have hpow1 : ((1 + c) / 2) ^ T ≤ 1 := pow_le_one₀ ha0 ha1
  have hq1 : q ≤ 1 := max_le (by norm_num) (by linarith)
  have hq_lower : 1 - (T : ℝ) * t ^ 2 / 2 ≤ q :=
    one_sub_queries_mul_sq_div_two_le_overlapFloor theta phi T
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hterm1 : 0 ≤ (q - (1 - (T : ℝ) * t ^ 2 / 2)) * (1 + q) :=
    mul_nonneg (by linarith) (by linarith)
  have hterm2 : 0 ≤ ((T : ℝ) * t ^ 2 / 2) * (1 - q) :=
    mul_nonneg (by positivity) (by linarith)
  have hid :
      (T : ℝ) * t ^ 2 - (1 - q ^ 2) =
        (q - (1 - (T : ℝ) * t ^ 2 / 2)) * (1 + q) + ((T : ℝ) * t ^ 2 / 2) * (1 - q) := by
    ring
  have hsq_le : 1 - q ^ 2 ≤ (T : ℝ) * t ^ 2 := by linarith
  calc
    Real.sqrt (1 - q ^ 2) ≤ Real.sqrt ((T : ℝ) * t ^ 2) :=
      Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (T : ℝ) * Real.sqrt (t ^ 2) :=
      Real.sqrt_mul hT_nonneg (t ^ 2)
    _ = Real.sqrt (T : ℝ) * |t| := by rw [Real.sqrt_sq_eq_abs]

/-- Sampling-scale lower bound for the finite-perfect discrimination threshold
(`R56.md` §7, Eq. (25)–(26)):
whenever `((1 + cos (phi - theta)) / 2)^T ≤ 1/2`, the query budget satisfies
`2 ≤ T * (phi - theta)^2` (so `T_* = Ω((phi - theta)⁻²)`). -/
theorem perfect_threshold_sampling_scale_lower (theta phi : ℝ) (T : ℕ)
    (hthresh : ((1 + Real.cos (phi - theta)) / 2) ^ T ≤ 1 / 2) :
    2 ≤ (T : ℝ) * (phi - theta) ^ 2 := by
  have hzero : overlapFloor (Real.cos (phi - theta)) T = 0 :=
    (overlapFloor_eq_zero_iff (Real.cos (phi - theta)) T).mpr hthresh
  have hlow := one_sub_queries_mul_sq_div_two_le_overlapFloor theta phi T
  rw [hzero] at hlow
  linarith

/-- Original amplitude `a(U_eta) = a0 * cos eta + b0 * sin eta` of the R55/R56 two-dimensional
active-plane embedding (`fresh-device-discrimination.md` §1, line 86). -/
def freshModelAmplitude (a0 b0 eta : ℝ) : ℝ :=
  a0 * Real.cos eta + b0 * Real.sin eta

/-- Original-amplitude interior-promise minimax consumer (`fresh-device-discrimination.md` §1,
lines 77–95):
for any interior promise `[alpha, beta] ⊂ (0, 1)` with midpoint `a0 = (alpha + beta) / 2` and
`b0 = sqrt(1 - a0^2)`, and any target accuracy `0 < eps ≤ b0 * (beta - alpha) / 16`,
setting `u = 4 * eps / b0` places both `freshModelAmplitude a0 b0 (±u)` inside `[alpha, beta]`,
separates their amplitudes by strictly more than `2 * eps` (so no single estimate `ahat` can be
within `eps` of both), and forces every fresh-device protocol reaching TV `≥ 1/3` between `-u`
and `u` to use at least `1 / (36 * u^2) = b0^2 / (576 * eps^2)` queries. -/
theorem fresh_device_interior_amplitude_minimax_lower
    (alpha beta eps ahat : ℝ) (T : ℕ)
    (halpha : 0 < alpha) (hab : alpha < beta) (hbeta : beta < 1)
    (heps0 : 0 < eps)
    (heps_bound : eps ≤ Real.sqrt (1 - ((alpha + beta) / 2) ^ 2) * (beta - alpha) / 16)
    (htv : (1 / 3 : ℝ) ≤
      Real.sqrt (1 - overlapFloor (Real.cos ((4 * eps / Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)) -
        (-(4 * eps / Real.sqrt (1 - ((alpha + beta) / 2) ^ 2))))) T ^ 2)) :
    let a0 : ℝ := (alpha + beta) / 2
    let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
    let u : ℝ := 4 * eps / b0
    alpha ≤ freshModelAmplitude a0 b0 u ∧
      freshModelAmplitude a0 b0 u ≤ beta ∧
      alpha ≤ freshModelAmplitude a0 b0 (-u) ∧
      freshModelAmplitude a0 b0 (-u) ≤ beta ∧
      2 * eps < freshModelAmplitude a0 b0 u - freshModelAmplitude a0 b0 (-u) ∧
      ¬(|ahat - freshModelAmplitude a0 b0 u| ≤ eps ∧
        |ahat - freshModelAmplitude a0 b0 (-u)| ≤ eps) ∧
      1 / (36 * u ^ 2) ≤ (T : ℝ) ∧
      b0 ^ 2 / (576 * eps ^ 2) ≤ (T : ℝ) := by
  dsimp only
  let a0 : ℝ := (alpha + beta) / 2
  let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
  let u : ℝ := 4 * eps / b0
  have ha0_pos : 0 < a0 := by dsimp [a0]; linarith
  have ha0_lt1 : a0 < 1 := by dsimp [a0]; linarith
  have ha0_sq_lt1 : a0 ^ 2 < 1 := by nlinarith
  have hb0_pos : 0 < b0 := Real.sqrt_pos.mpr (by linarith)
  have hb0_ne : b0 ≠ 0 := ne_of_gt hb0_pos
  have hb0_le1 : b0 ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hu_pos : 0 < u := div_pos (by linarith) hb0_pos
  have hu_mul : u * b0 = 4 * eps := div_mul_cancel₀ (4 * eps) hb0_ne
  have hu_le_diff : u ≤ (beta - alpha) / 4 := by
    rw [div_le_iff₀ hb0_pos]
    linarith [heps_bound]
  have hu_le_quarter : u ≤ 1 / 4 := by linarith
  have hu_le_one : u ≤ 1 := by linarith
  have hsin_gt_cube : u - u ^ 3 / 4 < Real.sin u := by
    nlinarith [Real.sin_gt_sub_cube hu_pos, pow_pos hu_pos 3]
  have hu_cube : u ^ 3 / 4 ≤ u / 2 := by
    have : u ^ 2 ≤ 2 := by nlinarith
    nlinarith
  have hsin_gt_half : u / 2 < Real.sin u := by linarith
  have hsin_pos : 0 < Real.sin u := by linarith
  have hsin_le : Real.sin u ≤ u := Real.sin_le (le_of_lt hu_pos)
  have hcos_le1 : Real.cos u ≤ 1 := Real.cos_le_one u
  have hcos_lower : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
  have hamp_neg_eq :
      freshModelAmplitude a0 b0 (-u) = a0 * Real.cos u - b0 * Real.sin u := by
    unfold freshModelAmplitude
    rw [Real.cos_neg, Real.sin_neg]
    ring
  have hamp_diff_eq :
      freshModelAmplitude a0 b0 u - freshModelAmplitude a0 b0 (-u) =
        2 * b0 * Real.sin u := by
    rw [hamp_neg_eq]
    unfold freshModelAmplitude
    ring
  have hamp_diff_gt :
      2 * eps < freshModelAmplitude a0 b0 u - freshModelAmplitude a0 b0 (-u) := by
    rw [hamp_diff_eq]
    have : b0 * (u / 2) < b0 * Real.sin u := mul_lt_mul_of_pos_left hsin_gt_half hb0_pos
    linarith [hu_mul]
  have hamp_neg_ge_alpha : alpha ≤ freshModelAmplitude a0 b0 (-u) := by
    rw [hamp_neg_eq]
    have h1 : a0 * (1 - u ^ 2 / 2) ≤ a0 * Real.cos u :=
      mul_le_mul_of_nonneg_left hcos_lower (le_of_lt ha0_pos)
    have h2 : b0 * Real.sin u ≤ 1 * u := by nlinarith
    have h3 : a0 * (u ^ 2 / 2) ≤ u / 8 := by nlinarith
    have ha0_def : a0 = (alpha + beta) / 2 := rfl
    linarith
  have hamp_pos_le_beta : freshModelAmplitude a0 b0 u ≤ beta := by
    unfold freshModelAmplitude
    have h1 : a0 * Real.cos u ≤ a0 * 1 :=
      mul_le_mul_of_nonneg_left hcos_le1 (le_of_lt ha0_pos)
    have h2 : b0 * Real.sin u ≤ 1 * u := by nlinarith
    have ha0_def : a0 = (alpha + beta) / 2 := rfl
    linarith
  have hamp_neg_le_pos : freshModelAmplitude a0 b0 (-u) ≤ freshModelAmplitude a0 b0 u := by
    linarith [hamp_diff_gt]
  have hno_est :
      ¬(|ahat - freshModelAmplitude a0 b0 u| ≤ eps ∧
        |ahat - freshModelAmplitude a0 b0 (-u)| ≤ eps) := by
    rintro ⟨h1, h2⟩
    have htri : freshModelAmplitude a0 b0 u - freshModelAmplitude a0 b0 (-u) ≤
        |ahat - freshModelAmplitude a0 b0 u| + |ahat - freshModelAmplitude a0 b0 (-u)| := by
      have := abs_le.mp h1
      have := abs_le.mp h2
      linarith
    linarith
  have hcurve := optimalCurve_le_sqrt_queries_mul_abs_diff (-u) u T
  have habs_2u : |u - (-u)| = 2 * u := by
    rw [show u - (-u) = 2 * u by ring, abs_of_pos (by linarith)]
  have htv_le : (1 / 3 : ℝ) ≤ Real.sqrt (T : ℝ) * (2 * u) := by
    have h := htv.trans hcurve
    rwa [habs_2u] at h
  have hsq_tv : (1 / 3 : ℝ) ^ 2 ≤ (Real.sqrt (T : ℝ) * (2 * u)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) htv_le 2
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hsq_rhs : (Real.sqrt (T : ℝ) * (2 * u)) ^ 2 = (T : ℝ) * (4 * u ^ 2) := by
    calc
      (Real.sqrt (T : ℝ) * (2 * u)) ^ 2 = (Real.sqrt (T : ℝ)) ^ 2 * (2 * u) ^ 2 := by ring
      _ = (T : ℝ) * (4 * u ^ 2) := by
        rw [Real.sq_sqrt hT_nonneg]
        ring
  rw [hsq_rhs] at hsq_tv
  have hT_lower1 : 1 / (36 * u ^ 2) ≤ (T : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hT_lower2 : b0 ^ 2 / (576 * eps ^ 2) ≤ (T : ℝ) := by
    have heq : b0 ^ 2 / (576 * eps ^ 2) = 1 / (36 * u ^ 2) := by
      have h4eps : 4 * eps = u * b0 := hu_mul.symm
      calc
        b0 ^ 2 / (576 * eps ^ 2) = b0 ^ 2 / (36 * (4 * eps) ^ 2) := by ring
        _ = b0 ^ 2 / (36 * (u * b0) ^ 2) := by rw [h4eps]
        _ = (b0 ^ 2) / ((36 * u ^ 2) * b0 ^ 2) := by ring
        _ = 1 / (36 * u ^ 2) := by
          rw [one_div]
          exact div_mul_cancel_right₀ (pow_ne_zero 2 hb0_ne) (36 * u ^ 2)
    rw [heq]
    exact hT_lower1
  exact ⟨hamp_neg_ge_alpha.trans hamp_neg_le_pos, hamp_pos_le_beta, hamp_neg_ge_alpha,
    hamp_neg_le_pos.trans hamp_pos_le_beta, hamp_diff_gt, hno_est, hT_lower1, hT_lower2⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiased
