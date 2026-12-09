import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiased
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceTraceNorm
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.InstrumentPureDistance
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Biased fresh-device multi-step runs: coherent overlap floor and classical Stinespring cap

This module closes Gap A and Gap B from `fresh-device-discrimination.md` §4 and `R56.md` §9
at the level of multi-step `queryRun` evolutions with arbitrary finite reference registers `R`,
retained flag histories, common isometric controls, and terminal quantum instruments:

1. **Biased Coherent `LinearIsometry` & Multi-Step `queryRun` Overlap Lower Bound (Gap A)**:
   - Lifts `biasedCoherent2 p K eta` to `biasedQueryIso2 R p hp0 hp1 K hK eta` on
     `Space R 2 n = EuclideanSpace ℂ (FlagIndex (Fin 2 × R) n)`.
   - Proves the single-step cross-Gram identity in terms of the lifted Pauli-`Y` operator
     `yOp R n`, together with self-adjointness and isometry of `yOp R n`.
   - Proves the orthogonal decomposition `y = inner ℂ x y • x + orthResidual x y` with
     `‖orthResidual x y‖ = sqrt (1 - ‖inner ℂ x y‖ ^ 2)`, deduces the single-step overlap
     recurrence lower bound, proves monotonicity of `biasedStep` on `[0, 1]`, and establishes
     by induction on `T` that `biasedOverlapFloor p (phi - theta) T` lower-bounds the `T`-step
     `queryRun` overlap for arbitrary common isometric controls and unit initial states.
   - Combines with `instrument_euclidean_tv_le_sqrt_fidelity` to bound the terminal outcome total
     variation distance of any finite `Instrument` on the biased coherent `queryRun`.
   - Formalizes the general single-step attaining qubit state pair
     `(biasedStepLeft r gamma, biasedStepRight r gamma)` on `Fin 2 → ℂ` and proves its exact
     `biasedGram2` quadratic form and attainment of `biasedStep p delta r`.

2. **Late-Classical Biased Stinespring Purified `queryRun` & Universal Finite-Budget Cap (Gap B)**:
   - Constructs the explicit 4-branch Stinespring purified single-call matrices
     `classicalPurifiedLeft p K theta` and `classicalPurifiedRight p K phi` on
     `(Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)`.
   - Proves that both purifications are isometries (`Mᴴ * M = 1`), that within each visible sign
     block `s ∈ {false, true}` the reduced branch Gram equals `p • 1` (for `s = false`) and
     `(1 - p) • 1` (for `s = true`), and that their full single-call cross-Gram is literally scalar:
     `(classicalPurifiedLeft p K theta)ᴴ * classicalPurifiedRight p K phi =
       (classicalBiasedKappa p (Real.cos (phi - theta)) : ℂ) • (1 : M2)`.
   - Lifts both purifications to `LinearIsometry` steps `classicalPurifiedLeftIso` and
     `classicalPurifiedRightIso` on `Space R 2 (2 * n)` and proves that for any common isometric
     controls and unit initial state, the `T`-step `queryRun` inner product is literally
     `(classicalBiasedKappa p (Real.cos (phi - theta)) : ℂ) ^ T`, so any terminal `Instrument`
     has total variation distance at most
     `sqrt (1 - classicalBiasedKappa p (Real.cos (phi - theta)) ^ (2 * T)) < 1` at every finite `T`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiasedRun

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open FreshDeviceAttainment FreshDeviceQubitFeedback FreshDeviceTraceNorm FreshDeviceBiased
open scoped BigOperators Kronecker InnerProductSpace

/-! ## 1. Biased Coherent `LinearIsometry` and Lifted Pauli-`Y` Cross-Gram (Gap A, Part 1) -/

/-- Pauli-`Y` matrix `!![0, -i; i, 0]` on `Fin 2`. -/
def pauliY : M2 :=
  !![0, -Complex.I;
     Complex.I, 0]

theorem pauliY_self_adjoint : pauliYᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.conjTranspose_apply]

theorem pauliY_involution : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_isometry : pauliYᴴ * pauliY = 1 := by
  rw [pauliY_self_adjoint, pauliY_involution]

/-- Decomposition of `biasedGram2 p delta` into `(cos delta) • 1 - i (2p - 1) (sin delta) • pauliY`. -/
theorem biasedGram2_eq_cos_sub_pauliY (p delta : ℝ) :
    biasedGram2 p delta =
      (Real.cos delta : ℂ) • (1 : M2) -
        (Complex.I * ((2 * p - 1 : ℝ) : ℂ) * (Real.sin delta : ℂ)) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [biasedGram2, rotation2, pauliY, Matrix.smul_apply]; ring
  · simp [biasedGram2, rotation2, pauliY, Matrix.smul_apply]; ring_nf; simp [Complex.I_sq]
  · simp [biasedGram2, rotation2, pauliY, Matrix.smul_apply]; ring_nf; simp [Complex.I_sq]; ring
  · simp [biasedGram2, rotation2, pauliY, Matrix.smul_apply]; ring

/-- Append one fresh binary flag with biased branch amplitudes `sqrt p` and `sqrt (1 - p)`. -/
def appendBiasedFlag {I : Type*} (p : ℝ) (A B : Matrix I I ℂ) : Matrix (I ⊕ I) I ℂ :=
  Matrix.fromRows ((Real.sqrt p : ℂ) • A) ((Real.sqrt (1 - p) : ℂ) • B)

private theorem star_sqrt_mul_sqrt (q : ℝ) (hq : 0 ≤ q) :
    star (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [← pow_two]
  exact_mod_cast Real.sq_sqrt hq

private theorem sqrt_mul_star_sqrt (q : ℝ) (hq : 0 ≤ q) :
    (Real.sqrt q : ℂ) * star (Real.sqrt q : ℂ) = (q : ℂ) := by
  rw [mul_comm, star_sqrt_mul_sqrt q hq]

theorem appendBiasedFlag_cross {I : Type*} [Fintype I]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B C D : Matrix I I ℂ) :
    (appendBiasedFlag p A B)ᴴ * appendBiasedFlag p C D =
      (p : ℂ) • (Aᴴ * C) + (((1 - p : ℝ) : ℂ) • (Bᴴ * D)) := by
  unfold appendBiasedFlag
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sqrt_mul_star_sqrt p hp0, sqrt_mul_star_sqrt (1 - p) (sub_nonneg.mpr hp1)]

theorem appendBiasedFlag_lift_cross (R : Type*) [Fintype R] [DecidableEq R]
    {d : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B C D : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (appendBiasedFlag p (liftMatrix R A n) (liftMatrix R B n))ᴴ *
        appendBiasedFlag p (liftMatrix R C n) (liftMatrix R D n) =
      liftMatrix R ((appendBiasedFlag p A B)ᴴ * appendBiasedFlag p C D) n := by
  rw [appendBiasedFlag_cross p hp0 hp1, appendBiasedFlag_cross p hp0 hp1,
    liftMatrix_add, liftMatrix_smul, liftMatrix_smul, liftMatrix_cross, liftMatrix_cross]

section BiasedReference

variable (R : Type*) [Fintype R] [DecidableEq R]

/-- Biased coherent single-call matrix on `FlagIndex (Fin 2 × R) n`, appending a fresh
biased sign flag while acting as `rawBranch2 K eta s` on `Fin 2` and identity on `R` and old flags. -/
def biasedQueryMatrix2 (p : ℝ) (K : M2) (eta : ℝ) (n : ℕ) :
    Matrix (FlagIndex (Fin 2 × R) (n + 1)) (FlagIndex (Fin 2 × R) n) ℂ :=
  appendBiasedFlag p
    (liftMatrix R (rawBranch2 K eta false) n)
    (liftMatrix R (rawBranch2 K eta true) n)

theorem biasedQueryMatrix2_cross (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (n : ℕ) :
    (biasedQueryMatrix2 R p K theta n)ᴴ * biasedQueryMatrix2 R p K phi n =
      liftMatrix R (biasedGram2 p (phi - theta)) n := by
  change
    (appendBiasedFlag p (liftMatrix R (rawBranch2 K theta false) n)
      (liftMatrix R (rawBranch2 K theta true) n) :
        Matrix (FlagIndex (Fin 2 × R) n ⊕ FlagIndex (Fin 2 × R) n)
          (FlagIndex (Fin 2 × R) n) ℂ)ᴴ *
      appendBiasedFlag p (liftMatrix R (rawBranch2 K phi false) n)
        (liftMatrix R (rawBranch2 K phi true) n) = _
  calc
    _ = liftMatrix R
        ((appendBiasedFlag p (rawBranch2 K theta false) (rawBranch2 K theta true))ᴴ *
          appendBiasedFlag p (rawBranch2 K phi false) (rawBranch2 K phi true)) n :=
      appendBiasedFlag_lift_cross R p hp0 hp1
        (rawBranch2 K theta false) (rawBranch2 K theta true)
        (rawBranch2 K phi false) (rawBranch2 K phi true) n
    _ = liftMatrix R (biasedGram2 p (phi - theta)) n := by
      change liftMatrix R ((biasedCoherent2 p K theta)ᴴ * biasedCoherent2 p K phi) n = _
      rw [biasedCoherent2_cross p hp0 hp1 K hK]

theorem biasedQueryMatrix2_isometry (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (eta : ℝ) (n : ℕ) :
    (biasedQueryMatrix2 R p K eta n)ᴴ * biasedQueryMatrix2 R p K eta n = 1 := by
  rw [biasedQueryMatrix2_cross R p hp0 hp1 K hK, sub_self, biasedGram2_zero, liftMatrix_one]

/-- Lifted biased coherent single-call `LinearIsometry` on `Space R 2 n`. -/
def biasedQueryIso2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (eta : ℝ) (n : ℕ) : Space R 2 n →ₗᵢ[ℂ] Space R 2 (n + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (biasedQueryMatrix2 R p K eta n)
    (biasedQueryMatrix2_isometry R p hp0 hp1 K hK eta n)

theorem lift_pauliY_isometry (n : ℕ) :
    (liftMatrix R pauliY n)ᴴ * liftMatrix R pauliY n = 1 := by
  rw [liftMatrix_cross, pauliY_isometry, liftMatrix_one]

omit [Fintype R] in
theorem lift_pauliY_self_adjoint (n : ℕ) :
    (liftMatrix R pauliY n)ᴴ = liftMatrix R pauliY n := by
  rw [← liftMatrix_star, pauliY_self_adjoint]

/-- Lifted Pauli-`Y` linear isometry on `Space R 2 n`. -/
def yOp (n : ℕ) : Space R 2 n →ₗᵢ[ℂ] Space R 2 n :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (liftMatrix R pauliY n) (lift_pauliY_isometry R n)

/-- `yOp R n` is self-adjoint with respect to the complex inner product on `Space R 2 n`. -/
theorem yOp_inner_self_adjoint (n : ℕ) (x y : Space R 2 n) :
    inner ℂ (yOp R n x) y = inner ℂ x (yOp R n y) := by
  have hy : (1 : Matrix (FlagIndex (Fin 2 × R) n) (FlagIndex (Fin 2 × R) n) ℂ).toEuclideanLin y = y := by
    change WithLp.toLp 2 ((1 : Matrix _ _ ℂ) *ᵥ y.ofLp) = y
    rw [Matrix.one_mulVec]
  change inner ℂ ((liftMatrix R pauliY n).toEuclideanLin x) y =
    inner ℂ x ((liftMatrix R pauliY n).toEuclideanLin y)
  conv_lhs => rw [← hy]
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, Matrix.mul_one, lift_pauliY_self_adjoint]

/-- Single-step cross-Gram identity for `biasedQueryIso2` on `Space R 2 n`. -/
theorem biasedQueryIso2_cross (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (n : ℕ) (x y : Space R 2 n) :
    inner ℂ (biasedQueryIso2 R p hp0 hp1 K hK theta n x)
      (biasedQueryIso2 R p hp0 hp1 K hK phi n y) =
      (Real.cos (phi - theta) : ℂ) * inner ℂ x y -
        Complex.I * ((2 * p - 1 : ℝ) : ℂ) * (Real.sin (phi - theta) : ℂ) *
          inner ℂ x (yOp R n y) := by
  have h1 : (1 : Matrix (FlagIndex (Fin 2 × R) n) (FlagIndex (Fin 2 × R) n) ℂ).toEuclideanLin y = y := by
    change WithLp.toLp 2 ((1 : Matrix _ _ ℂ) *ᵥ y.ofLp) = y
    rw [Matrix.one_mulVec]
  change inner ℂ ((biasedQueryMatrix2 R p K theta n).toEuclideanLin x)
    ((biasedQueryMatrix2 R p K phi n).toEuclideanLin y) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, biasedQueryMatrix2_cross R p hp0 hp1 K hK,
    biasedGram2_eq_cos_sub_pauliY, liftMatrix_sub, liftMatrix_smul, liftMatrix_smul,
    liftMatrix_one]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, inner_smul_right, h1]
  rfl

end BiasedReference

/-! ## 2. Orthogonal Decomposition, Single-Step Bound, Monotonicity, and `T`-Step `queryRun` (Gap A, Part 2) -/

section HilbertBiasedOverlap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Orthogonal residual `w = y - ⟨x, y⟩ • x` of `y` relative to a unit vector `x`. -/
def orthResidual (x y : E) : E :=
  y - inner ℂ x y • x

theorem orthResidual_decomp (x y : E) :
    y = inner ℂ x y • x + orthResidual x y :=
  (add_sub_cancel (inner ℂ x y • x) y).symm

theorem inner_orthResidual_eq_zero (x y : E) (hx : ‖x‖ = 1) :
    inner ℂ x (orthResidual x y) = 0 := by
  unfold orthResidual
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  simp

theorem norm_orthResidual_sq (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖orthResidual x y‖ ^ 2 = 1 - ‖inner ℂ x y‖ ^ 2 := by
  let z : ℂ := inner ℂ x y
  let w : E := orthResidual x y
  have hxw : inner ℂ x w = 0 := inner_orthResidual_eq_zero x y hx
  have hwx : inner ℂ w x = 0 := by
    rw [← _root_.inner_conj_symm, hxw, map_zero]
  have hy_decomp : y = z • x + w := orthResidual_decomp x y
  have hy_inner : inner ℂ y y = ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hy_decomp]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_self_eq_norm_sq_to_K (z • x), inner_self_eq_norm_sq_to_K w,
      inner_smul_left, inner_smul_right, hxw, hwx,
      norm_smul, hx]
    simp
  have hy_norm : inner ℂ y y = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hy]
    simp
  have hre := congrArg Complex.re (hy_inner.symm.trans hy_norm)
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  linarith

theorem norm_orthResidual (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖orthResidual x y‖ = Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2) := by
  rw [← norm_orthResidual_sq x y hx hy, Real.sqrt_sq (norm_nonneg _)]

/-- For any self-adjoint operator `Y` on `E`, the expectation `inner ℂ x (Y x)` has zero
imaginary part (is real). -/
theorem self_adjoint_inner_self_im_zero (Y : E →ₗᵢ[ℂ] E)
    (hY_sa : ∀ u v : E, inner ℂ (Y u) v = inner ℂ u (Y v)) (x : E) :
    (inner ℂ x (Y x)).im = 0 := by
  have hconj : (starRingEnd ℂ) (inner ℂ x (Y x)) = inner ℂ x (Y x) :=
    (_root_.inner_conj_symm (Y x) x).trans (hY_sa x x)
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- General Hilbert-space single-step biased overlap lower bound:
if `inner ℂ (W₀ x) (W₁ y) = c * inner ℂ x y - i * m * s * inner ℂ x (Y y)` for a
self-adjoint linear isometry `Y` and `0 ≤ c`, then for unit vectors `x, y`:
`max 0 (c * ‖inner ℂ x y‖ - |m| * |s| * sqrt (1 - ‖inner ℂ x y‖ ^ 2)) ≤ ‖inner ℂ (W₀ x) (W₁ y)‖`. -/
theorem biased_cross_overlap_lower
    (c m s : ℝ)
    (W₀ W₁ : E →ₗᵢ[ℂ] F) (Y : E →ₗᵢ[ℂ] E)
    (hY_sa : ∀ u v : E, inner ℂ (Y u) v = inner ℂ u (Y v))
    (hcross : ∀ u v : E, inner ℂ (W₀ u) (W₁ v) =
      (c : ℂ) * inner ℂ u v -
        Complex.I * (m : ℂ) * (s : ℂ) * inner ℂ u (Y v))
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    max 0 (c * ‖inner ℂ x y‖ - |m| * |s| * Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2)) ≤
      ‖inner ℂ (W₀ x) (W₁ y)‖ := by
  let z : ℂ := inner ℂ x y
  let w : E := orthResidual x y
  let q : ℂ := inner ℂ x (Y x)
  let u : ℂ := (c : ℂ) - Complex.I * (m : ℂ) * (s : ℂ) * q
  have hq_im : q.im = 0 := self_adjoint_inner_self_im_zero Y hY_sa x
  have hq_eq : q = (q.re : ℂ) := by
    apply Complex.ext <;> simp [hq_im]
  have hu_re : u.re = c := by
    dsimp only [u]
    rw [hq_eq]
    have hmul : Complex.I * (m : ℂ) * (s : ℂ) * (q.re : ℂ) =
        Complex.I * ((m * s * q.re : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hmul]
    simp
  have hc_le_u : c ≤ ‖u‖ := by
    calc
      c = u.re := hu_re.symm
      _ ≤ |u.re| := le_abs_self u.re
      _ ≤ ‖u‖ := Complex.abs_re_le_norm u
  have hzu_lower : c * ‖z‖ ≤ ‖z * u‖ := by
    rw [norm_mul, mul_comm ‖z‖ ‖u‖]
    exact mul_le_mul_of_nonneg_right hc_le_u (norm_nonneg z)
  have hy_decomp : y = z • x + w := orthResidual_decomp x y
  have hYy : inner ℂ x (Y y) = z * q + inner ℂ x (Y w) := by
    conv_lhs => rw [hy_decomp]
    rw [map_add, map_smul, inner_add_right, inner_smul_right]
  have hid : inner ℂ (W₀ x) (W₁ y) + Complex.I * (m : ℂ) * (s : ℂ) * inner ℂ x (Y w) =
      z * u := by
    rw [hcross x y, hYy]
    dsimp only [u, z, q]
    ring
  have hYw_norm : ‖inner ℂ x (Y w)‖ ≤ Real.sqrt (1 - ‖z‖ ^ 2) := by
    calc
      ‖inner ℂ x (Y w)‖ ≤ ‖x‖ * ‖Y w‖ := norm_inner_le_norm x (Y w)
      _ = ‖w‖ := by rw [hx, one_mul, LinearIsometry.norm_map]
      _ = Real.sqrt (1 - ‖z‖ ^ 2) := norm_orthResidual x y hx hy
  have hrem_norm :
      ‖Complex.I * (m : ℂ) * (s : ℂ) * inner ℂ x (Y w)‖ ≤
        |m| * |s| * Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hYw_norm (mul_nonneg (abs_nonneg m) (abs_nonneg s))
  have htri := norm_add_le (inner ℂ (W₀ x) (W₁ y))
    (Complex.I * (m : ℂ) * (s : ℂ) * inner ℂ x (Y w))
  rw [hid] at htri
  exact max_le (norm_nonneg _) (by linarith)

end HilbertBiasedOverlap

/-- Monotonicity of the one-step function `r ↦ max 0 (c * r - beta * sqrt (1 - r ^ 2))`
on `[0, 1]` when `0 ≤ c` and `0 ≤ beta`. -/
theorem max_cos_sub_sqrt_mono (c beta r₁ r₂ : ℝ)
    (hc0 : 0 ≤ c) (hbeta0 : 0 ≤ beta)
    (hr₁0 : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    max 0 (c * r₁ - beta * Real.sqrt (1 - r₁ ^ 2)) ≤
      max 0 (c * r₂ - beta * Real.sqrt (1 - r₂ ^ 2)) := by
  apply max_le_max (le_refl 0)
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁0 hr₁₂ 2
  have hsqrt : Real.sqrt (1 - r₂ ^ 2) ≤ Real.sqrt (1 - r₁ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have h1 : c * r₁ ≤ c * r₂ := mul_le_mul_of_nonneg_left hr₁₂ hc0
  have h2 : beta * Real.sqrt (1 - r₂ ^ 2) ≤ beta * Real.sqrt (1 - r₁ ^ 2) :=
    mul_le_mul_of_nonneg_left hsqrt hbeta0
  linarith

theorem biasedBeta_nonneg (p delta : ℝ) : 0 ≤ biasedBeta p delta := by
  unfold biasedBeta
  exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Monotonicity of `biasedStep p delta` on `[0, ∞)` when `0 ≤ cos delta`. -/
theorem biasedStep_mono (p delta r₁ r₂ : ℝ)
    (hc0 : 0 ≤ Real.cos delta) (hr₁0 : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    biasedStep p delta r₁ ≤ biasedStep p delta r₂ :=
  max_cos_sub_sqrt_mono (Real.cos delta) (biasedBeta p delta) r₁ r₂
    hc0 (biasedBeta_nonneg p delta) hr₁0 hr₁₂

theorem biasedOverlapFloor_le_one (p delta : ℝ) (n : ℕ) :
    biasedOverlapFloor p delta n ≤ 1 := by
  induction n with
  | zero => norm_num [biasedOverlapFloor]
  | succ n ih =>
      simp only [biasedOverlapFloor, biasedStep]
      apply max_le (by norm_num)
      have hq0 : 0 ≤ biasedOverlapFloor p delta n := biasedOverlapFloor_nonneg p delta n
      have hbeta : 0 ≤ biasedBeta p delta * Real.sqrt (1 - biasedOverlapFloor p delta n ^ 2) :=
        mul_nonneg (biasedBeta_nonneg p delta) (Real.sqrt_nonneg _)
      have hcos : Real.cos delta ≤ 1 := Real.cos_le_one delta
      nlinarith

/-- Sequence comparison lemma for `biasedOverlapFloor`. -/
theorem biasedOverlapFloor_le_sequence (p delta : ℝ) (hc0 : 0 ≤ Real.cos delta)
    (r : ℕ → ℝ) (hzero : 1 ≤ r 0)
    (hstep : ∀ n, biasedStep p delta (r n) ≤ r (n + 1)) (n : ℕ) :
    biasedOverlapFloor p delta n ≤ r n := by
  induction n with
  | zero => simpa only [biasedOverlapFloor_zero] using hzero
  | succ n ih =>
      simp only [biasedOverlapFloor]
      exact (biasedStep_mono p delta _ _ hc0
        (biasedOverlapFloor_nonneg p delta n) ih).trans (hstep n)

section BiasedRunBounds

variable (R : Type) [Fintype R] [DecidableEq R]

/-- Single-step overlap lower bound for `biasedQueryIso2` on `Space R 2 n`. -/
theorem biasedQueryIso2_step_overlap_lower
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ)
    (n : ℕ) (x y : Space R 2 n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    biasedStep p (phi - theta) ‖inner ℂ x y‖ ≤
      ‖inner ℂ (biasedQueryIso2 R p hp0 hp1 K hK theta n x)
        (biasedQueryIso2 R p hp0 hp1 K hK phi n y)‖ := by
  unfold biasedStep biasedBeta
  exact biased_cross_overlap_lower
    (Real.cos (phi - theta)) (2 * p - 1) (Real.sin (phi - theta))
    (biasedQueryIso2 R p hp0 hp1 K hK theta n)
    (biasedQueryIso2 R p hp0 hp1 K hK phi n)
    (yOp R n) (yOp_inner_self_adjoint R n)
    (biasedQueryIso2_cross R p hp0 hp1 K hK theta phi n)
    x y hx hy

/-- `T`-step `queryRun` overlap lower bound for the biased coherent qubit device with
arbitrary finite reference `R`, retained flag histories, and common isometric controls. -/
theorem actual_biased_coherent_run_overlap
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    biasedOverlapFloor p (phi - theta) T ≤
      ‖inner ℂ (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T)
        (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T)‖ := by
  apply biasedOverlapFloor_le_sequence p (phi - theta) hc0
    (fun n => ‖inner ℂ (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial n)
      (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial n)‖)
  · simp only [queryRun]
    rw [inner_self_eq_norm_sq_to_K]
    simp [hnorm]
  · intro n
    have h₀ : ‖control n (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial n)‖ = 1 := by
      rw [LinearIsometry.norm_map, queryRun_norm, hnorm]
    have h₁ : ‖control n (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial n)‖ = 1 := by
      rw [LinearIsometry.norm_map, queryRun_norm, hnorm]
    have h := biasedQueryIso2_step_overlap_lower R p hp0 hp1 K hK theta phi n
      (control n (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial n))
      (control n (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial n))
      h₀ h₁
    simpa only [queryRun, LinearIsometry.inner_map_map] using h

/-- Terminal quantum `Instrument` total-variation upper bound on the biased coherent `queryRun`. -/
theorem actual_biased_coherent_run_instrument_tv
    (O : Type) [Fintype O] [DecidableEq O] (D E : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T).ofLp)) o| ≤
      Real.sqrt (1 - (biasedOverlapFloor p (phi - theta) T) ^ 2) := by
  let x := queryRun (biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T
  let y := queryRun (biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T
  have hx : ‖x‖ = 1 := by rw [queryRun_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [queryRun_norm, hnorm]
  have htv := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity e I x y hx hy
  have ho := actual_biased_coherent_run_overlap R p hp0 hp1 K hK theta phi hc0 control initial hnorm T
  have hsq := (sq_le_sq₀ (biasedOverlapFloor_nonneg p (phi - theta) T)
    (norm_nonneg (inner ℂ x y))).mpr ho
  exact htv.trans (Real.sqrt_le_sqrt (sub_le_sub_left hsq 1))

end BiasedRunBounds

/-! ## 3. General Single-Step Attaining Qubit State Pair `(biasedStepLeft, biasedStepRight)` (Gap A, Part 3) -/

/-- Left qubit state `![sqrt((1+r)/2), -sqrt((1-r)/2) * exp(i * gamma)]` from
`fresh-device-discrimination.md` §4 (line 245) and `R56.md` §9 (line 660). -/
def biasedStepLeft (r gamma : ℝ) : Fin 2 → ℂ :=
  ![(amplitudeA r : ℂ), -(amplitudeB r : ℂ) * Complex.exp (Complex.I * (gamma : ℂ))]

/-- Right qubit state `![sqrt((1+r)/2), sqrt((1-r)/2) * exp(i * gamma)]` from
`fresh-device-discrimination.md` §4 (line 245) and `R56.md` §9 (line 660). -/
def biasedStepRight (r gamma : ℝ) : Fin 2 → ℂ :=
  ![(amplitudeA r : ℂ), (amplitudeB r : ℂ) * Complex.exp (Complex.I * (gamma : ℂ))]

private theorem star_exp_I_real (gamma : ℝ) :
    star (Complex.exp (Complex.I * (gamma : ℂ))) =
      Complex.exp (-(Complex.I * (gamma : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private theorem star_exp_I_mul_exp_I (gamma : ℝ) :
    star (Complex.exp (Complex.I * (gamma : ℂ))) *
      Complex.exp (Complex.I * (gamma : ℂ)) = 1 := by
  rw [star_exp_I_real, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem exp_I_add_star_exp_I (gamma : ℝ) :
    Complex.exp (Complex.I * (gamma : ℂ)) +
      star (Complex.exp (Complex.I * (gamma : ℂ))) =
      2 * (Real.cos gamma : ℂ) := by
  rw [star_exp_I_real,
    show -(Complex.I * (gamma : ℂ)) = (-(gamma : ℂ)) * Complex.I by ring,
    show Complex.I * (gamma : ℂ) = (gamma : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

private theorem two_mul_amplitudeA_mul_amplitudeB (r : ℝ) (hr0 : -1 ≤ r) (hr1 : r ≤ 1) :
    2 * amplitudeA r * amplitudeB r = Real.sqrt (1 - r ^ 2) := by
  unfold amplitudeA amplitudeB
  have h1 : 0 ≤ (1 + r) / 2 := by linarith
  have h2 : 0 ≤ (1 - r) / 2 := by linarith
  calc
    2 * Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 - r) / 2) =
        Real.sqrt (2 ^ 2) * Real.sqrt (((1 + r) / 2) * ((1 - r) / 2)) := by
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, ← Real.sqrt_mul h1]
    _ = Real.sqrt (2 ^ 2 * (((1 + r) / 2) * ((1 - r) / 2))) := by
      rw [← Real.sqrt_mul (by positivity)]
    _ = Real.sqrt (1 - r ^ 2) := by
      congr 1
      ring

/-- Normalization, inner product `r`, Pauli-`Y` matrix element `-i sqrt(1 - r^2) cos gamma`,
and exact `biasedGram2 p delta` pairing for `(biasedStepLeft r gamma, biasedStepRight r gamma)`. -/
theorem biasedStepPair_gram_and_cross (p delta r gamma : ℝ)
    (hr0 : -1 ≤ r) (hr1 : r ≤ 1) :
    star (biasedStepLeft r gamma) ⬝ᵥ biasedStepLeft r gamma = 1 ∧
      star (biasedStepRight r gamma) ⬝ᵥ biasedStepRight r gamma = 1 ∧
      star (biasedStepLeft r gamma) ⬝ᵥ biasedStepRight r gamma = (r : ℂ) ∧
      star (biasedStepLeft r gamma) ⬝ᵥ (pauliY *ᵥ biasedStepRight r gamma) =
        -Complex.I * (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.cos gamma : ℂ) ∧
      star (biasedStepLeft r gamma) ⬝ᵥ
          (biasedGram2 p delta *ᵥ biasedStepRight r gamma) =
        ((Real.cos delta * r -
          (2 * p - 1) * Real.sin delta * Real.sqrt (1 - r ^ 2) * Real.cos gamma : ℝ) : ℂ) := by
  have hA2 : amplitudeA r ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hB2 : amplitudeB r ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  have hAB : 2 * amplitudeA r * amplitudeB r = Real.sqrt (1 - r ^ 2) :=
    two_mul_amplitudeA_mul_amplitudeB r hr0 hr1
  have hexp1 : star (Complex.exp (Complex.I * (gamma : ℂ))) *
      Complex.exp (Complex.I * (gamma : ℂ)) = 1 := star_exp_I_mul_exp_I gamma
  have hexp_sum : Complex.exp (Complex.I * (gamma : ℂ)) +
      star (Complex.exp (Complex.I * (gamma : ℂ))) = 2 * (Real.cos gamma : ℂ) :=
    exp_I_add_star_exp_I gamma
  have hleft : star (biasedStepLeft r gamma) ⬝ᵥ biasedStepLeft r gamma = 1 := by
    calc
      star (biasedStepLeft r gamma) ⬝ᵥ biasedStepLeft r gamma =
          (amplitudeA r : ℂ) ^ 2 +
            (amplitudeB r : ℂ) ^ 2 *
              (star (Complex.exp (Complex.I * (gamma : ℂ))) *
                Complex.exp (Complex.I * (gamma : ℂ))) := by
        simp [biasedStepLeft, dotProduct, Fin.sum_univ_two]
        ring
      _ = ((amplitudeA r ^ 2 + amplitudeB r ^ 2 : ℝ) : ℂ) := by
        rw [hexp1, mul_one]
        push_cast
        ring
      _ = 1 := by
        rw [hA2, hB2]
        push_cast
        ring
  have hright : star (biasedStepRight r gamma) ⬝ᵥ biasedStepRight r gamma = 1 := by
    calc
      star (biasedStepRight r gamma) ⬝ᵥ biasedStepRight r gamma =
          (amplitudeA r : ℂ) ^ 2 +
            (amplitudeB r : ℂ) ^ 2 *
              (star (Complex.exp (Complex.I * (gamma : ℂ))) *
                Complex.exp (Complex.I * (gamma : ℂ))) := by
        simp [biasedStepRight, dotProduct, Fin.sum_univ_two]
        ring
      _ = ((amplitudeA r ^ 2 + amplitudeB r ^ 2 : ℝ) : ℂ) := by
        rw [hexp1, mul_one]
        push_cast
        ring
      _ = 1 := by
        rw [hA2, hB2]
        push_cast
        ring
  have hinner : star (biasedStepLeft r gamma) ⬝ᵥ biasedStepRight r gamma = (r : ℂ) := by
    calc
      star (biasedStepLeft r gamma) ⬝ᵥ biasedStepRight r gamma =
          (amplitudeA r : ℂ) ^ 2 -
            (amplitudeB r : ℂ) ^ 2 *
              (star (Complex.exp (Complex.I * (gamma : ℂ))) *
                Complex.exp (Complex.I * (gamma : ℂ))) := by
        simp [biasedStepLeft, biasedStepRight, dotProduct, Fin.sum_univ_two]
        ring
      _ = ((amplitudeA r ^ 2 - amplitudeB r ^ 2 : ℝ) : ℂ) := by
        rw [hexp1, mul_one]
        push_cast
        ring
      _ = (r : ℂ) := by
        rw [hA2, hB2]
        push_cast
        ring
  have hY : star (biasedStepLeft r gamma) ⬝ᵥ (pauliY *ᵥ biasedStepRight r gamma) =
      -Complex.I * (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.cos gamma : ℂ) := by
    calc
      star (biasedStepLeft r gamma) ⬝ᵥ (pauliY *ᵥ biasedStepRight r gamma) =
          -Complex.I * (amplitudeA r : ℂ) * (amplitudeB r : ℂ) *
            (Complex.exp (Complex.I * (gamma : ℂ)) +
              star (Complex.exp (Complex.I * (gamma : ℂ)))) := by
        simp [biasedStepLeft, biasedStepRight, pauliY, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        ring
      _ = -Complex.I * ((2 * amplitudeA r * amplitudeB r : ℝ) : ℂ) * (Real.cos gamma : ℂ) := by
        rw [hexp_sum]
        push_cast
        ring
      _ = -Complex.I * (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.cos gamma : ℂ) := by
        rw [hAB]
  refine ⟨hleft, hright, hinner, hY, ?_⟩
  rw [biasedGram2_eq_cos_sub_pauliY, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hinner, hY]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    (Real.cos delta : ℂ) * (r : ℂ) -
        Complex.I * ((2 * p - 1 : ℝ) : ℂ) * (Real.sin delta : ℂ) *
          (-Complex.I * (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.cos gamma : ℂ)) =
      (Real.cos delta : ℂ) * (r : ℂ) +
        (Complex.I * Complex.I) * ((2 * p - 1 : ℝ) : ℂ) * (Real.sin delta : ℂ) *
          (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.cos gamma : ℂ) := by ring
    _ = ((Real.cos delta * r -
          (2 * p - 1) * Real.sin delta * Real.sqrt (1 - r ^ 2) * Real.cos gamma : ℝ) : ℂ) := by
      rw [hI2]
      push_cast
      ring

/-! ## 4. Late-Classical Biased Stinespring Purified Single-Call Matrices (Gap B, Part 1) -/

/-- Positive-sign purification overlap factor `lambda_+ = min p (1 - p) / p`. -/
def lambdaPos (p : ℝ) : ℝ := min p (1 - p) / p

/-- Negative-sign purification overlap factor `lambda_- = min p (1 - p) / (1 - p)`. -/
def lambdaNeg (p : ℝ) : ℝ := min p (1 - p) / (1 - p)

theorem lambdaPos_bounds (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ lambdaPos p ∧ lambdaPos p ≤ 1 ∧ p * lambdaPos p = min p (1 - p) := by
  unfold lambdaPos
  have hmin0 : 0 ≤ min p (1 - p) := le_min (le_of_lt hp0) (sub_nonneg.mpr (le_of_lt hp1))
  have hmin_le : min p (1 - p) ≤ p := min_le_left p (1 - p)
  refine ⟨div_nonneg hmin0 (le_of_lt hp0), (div_le_one hp0).mpr hmin_le, ?_⟩
  exact mul_div_cancel₀ (min p (1 - p)) (ne_of_gt hp0)

theorem lambdaNeg_bounds (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ lambdaNeg p ∧ lambdaNeg p ≤ 1 ∧ (1 - p) * lambdaNeg p = min p (1 - p) := by
  unfold lambdaNeg
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hmin0 : 0 ≤ min p (1 - p) := le_min (le_of_lt hp0) (le_of_lt h1p)
  have hmin_le : min p (1 - p) ≤ 1 - p := min_le_right p (1 - p)
  refine ⟨div_nonneg hmin0 (le_of_lt h1p), (div_le_one h1p).mpr hmin_le, ?_⟩
  exact mul_div_cancel₀ (min p (1 - p)) (ne_of_gt h1p)

/-- Visible `s = false` environment block of the `theta`-world Stinespring purification:
places `(sqrt p) • rawBranch2 K theta false` in slot `(false, false)` and `0` in `(false, true)`. -/
def classicalBlockLeftFalse (p : ℝ) (K : M2) (theta : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.fromRows ((Real.sqrt p : ℂ) • rawBranch2 K theta false) 0

/-- Visible `s = true` environment block of the `theta`-world Stinespring purification:
places `(sqrt (1 - p)) • rawBranch2 K theta true` in slot `(true, false)` and `0` in `(true, true)`. -/
def classicalBlockLeftTrue (p : ℝ) (K : M2) (theta : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.fromRows ((Real.sqrt (1 - p) : ℂ) • rawBranch2 K theta true) 0

/-- Visible `s = false` environment block of the `phi`-world Stinespring purification:
splits weight `p` across `(false, false)` and `(false, true)` with amplitudes
`sqrt p * lambdaPos p` and `sqrt p * sqrt (1 - lambdaPos p ^ 2)`. -/
def classicalBlockRightFalse (p : ℝ) (K : M2) (phi : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.fromRows
    (((Real.sqrt p * lambdaPos p : ℝ) : ℂ) • rawBranch2 K phi false)
    (((Real.sqrt p * Real.sqrt (1 - lambdaPos p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi false)

/-- Visible `s = true` environment block of the `phi`-world Stinespring purification:
splits weight `1 - p` across `(true, false)` and `(true, true)` with amplitudes
`sqrt (1 - p) * lambdaNeg p` and `sqrt (1 - p) * sqrt (1 - lambdaNeg p ^ 2)`. -/
def classicalBlockRightTrue (p : ℝ) (K : M2) (phi : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.fromRows
    (((Real.sqrt (1 - p) * lambdaNeg p : ℝ) : ℂ) • rawBranch2 K phi true)
    (((Real.sqrt (1 - p) * Real.sqrt (1 - lambdaNeg p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi true)

/-- Complete 4-branch `theta`-world Stinespring purified single-call matrix on
`(Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)`. -/
def classicalPurifiedLeft (p : ℝ) (K : M2) (theta : ℝ) :
    Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) (Fin 2) ℂ :=
  Matrix.fromRows (classicalBlockLeftFalse p K theta) (classicalBlockLeftTrue p K theta)

/-- Complete 4-branch `phi`-world Stinespring purified single-call matrix on
`(Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)`. -/
def classicalPurifiedRight (p : ℝ) (K : M2) (phi : ℝ) :
    Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) (Fin 2) ℂ :=
  Matrix.fromRows (classicalBlockRightFalse p K phi) (classicalBlockRightTrue p K phi)

/-- Per-sign reduced Gram for `classicalBlockLeftFalse` reproduces visible weight `p • 1`. -/
theorem classicalBlockLeftFalse_gram (p : ℝ) (hp0 : 0 ≤ p)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta : ℝ) :
    (classicalBlockLeftFalse p K theta)ᴴ * classicalBlockLeftFalse p K theta =
      (p : ℂ) • (1 : M2) := by
  unfold classicalBlockLeftFalse
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_mul_star_sqrt p hp0,
    rawBranch2_self_gram K hK]

/-- Per-sign reduced Gram for `classicalBlockLeftTrue` reproduces visible weight `(1 - p) • 1`. -/
theorem classicalBlockLeftTrue_gram (p : ℝ) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta : ℝ) :
    (classicalBlockLeftTrue p K theta)ᴴ * classicalBlockLeftTrue p K theta =
      ((1 - p : ℝ) : ℂ) • (1 : M2) := by
  unfold classicalBlockLeftTrue
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sqrt_mul_star_sqrt (1 - p) (sub_nonneg.mpr hp1), rawBranch2_self_gram K hK]

/-- Per-sign reduced Gram for `classicalBlockRightFalse` reproduces the exact same visible
weight `p • 1` after tracing out the internal purification bit. -/
theorem classicalBlockRightFalse_gram (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (phi : ℝ) :
    (classicalBlockRightFalse p K phi)ᴴ * classicalBlockRightFalse p K phi =
      (p : ℂ) • (1 : M2) := by
  have hb := lambdaPos_bounds p hp0 hp1
  have h1l : 0 ≤ 1 - lambdaPos p ^ 2 := by nlinarith [hb.1, hb.2.1]
  have hsum :
      (Real.sqrt p * lambdaPos p) * (Real.sqrt p * lambdaPos p) +
        (Real.sqrt p * Real.sqrt (1 - lambdaPos p ^ 2)) *
          (Real.sqrt p * Real.sqrt (1 - lambdaPos p ^ 2)) = p := by
    calc
      _ = (Real.sqrt p) ^ 2 * (lambdaPos p ^ 2 + (Real.sqrt (1 - lambdaPos p ^ 2)) ^ 2) := by ring
      _ = p * (lambdaPos p ^ 2 + (1 - lambdaPos p ^ 2)) := by
        rw [Real.sq_sqrt (le_of_lt hp0), Real.sq_sqrt h1l]
      _ = p := by ring
  unfold classicalBlockRightFalse
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, rawBranch2_self_gram K hK, ← add_smul]
  congr 1
  exact_mod_cast hsum

/-- Per-sign reduced Gram for `classicalBlockRightTrue` reproduces the exact same visible
weight `(1 - p) • 1` after tracing out the internal purification bit. -/
theorem classicalBlockRightTrue_gram (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (phi : ℝ) :
    (classicalBlockRightTrue p K phi)ᴴ * classicalBlockRightTrue p K phi =
      ((1 - p : ℝ) : ℂ) • (1 : M2) := by
  have hb := lambdaNeg_bounds p hp0 hp1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr (le_of_lt hp1)
  have h1l : 0 ≤ 1 - lambdaNeg p ^ 2 := by nlinarith [hb.1, hb.2.1]
  have hsum :
      (Real.sqrt (1 - p) * lambdaNeg p) * (Real.sqrt (1 - p) * lambdaNeg p) +
        (Real.sqrt (1 - p) * Real.sqrt (1 - lambdaNeg p ^ 2)) *
          (Real.sqrt (1 - p) * Real.sqrt (1 - lambdaNeg p ^ 2)) = 1 - p := by
    calc
      _ = (Real.sqrt (1 - p)) ^ 2 *
          (lambdaNeg p ^ 2 + (Real.sqrt (1 - lambdaNeg p ^ 2)) ^ 2) := by ring
      _ = (1 - p) * (lambdaNeg p ^ 2 + (1 - lambdaNeg p ^ 2)) := by
        rw [Real.sq_sqrt h1p, Real.sq_sqrt h1l]
      _ = 1 - p := by ring
  unfold classicalBlockRightTrue
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, rawBranch2_self_gram K hK, ← add_smul]
  congr 1
  exact_mod_cast hsum

/-- `classicalPurifiedLeft p K theta` is an isometry (`Mᴴ * M = 1`) for all `p ∈ [0, 1]`. -/
theorem classicalPurifiedLeft_isometry (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta : ℝ) :
    (classicalPurifiedLeft p K theta)ᴴ * classicalPurifiedLeft p K theta = 1 := by
  unfold classicalPurifiedLeft
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    classicalBlockLeftFalse_gram p hp0 K hK theta,
    classicalBlockLeftTrue_gram p hp1 K hK theta, ← add_smul]
  have hp : (p : ℂ) + ((1 - p : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  rw [hp, one_smul]

/-- `classicalPurifiedRight p K phi` is an isometry (`Mᴴ * M = 1`) for all `0 < p < 1`. -/
theorem classicalPurifiedRight_isometry (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (phi : ℝ) :
    (classicalPurifiedRight p K phi)ᴴ * classicalPurifiedRight p K phi = 1 := by
  unfold classicalPurifiedRight
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    classicalBlockRightFalse_gram p hp0 hp1 K hK phi,
    classicalBlockRightTrue_gram p hp0 hp1 K hK phi, ← add_smul]
  have hp : (p : ℂ) + ((1 - p : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  rw [hp, one_smul]

/-- Cross-Gram of the `s = false` purification block equals `min p (1 - p) • rotation2 (phi - theta)`. -/
theorem classicalBlockFalse_cross (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta phi : ℝ) :
    (classicalBlockLeftFalse p K theta)ᴴ * classicalBlockRightFalse p K phi =
      ((min p (1 - p) : ℝ) : ℂ) • rotation2 (phi - theta) := by
  have hb := lambdaPos_bounds p hp0 hp1
  have hprod : (Real.sqrt p * lambdaPos p : ℝ) * Real.sqrt p = min p (1 - p) := by
    calc
      (Real.sqrt p * lambdaPos p) * Real.sqrt p = (Real.sqrt p) ^ 2 * lambdaPos p := by ring
      _ = p * lambdaPos p := by rw [Real.sq_sqrt (le_of_lt hp0)]
      _ = min p (1 - p) := hb.2.2
  unfold classicalBlockLeftFalse classicalBlockRightFalse
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_zero, add_zero, rawBranch2_cross K hK, signRotation2, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact_mod_cast hprod

/-- Cross-Gram of the `s = true` purification block equals `min p (1 - p) • rotation2 (-(phi - theta))`. -/
theorem classicalBlockTrue_cross (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta phi : ℝ) :
    (classicalBlockLeftTrue p K theta)ᴴ * classicalBlockRightTrue p K phi =
      ((min p (1 - p) : ℝ) : ℂ) • rotation2 (-(phi - theta)) := by
  have hb := lambdaNeg_bounds p hp0 hp1
  have hprod : (Real.sqrt (1 - p) * lambdaNeg p : ℝ) * Real.sqrt (1 - p) = min p (1 - p) := by
    calc
      (Real.sqrt (1 - p) * lambdaNeg p) * Real.sqrt (1 - p) =
          (Real.sqrt (1 - p)) ^ 2 * lambdaNeg p := by ring
      _ = (1 - p) * lambdaNeg p := by rw [Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hp1))]
      _ = min p (1 - p) := hb.2.2
  unfold classicalBlockLeftTrue classicalBlockRightTrue
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_zero, add_zero, rawBranch2_cross K hK, signRotation2, ↓reduceIte]
  congr 1
  exact_mod_cast hprod

/-- The single-call Stinespring cross-Gram between `classicalPurifiedLeft p K theta` and
`classicalPurifiedRight p K phi` is literally scalar:
`(classicalBiasedKappa p (Real.cos (phi - theta)) : ℂ) • (1 : M2)`. -/
theorem classicalPurified_cross (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta phi : ℝ) :
    (classicalPurifiedLeft p K theta)ᴴ * classicalPurifiedRight p K phi =
      (classicalBiasedKappa p (Real.cos (phi - theta)) : ℂ) • (1 : M2) := by
  unfold classicalPurifiedLeft classicalPurifiedRight
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    classicalBlockFalse_cross p hp0 hp1 K hK theta phi,
    classicalBlockTrue_cross p hp0 hp1 K hK theta phi]
  exact classicalBiased_stinespring_cross p (phi - theta)

/-! ## 5. Lifted Stinespring `queryRun` and Universal Finite-Budget Obstruction (Gap B, Part 2) -/

/-- Generic 4-slot block-row stacking `(I ⊕ I) ⊕ (I ⊕ I)` from four `I × I` branch matrices. -/
def appendFourFlags {I : Type*} (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix I I ℂ) :
    Matrix ((I ⊕ I) ⊕ (I ⊕ I)) I ℂ :=
  Matrix.fromRows (Matrix.fromRows A₀₀ A₀₁) (Matrix.fromRows A₁₀ A₁₁)

theorem appendFourFlags_cross {I : Type*} [Fintype I]
    (A₀₀ A₀₁ A₁₀ A₁₁ B₀₀ B₀₁ B₁₀ B₁₁ : Matrix I I ℂ) :
    (appendFourFlags A₀₀ A₀₁ A₁₀ A₁₁)ᴴ * appendFourFlags B₀₀ B₀₁ B₁₀ B₁₁ =
      (A₀₀ᴴ * B₀₀ + A₀₁ᴴ * B₀₁) + (A₁₀ᴴ * B₁₀ + A₁₁ᴴ * B₁₁) := by
  unfold appendFourFlags
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]

theorem appendFourFlags_lift_cross (R : Type*) [Fintype R] [DecidableEq R]
    {d : ℕ} (A₀₀ A₀₁ A₁₀ A₁₁ B₀₀ B₀₁ B₁₀ B₁₁ : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    (appendFourFlags (liftMatrix R A₀₀ m) (liftMatrix R A₀₁ m)
        (liftMatrix R A₁₀ m) (liftMatrix R A₁₁ m))ᴴ *
      appendFourFlags (liftMatrix R B₀₀ m) (liftMatrix R B₀₁ m)
        (liftMatrix R B₁₀ m) (liftMatrix R B₁₁ m) =
      liftMatrix R
        ((appendFourFlags A₀₀ A₀₁ A₁₀ A₁₁)ᴴ * appendFourFlags B₀₀ B₀₁ B₁₀ B₁₁) m := by
  rw [appendFourFlags_cross, appendFourFlags_cross,
    liftMatrix_add, liftMatrix_add, liftMatrix_add,
    liftMatrix_cross, liftMatrix_cross, liftMatrix_cross, liftMatrix_cross]

section ClassicalStinespringRun

variable (R : Type) [Fintype R] [DecidableEq R]

/-- Lifted 4-branch `theta`-world Stinespring single-call matrix at step `n`, mapping
`FlagIndex (Fin 2 × R) (2 * n)` to `FlagIndex (Fin 2 × R) (2 * (n + 1))`. -/
def classicalPurifiedLeftMatrix (p : ℝ) (K : M2) (theta : ℝ) (n : ℕ) :
    Matrix (FlagIndex (Fin 2 × R) (2 * (n + 1))) (FlagIndex (Fin 2 × R) (2 * n)) ℂ :=
  appendFourFlags
    (liftMatrix R ((Real.sqrt p : ℂ) • rawBranch2 K theta false) (2 * n))
    (liftMatrix R (0 : M2) (2 * n))
    (liftMatrix R ((Real.sqrt (1 - p) : ℂ) • rawBranch2 K theta true) (2 * n))
    (liftMatrix R (0 : M2) (2 * n))

/-- Lifted 4-branch `phi`-world Stinespring single-call matrix at step `n`, mapping
`FlagIndex (Fin 2 × R) (2 * n)` to `FlagIndex (Fin 2 × R) (2 * (n + 1))`. -/
def classicalPurifiedRightMatrix (p : ℝ) (K : M2) (phi : ℝ) (n : ℕ) :
    Matrix (FlagIndex (Fin 2 × R) (2 * (n + 1))) (FlagIndex (Fin 2 × R) (2 * n)) ℂ :=
  appendFourFlags
    (liftMatrix R (((Real.sqrt p * lambdaPos p : ℝ) : ℂ) • rawBranch2 K phi false) (2 * n))
    (liftMatrix R
      (((Real.sqrt p * Real.sqrt (1 - lambdaPos p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi false)
      (2 * n))
    (liftMatrix R
      (((Real.sqrt (1 - p) * lambdaNeg p : ℝ) : ℂ) • rawBranch2 K phi true)
      (2 * n))
    (liftMatrix R
      (((Real.sqrt (1 - p) * Real.sqrt (1 - lambdaNeg p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi true)
      (2 * n))

theorem classicalPurifiedLeftMatrix_isometry (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta : ℝ) (n : ℕ) :
    (classicalPurifiedLeftMatrix R p K theta n)ᴴ *
      classicalPurifiedLeftMatrix R p K theta n = 1 := by
  change
    (appendFourFlags
      (liftMatrix R ((Real.sqrt p : ℂ) • rawBranch2 K theta false) (2 * n))
      (liftMatrix R (0 : M2) (2 * n))
      (liftMatrix R ((Real.sqrt (1 - p) : ℂ) • rawBranch2 K theta true) (2 * n))
      (liftMatrix R (0 : M2) (2 * n)) :
        Matrix ((FlagIndex (Fin 2 × R) (2 * n) ⊕ FlagIndex (Fin 2 × R) (2 * n)) ⊕
          (FlagIndex (Fin 2 × R) (2 * n) ⊕ FlagIndex (Fin 2 × R) (2 * n)))
          (FlagIndex (Fin 2 × R) (2 * n)) ℂ)ᴴ *
    appendFourFlags
      (liftMatrix R ((Real.sqrt p : ℂ) • rawBranch2 K theta false) (2 * n))
      (liftMatrix R (0 : M2) (2 * n))
      (liftMatrix R ((Real.sqrt (1 - p) : ℂ) • rawBranch2 K theta true) (2 * n))
      (liftMatrix R (0 : M2) (2 * n)) = 1
  rw [appendFourFlags_lift_cross R]
  change liftMatrix R ((classicalPurifiedLeft p K theta)ᴴ * classicalPurifiedLeft p K theta) (2 * n) = 1
  rw [classicalPurifiedLeft_isometry p hp0 hp1 K hK theta, liftMatrix_one]

theorem classicalPurifiedRightMatrix_isometry (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (phi : ℝ) (n : ℕ) :
    (classicalPurifiedRightMatrix R p K phi n)ᴴ *
      classicalPurifiedRightMatrix R p K phi n = 1 := by
  change
    (appendFourFlags
      (liftMatrix R (((Real.sqrt p * lambdaPos p : ℝ) : ℂ) • rawBranch2 K phi false) (2 * n))
      (liftMatrix R
        (((Real.sqrt p * Real.sqrt (1 - lambdaPos p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi false)
        (2 * n))
      (liftMatrix R
        (((Real.sqrt (1 - p) * lambdaNeg p : ℝ) : ℂ) • rawBranch2 K phi true)
        (2 * n))
      (liftMatrix R
        (((Real.sqrt (1 - p) * Real.sqrt (1 - lambdaNeg p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi true)
        (2 * n)) :
          Matrix ((FlagIndex (Fin 2 × R) (2 * n) ⊕ FlagIndex (Fin 2 × R) (2 * n)) ⊕
            (FlagIndex (Fin 2 × R) (2 * n) ⊕ FlagIndex (Fin 2 × R) (2 * n)))
            (FlagIndex (Fin 2 × R) (2 * n)) ℂ)ᴴ *
    appendFourFlags
      (liftMatrix R (((Real.sqrt p * lambdaPos p : ℝ) : ℂ) • rawBranch2 K phi false) (2 * n))
      (liftMatrix R
        (((Real.sqrt p * Real.sqrt (1 - lambdaPos p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi false)
        (2 * n))
      (liftMatrix R
        (((Real.sqrt (1 - p) * lambdaNeg p : ℝ) : ℂ) • rawBranch2 K phi true)
        (2 * n))
      (liftMatrix R
        (((Real.sqrt (1 - p) * Real.sqrt (1 - lambdaNeg p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi true)
        (2 * n)) = 1
  rw [appendFourFlags_lift_cross R]
  change liftMatrix R ((classicalPurifiedRight p K phi)ᴴ * classicalPurifiedRight p K phi) (2 * n) = 1
  rw [classicalPurifiedRight_isometry p hp0 hp1 K hK phi, liftMatrix_one]

theorem classicalPurifiedMatrix_cross (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta phi : ℝ) (n : ℕ) :
    (classicalPurifiedLeftMatrix R p K theta n)ᴴ *
        classicalPurifiedRightMatrix R p K phi n =
      (classicalBiasedKappa p (Real.cos (phi - theta)) : ℂ) •
        (1 : Matrix (FlagIndex (Fin 2 × R) (2 * n)) (FlagIndex (Fin 2 × R) (2 * n)) ℂ) := by
  change
    (appendFourFlags
      (liftMatrix R ((Real.sqrt p : ℂ) • rawBranch2 K theta false) (2 * n))
      (liftMatrix R (0 : M2) (2 * n))
      (liftMatrix R ((Real.sqrt (1 - p) : ℂ) • rawBranch2 K theta true) (2 * n))
      (liftMatrix R (0 : M2) (2 * n)) :
        Matrix ((FlagIndex (Fin 2 × R) (2 * n) ⊕ FlagIndex (Fin 2 × R) (2 * n)) ⊕
          (FlagIndex (Fin 2 × R) (2 * n) ⊕ FlagIndex (Fin 2 × R) (2 * n)))
          (FlagIndex (Fin 2 × R) (2 * n)) ℂ)ᴴ *
    appendFourFlags
      (liftMatrix R (((Real.sqrt p * lambdaPos p : ℝ) : ℂ) • rawBranch2 K phi false) (2 * n))
      (liftMatrix R
        (((Real.sqrt p * Real.sqrt (1 - lambdaPos p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi false)
        (2 * n))
      (liftMatrix R
        (((Real.sqrt (1 - p) * lambdaNeg p : ℝ) : ℂ) • rawBranch2 K phi true)
        (2 * n))
      (liftMatrix R
        (((Real.sqrt (1 - p) * Real.sqrt (1 - lambdaNeg p ^ 2) : ℝ) : ℂ) • rawBranch2 K phi true)
        (2 * n)) = _
  rw [appendFourFlags_lift_cross R]
  change liftMatrix R ((classicalPurifiedLeft p K theta)ᴴ * classicalPurifiedRight p K phi) (2 * n) = _
  rw [classicalPurified_cross p hp0 hp1 K hK theta phi, liftMatrix_smul, liftMatrix_one]

/-- Lifted `theta`-world Stinespring `LinearIsometry` step on `Space R 2 (2 * n)`. -/
def classicalPurifiedLeftIso (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta : ℝ) (n : ℕ) :
    Space R 2 (2 * n) →ₗᵢ[ℂ] Space R 2 (2 * (n + 1)) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (classicalPurifiedLeftMatrix R p K theta n)
    (classicalPurifiedLeftMatrix_isometry R p (le_of_lt hp0) (le_of_lt hp1) K hK theta n)

/-- Lifted `phi`-world Stinespring `LinearIsometry` step on `Space R 2 (2 * n)`. -/
def classicalPurifiedRightIso (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (phi : ℝ) (n : ℕ) :
    Space R 2 (2 * n) →ₗᵢ[ℂ] Space R 2 (2 * (n + 1)) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (classicalPurifiedRightMatrix R p K phi n)
    (classicalPurifiedRightMatrix_isometry R p hp0 hp1 K hK phi n)

/-- Single-step scalar inner-product identity for the lifted Stinespring purifications. -/
theorem classicalPurifiedIso_cross (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta phi : ℝ)
    (n : ℕ) (x y : Space R 2 (2 * n)) :
    inner ℂ (classicalPurifiedLeftIso R p hp0 hp1 K hK theta n x)
      (classicalPurifiedRightIso R p hp0 hp1 K hK phi n y) =
      (classicalBiasedKappa p (Real.cos (phi - theta)) : ℂ) * inner ℂ x y := by
  have h1 : (1 : Matrix (FlagIndex (Fin 2 × R) (2 * n))
      (FlagIndex (Fin 2 × R) (2 * n)) ℂ).toEuclideanLin y = y := by
    change WithLp.toLp 2 ((1 : Matrix _ _ ℂ) *ᵥ y.ofLp) = y
    rw [Matrix.one_mulVec]
  change inner ℂ ((classicalPurifiedLeftMatrix R p K theta n).toEuclideanLin x)
    ((classicalPurifiedRightMatrix R p K phi n).toEuclideanLin y) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, classicalPurifiedMatrix_cross R p hp0 hp1 K hK theta phi n]
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right, h1]

/-- Exact `T`-step `queryRun` inner product `(classicalBiasedKappa p (cos (phi - theta))) ^ T`
for the late-classical biased Stinespring purification under ANY common isometric controls
and unit initial state. -/
theorem actual_classical_biased_purified_run_inner
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ) (theta phi : ℝ)
    (control : ∀ step, Space R 2 (2 * step) →ₗᵢ[ℂ] Space R 2 (2 * step))
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    inner ℂ
      (queryRun (E := fun step => Space R 2 (2 * step))
        (classicalPurifiedLeftIso R p hp0 hp1 K hK theta) control initial T)
      (queryRun (E := fun step => Space R 2 (2 * step))
        (classicalPurifiedRightIso R p hp0 hp1 K hK phi) control initial T) =
      (classicalBiasedKappa p (Real.cos (phi - theta)) : ℂ) ^ T :=
  queryRun_inner_eq_scalar_pow (E := fun step => Space R 2 (2 * step))
    (classicalBiasedKappa p (Real.cos (phi - theta)))
    (classicalPurifiedLeftIso R p hp0 hp1 K hK theta)
    (classicalPurifiedRightIso R p hp0 hp1 K hK phi)
    (classicalPurifiedIso_cross R p hp0 hp1 K hK theta phi)
    control initial hnorm T

/-- Universal finite-budget obstruction for the late-classical biased device on `queryRun`:
for `0 < p < 1` and `0 < cos (phi - theta)`, any terminal quantum `Instrument` on the
`T`-step purified run has total variation distance at most
`sqrt (1 - classicalBiasedKappa p (cos (phi - theta)) ^ (2 * T)) < 1`. -/
theorem actual_classical_biased_purified_run_instrument_tv
    (O : Type) [Fintype O] [DecidableEq O] (D E : ℕ)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 < Real.cos (phi - theta))
    (control : ∀ step, Space R 2 (2 * step) →ₗᵢ[ℂ] Space R 2 (2 * step))
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin 2 × R) (2 * T) ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (queryRun (E := fun step => Space R 2 (2 * step))
            (classicalPurifiedLeftIso R p hp0 hp1 K hK theta) control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (queryRun (E := fun step => Space R 2 (2 * step))
            (classicalPurifiedRightIso R p hp0 hp1 K hK phi) control initial T).ofLp)) o| ≤
      Real.sqrt (1 - classicalBiasedKappa p (Real.cos (phi - theta)) ^ (2 * T)) ∧
    Real.sqrt (1 - classicalBiasedKappa p (Real.cos (phi - theta)) ^ (2 * T)) < 1 := by
  let x := queryRun (E := fun step => Space R 2 (2 * step))
    (classicalPurifiedLeftIso R p hp0 hp1 K hK theta) control initial T
  let y := queryRun (E := fun step => Space R 2 (2 * step))
    (classicalPurifiedRightIso R p hp0 hp1 K hK phi) control initial T
  have hx : ‖x‖ = 1 := by
    rw [queryRun_norm (E := fun step => Space R 2 (2 * step)), hnorm]
  have hy : ‖y‖ = 1 := by
    rw [queryRun_norm (E := fun step => Space R 2 (2 * step)), hnorm]
  have htv := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity e I x y hx hy
  have hinner : ‖inner ℂ x y‖ ^ 2 =
      classicalBiasedKappa p (Real.cos (phi - theta)) ^ (2 * T) := by
    dsimp only [x, y]
    rw [actual_classical_biased_purified_run_inner R p hp0 hp1 K hK theta phi
        control initial hnorm T,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm T 2,
      pow_mul, sq_abs, ← pow_mul]
  rw [hinner] at htv
  exact ⟨htv, classicalBiased_tv_bound_lt_one p (Real.cos (phi - theta)) hp0 hp1 hc0 T⟩

end ClassicalStinespringRun

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiasedRun
