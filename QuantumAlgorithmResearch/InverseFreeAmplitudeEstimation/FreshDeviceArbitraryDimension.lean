import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBornBound
import Mathlib.LinearAlgebra.Matrix.Reindex
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
# Actual fresh-query upper bounds in every data dimension at least three

The data space is literally `Fin (3+n)`. Internally, the first three
coordinates carry the public rotation and the remaining n coordinates are
dormant. A known full-space K may mix every coordinate. The raw branch is
S_s (K R_eta) S_s and contains one ordinary query; its actual cross Gram is
computed without commuting K with the sign frames.

Every query appends a new flag absent from the input type. The full-space
Gram identity is consumed by the actual evolving-state bound, with arbitrary
finite references and common pure controls. This is the literal Y-plus-zero
family in all these dimensions, not arbitrary H with H squared a projection.
No all-dimensional attainer, CP compiler, parallel theorem, or query-language
ledger is asserted by this upper-bound producer.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceArbitraryDimension

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open scoped BigOperators InnerProductSpace

abbrev M (n : ℕ) := Matrix (Fin (3 + n)) (Fin (3 + n)) ℂ
abbrev Tail (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A literal block matrix, reindexed onto the actual Fin(3+n) data register. -/
def block (n : ℕ) (A : M3) (B : Tail n) : M n :=
  Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin 3 ⊕ Fin n ≃ Fin (3 + n))
    (Matrix.fromBlocks A 0 0 B)

theorem block_one (n : ℕ) : block n 1 1 = 1 := by
  unfold block
  rw [Matrix.fromBlocks_one, map_one]

theorem block_mul (n : ℕ) (A C : M3) (B D : Tail n) :
    block n A B * block n C D = block n (A * C) (B * D) := by
  unfold block
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem block_star (n : ℕ) (A : M3) (B : Tail n) :
    (block n A B)ᴴ = block n Aᴴ Bᴴ := by
  simp only [block, Matrix.reindexAlgEquiv_apply, Matrix.conjTranspose_reindex,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

theorem block_add (n : ℕ) (A C : M3) (B D : Tail n) :
    block n (A + C) (B + D) = block n A B + block n C D := by
  unfold block
  rw [← map_add, Matrix.fromBlocks_add]
  simp only [add_zero]

theorem block_sub (n : ℕ) (A C : M3) (B D : Tail n) :
    block n (A - C) (B - D) = block n A B - block n C D := by
  unfold block
  rw [← map_sub]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks]

theorem block_smul (n : ℕ) (z : ℂ) (A : M3) (B : Tail n) :
    block n (z • A) (z • B) = z • block n A B := by
  unfold block
  rw [← map_smul]
  congr 1
  simp only [Matrix.fromBlocks_smul, smul_zero]

def rotation (n : ℕ) (eta : ℝ) : M n := block n (rotation3 eta) 1
def reflection (n : ℕ) : M n := block n reflection3 (-1)
def bandSign (n : ℕ) : M n := block n bandSign3 (-1)
def gram (n : ℕ) (c : ℝ) : M n := block n (activeDormantGram c) 1

theorem rotation_zero (n : ℕ) : rotation n 0 = 1 := by
  rw [rotation, rotation3_zero, block_one]

theorem rotation_cross (n : ℕ) (theta phi : ℝ) :
    (rotation n theta)ᴴ * rotation n phi = rotation n (phi - theta) := by
  rw [rotation, rotation, block_star, block_mul, rotation3_cross,
    Matrix.conjTranspose_one, one_mul]
  rfl

theorem rotation_unitary (n : ℕ) (eta : ℝ) :
    rotation n eta ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    rotation_cross, sub_self, rotation_zero]

theorem reflection_star (n : ℕ) : (reflection n)ᴴ = reflection n := by
  rw [reflection, block_star, reflection3_self_adjoint,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_one]

theorem reflection_involution (n : ℕ) : reflection n * reflection n = 1 := by
  rw [reflection, block_mul, reflection3_involution, neg_mul_neg, one_mul, block_one]

theorem reflection_rotation (n : ℕ) (eta : ℝ) :
    reflection n * rotation n eta * reflection n = rotation n (-eta) := by
  rw [reflection, rotation, block_mul, block_mul, reflection3_rotation]
  simp only [mul_neg, mul_one, neg_neg]
  rfl

def signFrame (n : ℕ) (s : Bool) : M n := if s then reflection n else 1
def signRotation (n : ℕ) (eta : ℝ) (s : Bool) : M n :=
  if s then rotation n (-eta) else rotation n eta

theorem signFrame_star (n : ℕ) (s : Bool) : (signFrame n s)ᴴ = signFrame n s := by
  cases s <;> simp [signFrame, reflection_star]

theorem signFrame_involution (n : ℕ) (s : Bool) : signFrame n s * signFrame n s = 1 := by
  cases s <;> simp [signFrame, reflection_involution]

theorem signFrame_conjugates (n : ℕ) (eta : ℝ) (s : Bool) :
    signFrame n s * rotation n eta * signFrame n s = signRotation n eta s := by
  cases s <;> simp [signFrame, signRotation, reflection_rotation]

/-- The sole unknown operation in one actual raw branch. -/
def ordinaryOracle (n : ℕ) (K : M n) (eta : ℝ) : M n := K * rotation n eta

def rawBranch (n : ℕ) (K : M n) (eta : ℝ) (s : Bool) : M n :=
  signFrame n s * ordinaryOracle n K eta * signFrame n s

/-- K is a full-space known unitary; no K/frame commutation is used. -/
theorem rawBranch_cross (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (theta phi : ℝ) (s : Bool) :
    (rawBranch n K theta s)ᴴ * rawBranch n K phi s = signRotation n (phi - theta) s := by
  have hKK : Kᴴ * K = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hK.1
  unfold rawBranch ordinaryOracle
  calc
    _ = signFrame n s * (rotation n theta)ᴴ * Kᴴ *
        (signFrame n s * signFrame n s) * K * rotation n phi * signFrame n s := by
      simp only [Matrix.conjTranspose_mul, signFrame_star, Matrix.mul_assoc]
    _ = signFrame n s * ((rotation n theta)ᴴ * (Kᴴ * K) * rotation n phi) *
        signFrame n s := by
      rw [signFrame_involution, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = signFrame n s * rotation n (phi - theta) * signFrame n s := by
      rw [hKK, Matrix.mul_one, rotation_cross]
    _ = _ := signFrame_conjugates n (phi - theta) s

private theorem base_rotation_average (eta : ℝ) :
    (1 / 2 : ℂ) • (rotation3 eta + rotation3 (-eta)) =
      activeDormantGram (Real.cos eta) := by
  simpa only [coherent3, flaggedPair_cross, neg_zero, rotation3_zero,
    Matrix.conjTranspose_one, one_mul, sub_zero] using coherent3_cross 0 eta

theorem rotation_average (n : ℕ) (eta : ℝ) :
    (1 / 2 : ℂ) • (rotation n eta + rotation n (-eta)) = gram n (Real.cos eta) := by
  rw [rotation, rotation, ← block_add, ← block_smul, base_rotation_average]
  have ht : (1 / 2 : ℂ) • ((1 : Tail n) + 1) = 1 := by
    ext i j
    change (1 / 2 : ℂ) * ((1 : Tail n) i j + (1 : Tail n) i j) = (1 : Tail n) i j
    by_cases hij : i = j <;> norm_num [Matrix.one_apply, hij]
  rw [ht]
  rfl

def rawCoherent (n : ℕ) (K : M n) (eta : ℝ) :
    Matrix (Fin (3 + n) ⊕ Fin (3 + n)) (Fin (3 + n)) ℂ :=
  flaggedPair (rawBranch n K eta false) (rawBranch n K eta true)

theorem rawCoherent_cross (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (theta phi : ℝ) :
    (rawCoherent n K theta)ᴴ * rawCoherent n K phi = gram n (Real.cos (phi - theta)) := by
  unfold rawCoherent
  rw [flaggedPair_cross, rawBranch_cross n K hK, rawBranch_cross n K hK]
  simpa only [signRotation, Bool.false_eq_true, if_false, if_true] using
    rotation_average n (phi - theta)

theorem gram_one (n : ℕ) : gram n 1 = 1 := by
  rw [gram, activeDormantGram_one, block_one]

theorem rawCoherent_isometry (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) :
    (rawCoherent n K eta)ᴴ * rawCoherent n K eta = 1 := by
  rw [rawCoherent_cross n K hK, sub_self, Real.cos_zero, gram_one]

theorem bandSign_isometry (n : ℕ) : (bandSign n)ᴴ * bandSign n = 1 := by
  rw [bandSign, block_star, block_mul, bandSign3_isometry]
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_one, neg_mul_neg, one_mul]
  exact block_one n

theorem gram_two_band (n : ℕ) (c : ℝ) : gram n c =
    (((1 + c) / 2 : ℝ) : ℂ) • (1 : M n) -
      (((1 - c) / 2 : ℝ) : ℂ) • bandSign n := by
  let a : ℂ := ((1 + c) / 2 : ℝ)
  let b : ℂ := ((1 - c) / 2 : ℝ)
  have ht : a • (1 : Tail n) - b • (-1 : Tail n) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.one_apply_eq, smul_eq_mul]
      dsimp only [a, b]
      push_cast
      ring
    · simp [Matrix.sub_apply, Matrix.smul_apply, hij]
  change block n (activeDormantGram c) 1 = a • (1 : M n) - b • block n bandSign3 (-1)
  calc
    _ = block n (a • (1 : M3) - b • bandSign3) (a • (1 : Tail n) - b • (-1)) := by
      rw [FreshDeviceReference.gram_two_band, ht]
    _ = _ := by rw [block_sub, block_smul, block_smul, block_one]

section ActualRun

variable (R : Type) [Fintype R] [DecidableEq R]

/-- The input has only old flags; this actual call appends one new flag. -/
def queryMatrix (n : ℕ) (K : M n) (eta : ℝ) (step : ℕ) :
    Matrix (FlagIndex (Fin (3 + n) × R) (step + 1))
      (FlagIndex (Fin (3 + n) × R) step) ℂ :=
  appendFlag (liftMatrix R (rawBranch n K eta false) step)
    (liftMatrix R (rawBranch n K eta true) step)

theorem queryMatrix_cross (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (theta phi : ℝ) (step : ℕ) :
    (queryMatrix R n K theta step)ᴴ * queryMatrix R n K phi step =
      liftMatrix R (gram n (Real.cos (phi - theta))) step := by
  unfold queryMatrix
  calc
    _ = liftMatrix R
        ((flaggedPair (rawBranch n K theta false) (rawBranch n K theta true))ᴴ *
          flaggedPair (rawBranch n K phi false) (rawBranch n K phi true)) step :=
      appendFlag_lift_cross R (d := 3 + n)
        (rawBranch n K theta false) (rawBranch n K theta true)
        (rawBranch n K phi false) (rawBranch n K phi true) step
    _ = _ := by
      change liftMatrix R ((rawCoherent n K theta)ᴴ * rawCoherent n K phi) step = _
      rw [rawCoherent_cross n K hK]

theorem queryMatrix_isometry (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (step : ℕ) :
    (queryMatrix R n K eta step)ᴴ * queryMatrix R n K eta step = 1 := by
  rw [queryMatrix_cross R n K hK, sub_self, Real.cos_zero, gram_one, liftMatrix_one]

def queryIso (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (step : ℕ) :
    Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) (step + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (queryMatrix R n K eta step) (queryMatrix_isometry R n K hK eta step)

def bandIso (n step : ℕ) : Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (liftMatrix R (bandSign n) step) (by
    rw [liftMatrix_cross, bandSign_isometry, liftMatrix_one])

private theorem matrix_one_apply {I : Type} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℂ I) : (1 : Matrix I I ℂ).toEuclideanLin x = x := by
  change WithLp.toLp 2 ((1 : Matrix I I ℂ) *ᵥ x.ofLp) = x
  rw [Matrix.one_mulVec]

theorem queryIso_cross (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (theta phi : ℝ) (step : ℕ)
    (x y : Space R (3 + n) step) :
    inner ℂ (queryIso R n K hK theta step x) (queryIso R n K hK phi step y) =
      (((1 + Real.cos (phi - theta)) / 2 : ℝ) : ℂ) * inner ℂ x y -
        (((1 - Real.cos (phi - theta)) / 2 : ℝ) : ℂ) * inner ℂ x (bandIso R n step y) := by
  change inner ℂ ((queryMatrix R n K theta step).toEuclideanLin x)
    ((queryMatrix R n K phi step).toEuclideanLin y) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, queryMatrix_cross R n K hK, gram_two_band,
    liftMatrix_sub, liftMatrix_smul, liftMatrix_smul, liftMatrix_one]
  change inner ℂ x
      (((((1 + Real.cos (phi - theta)) / 2 : ℝ) : ℂ) • 1 -
        (((1 - Real.cos (phi - theta)) / 2 : ℝ) : ℂ) • liftMatrix R (bandSign n) step).toEuclideanLin y) =
    (((1 + Real.cos (phi - theta)) / 2 : ℝ) : ℂ) * inner ℂ x y -
      (((1 - Real.cos (phi - theta)) / 2 : ℝ) : ℂ) *
        inner ℂ x ((liftMatrix R (bandSign n) step).toEuclideanLin y)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, inner_smul_right, matrix_one_apply]

/-- Actual all-dimensional evolving states, arbitrary finite references and
common pure controls. The desired Gram/overlap is not an input assumption. -/
theorem actual_reference_run_overlap (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
    (initial : Space R (3 + n) 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    overlapFloor (Real.cos (phi - theta)) T ≤
      ‖inner ℂ (queryRun (queryIso R n K hK theta) control initial T)
        (queryRun (queryIso R n K hK phi) control initial T)‖ := by
  exact queryRun_overlap_lower (Real.cos (phi - theta)) hc (Real.cos_le_one _)
    (queryIso R n K hK theta) (queryIso R n K hK phi) (bandIso R n)
    (queryIso_cross R n K hK theta phi) control initial hnorm T

/-- Every actual rectangular Gram-one final readout obeys the same curve on
the entire data space, including inputs outside the original three-frame. -/
theorem actual_reference_run_isometric_born_tv
    (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (K : M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
    (initial : Space R (3 + n) 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (FlagIndex (Fin (3 + n) × R) T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso R n K hK theta) control initial T).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso R n K hK phi) control initial T).ofLp) z| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  have hx : ‖queryRun (queryIso R n K hK theta) control initial T‖ = 1 := by
    rw [queryRun_norm, hnorm]
  have hy : ‖queryRun (queryIso R n K hK phi) control initial T‖ = 1 := by
    rw [queryRun_norm, hnorm]
  have hb := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.rectangular_born_tv_le_sqrt_fidelity A hA
    (queryRun (queryIso R n K hK theta) control initial T)
    (queryRun (queryIso R n K hK phi) control initial T) hx hy
  have ho := actual_reference_run_overlap R n K hK theta phi hc control initial hnorm T
  have hsquare := (sq_le_sq₀ (overlapFloor_nonneg (Real.cos (phi - theta)) T)
    (norm_nonneg (inner ℂ (queryRun (queryIso R n K hK theta) control initial T)
      (queryRun (queryIso R n K hK phi) control initial T)))).mpr ho
  exact hb.trans (Real.sqrt_le_sqrt (sub_le_sub_left hsquare 1))

end ActualRun

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceArbitraryDimension
