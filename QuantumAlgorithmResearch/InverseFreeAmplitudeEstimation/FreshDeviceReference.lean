import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceOverlap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
/-!
# Actual fresh flags, arbitrary finite references, and common controls

The base matrix acts on the data and as identity on an arbitrary finite
reference. Every existing flag is retained as a direct-sum coordinate. A query
appends a new, uniformly weighted flag; there is no incoming flag in its input
space. The controls may act on the data, reference, and all previous flags.

The three-dimensional family uses the actual uncorrected ordinary-query
branches with arbitrary known unitary `K`. The two-dimensional family uses the
actual corrected rotations. Matrix Grams are computed from those kernels,
then consumed by the evolving-state theorem. No desired output overlap or
desired cross Gram is an assumption of either final consumer.

This module does not formalize arbitrary-operation purification, the attaining
feedback protocol, trace distance, or the final binary measurement.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference

open Matrix
open scoped BigOperators Kronecker InnerProductSpace
open FreshDeviceKernel FreshDevice

/-- Old flags are direct-sum coordinates; the successor adds one new flag. -/
def FlagIndex (I : Type*) : ℕ → Type _
  | 0 => I
  | n + 1 => FlagIndex I n ⊕ FlagIndex I n

instance flagIndexFintype (I : Type*) [Fintype I] :
    (n : ℕ) → Fintype (FlagIndex I n)
  | 0 => inferInstanceAs (Fintype I)
  | n + 1 =>
      letI := flagIndexFintype I n
      inferInstanceAs (Fintype (FlagIndex I n ⊕ FlagIndex I n))

instance flagIndexDecidableEq (I : Type*) [DecidableEq I] :
    (n : ℕ) → DecidableEq (FlagIndex I n)
  | 0 => inferInstanceAs (DecidableEq I)
  | n + 1 =>
      letI := flagIndexDecidableEq I n
      inferInstanceAs (DecidableEq (FlagIndex I n ⊕ FlagIndex I n))

/-- An operator acts identically on all retained old-flag sectors. -/
def repeatMatrix {I : Type*} (A : Matrix I I ℂ) :
    (n : ℕ) → Matrix (FlagIndex I n) (FlagIndex I n) ℂ
  | 0 => A
  | n + 1 => Matrix.fromBlocks (repeatMatrix A n) 0 0 (repeatMatrix A n)

section Repeat

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem repeatMatrix_one (n : ℕ) :
    repeatMatrix (1 : Matrix I I ℂ) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Matrix.fromBlocks (repeatMatrix (1 : Matrix I I ℂ) n) 0 0
        (repeatMatrix (1 : Matrix I I ℂ) n) =
          (1 : Matrix (FlagIndex I n ⊕ FlagIndex I n) (FlagIndex I n ⊕ FlagIndex I n) ℂ)
      rw [ih]
      exact Matrix.fromBlocks_one

omit [Fintype I] [DecidableEq I] in
theorem repeatMatrix_add (A B : Matrix I I ℂ) (n : ℕ) :
    repeatMatrix (A + B) n = repeatMatrix A n + repeatMatrix B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Matrix.fromBlocks (repeatMatrix (A + B) n) 0 0 (repeatMatrix (A + B) n) =
        Matrix.fromBlocks (repeatMatrix A n) 0 0 (repeatMatrix A n) +
          Matrix.fromBlocks (repeatMatrix B n) 0 0 (repeatMatrix B n)
      rw [ih, Matrix.fromBlocks_add]
      simp

omit [Fintype I] [DecidableEq I] in
theorem repeatMatrix_smul (z : ℂ) (A : Matrix I I ℂ) (n : ℕ) :
    repeatMatrix (z • A) n = z • repeatMatrix A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Matrix.fromBlocks (repeatMatrix (z • A) n) 0 0 (repeatMatrix (z • A) n) =
        z • Matrix.fromBlocks (repeatMatrix A n) 0 0 (repeatMatrix A n)
      rw [ih, Matrix.fromBlocks_smul]
      simp

omit [Fintype I] [DecidableEq I] in
theorem repeatMatrix_sub (A B : Matrix I I ℂ) (n : ℕ) :
    repeatMatrix (A - B) n = repeatMatrix A n - repeatMatrix B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Matrix.fromBlocks (repeatMatrix (A - B) n) 0 0 (repeatMatrix (A - B) n) =
        Matrix.fromBlocks (repeatMatrix A n) 0 0 (repeatMatrix A n) -
          Matrix.fromBlocks (repeatMatrix B n) 0 0 (repeatMatrix B n)
      rw [ih]
      ext i j
      cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.sub_apply]

theorem repeatMatrix_mul (A B : Matrix I I ℂ) (n : ℕ) :
    repeatMatrix (A * B) n = repeatMatrix A n * repeatMatrix B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Matrix.fromBlocks (repeatMatrix (A * B) n) 0 0 (repeatMatrix (A * B) n) =
        Matrix.fromBlocks (repeatMatrix A n) 0 0 (repeatMatrix A n) *
          Matrix.fromBlocks (repeatMatrix B n) 0 0 (repeatMatrix B n)
      rw [ih, Matrix.fromBlocks_multiply]
      simp

omit [Fintype I] [DecidableEq I] in
theorem repeatMatrix_star (A : Matrix I I ℂ) (n : ℕ) :
    repeatMatrix Aᴴ n = (repeatMatrix A n)ᴴ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Matrix.fromBlocks (repeatMatrix Aᴴ n) 0 0 (repeatMatrix Aᴴ n) =
        (Matrix.fromBlocks (repeatMatrix A n) 0 0 (repeatMatrix A n))ᴴ
      rw [ih, Matrix.fromBlocks_conjTranspose]
      simp

end Repeat

section Reference

variable (R : Type*) [Fintype R] [DecidableEq R] {d : ℕ}

/-- One actual data operator, an untouched finite reference, and all old flags. -/
def liftMatrix (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (FlagIndex (Fin d × R) n) (FlagIndex (Fin d × R) n) ℂ :=
  repeatMatrix (A ⊗ₖ (1 : Matrix R R ℂ)) n

omit [Fintype R] in
theorem liftMatrix_one (n : ℕ) : liftMatrix R (1 : Matrix (Fin d) (Fin d) ℂ) n = 1 := by
  simp only [liftMatrix, Matrix.one_kronecker_one, repeatMatrix_one]

omit [Fintype R] in
theorem liftMatrix_add (A B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    liftMatrix R (A + B) n = liftMatrix R A n + liftMatrix R B n := by
  simp only [liftMatrix, Matrix.add_kronecker, repeatMatrix_add]

omit [Fintype R] in
theorem liftMatrix_smul (z : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    liftMatrix R (z • A) n = z • liftMatrix R A n := by
  simp only [liftMatrix, Matrix.smul_kronecker, repeatMatrix_smul]

omit [Fintype R] in
theorem liftMatrix_sub (A B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    liftMatrix R (A - B) n = liftMatrix R A n - liftMatrix R B n := by
  have hbase : (A - B) ⊗ₖ (1 : Matrix R R ℂ) =
      A ⊗ₖ (1 : Matrix R R ℂ) - B ⊗ₖ (1 : Matrix R R ℂ) := by
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  simp only [liftMatrix, hbase, repeatMatrix_sub]

theorem liftMatrix_mul (A B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    liftMatrix R (A * B) n = liftMatrix R A n * liftMatrix R B n := by
  unfold liftMatrix
  rw [← repeatMatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype R] in
theorem liftMatrix_star (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    liftMatrix R Aᴴ n = (liftMatrix R A n)ᴴ := by
  simp only [liftMatrix, ← repeatMatrix_star, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem liftMatrix_cross (A B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (liftMatrix R A n)ᴴ * liftMatrix R B n = liftMatrix R (Aᴴ * B) n := by
  rw [← liftMatrix_star, ← liftMatrix_mul]

end Reference

/-- The actual weighted rectangular matrix appending a previously absent flag. -/
def appendFlag {I : Type*} (A B : Matrix I I ℂ) : Matrix (I ⊕ I) I ℂ :=
  flagWeight • Matrix.fromRows A B

private theorem weight_star_mul : star flagWeight * flagWeight = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [flagWeight, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hs]
  norm_num

theorem appendFlag_cross {I : Type*} [Fintype I] (A B C D : Matrix I I ℂ) :
    (appendFlag A B)ᴴ * appendFlag C D = (1 / 2 : ℂ) • (Aᴴ * C + Bᴴ * D) := by
  unfold appendFlag
  rw [Matrix.conjTranspose_smul,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.fromCols_mul_fromRows, weight_star_mul]

theorem appendFlag_lift_cross (R : Type*) [Fintype R] [DecidableEq R]
    {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (appendFlag (liftMatrix R A n) (liftMatrix R B n))ᴴ *
        appendFlag (liftMatrix R C n) (liftMatrix R D n) =
      liftMatrix R ((flaggedPair A B)ᴴ * flaggedPair C D) n := by
  rw [appendFlag_cross, flaggedPair_cross, liftMatrix_smul, liftMatrix_add,
    liftMatrix_cross, liftMatrix_cross]

section Hilbert

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
private theorem inner_vec (x y : I → ℂ) :
    inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

private theorem matrix_one_apply (x : EuclideanSpace ℂ I) :
    (1 : Matrix I I ℂ).toEuclideanLin x = x := by
  change WithLp.toLp 2 ((1 : Matrix I I ℂ) *ᵥ x.ofLp) = x
  rw [Matrix.one_mulVec]


private theorem matrix_band_inner (a b : ℂ) (Z : Matrix I I ℂ)
    (x y : EuclideanSpace ℂ I) :
    inner ℂ x ((a • (1 : Matrix I I ℂ) - b • Z).toEuclideanLin y) =
      a * inner ℂ x y - b * inner ℂ x (Z.toEuclideanLin y) := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, inner_smul_right, matrix_one_apply]

end Hilbert

section Physical

variable (R : Type*) [Fintype R] [DecidableEq R]

abbrev Space (d n : ℕ) := EuclideanSpace ℂ (FlagIndex (Fin d × R) n)

/-- One actual uncorrected ordinary-query device block with a fresh outgoing flag. -/
def queryMatrix3 (K : M3) (t : ℝ) (n : ℕ) :
    Matrix (FlagIndex (Fin 3 × R) (n + 1)) (FlagIndex (Fin 3 × R) n) ℂ :=
  appendFlag (liftMatrix R (rawBranch3 K t false) n)
    (liftMatrix R (rawBranch3 K t true) n)

/-- The actual corrected qubit device block with a fresh outgoing flag. -/
def queryMatrix2 (t : ℝ) (n : ℕ) :
    Matrix (FlagIndex (Fin 2 × R) (n + 1)) (FlagIndex (Fin 2 × R) n) ℂ :=
  appendFlag (liftMatrix R (rotation2 t) n) (liftMatrix R (rotation2 (-t)) n)

theorem queryMatrix3_cross (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (n : ℕ) :
    (queryMatrix3 R K theta n)ᴴ * queryMatrix3 R K phi n =
      liftMatrix R (activeDormantGram (Real.cos (phi - theta))) n := by
  change
    (appendFlag (liftMatrix R (rawBranch3 K theta false) n)
      (liftMatrix R (rawBranch3 K theta true) n) :
        Matrix (FlagIndex (Fin 3 × R) n ⊕ FlagIndex (Fin 3 × R) n)
          (FlagIndex (Fin 3 × R) n) ℂ)ᴴ *
      appendFlag (liftMatrix R (rawBranch3 K phi false) n)
        (liftMatrix R (rawBranch3 K phi true) n) = _
  calc
    _ = liftMatrix R
        ((flaggedPair (rawBranch3 K theta false) (rawBranch3 K theta true))ᴴ *
          flaggedPair (rawBranch3 K phi false) (rawBranch3 K phi true)) n :=
      appendFlag_lift_cross R (rawBranch3 K theta false) (rawBranch3 K theta true)
        (rawBranch3 K phi false) (rawBranch3 K phi true) n
    _ = _ := by
      change liftMatrix R ((rawCoherent3 K theta)ᴴ * rawCoherent3 K phi) n = _
      rw [rawCoherent3_cross K hK]

theorem queryMatrix2_cross (theta phi : ℝ) (n : ℕ) :
    (queryMatrix2 R theta n)ᴴ * queryMatrix2 R phi n =
      (Real.cos (phi - theta) : ℂ) • (1 : Matrix (FlagIndex (Fin 2 × R) n)
        (FlagIndex (Fin 2 × R) n) ℂ) := by
  change
    (appendFlag (liftMatrix R (rotation2 theta) n) (liftMatrix R (rotation2 (-theta)) n) :
      Matrix (FlagIndex (Fin 2 × R) n ⊕ FlagIndex (Fin 2 × R) n)
        (FlagIndex (Fin 2 × R) n) ℂ)ᴴ *
      appendFlag (liftMatrix R (rotation2 phi) n) (liftMatrix R (rotation2 (-phi)) n) = _
  calc
    _ = liftMatrix R
        ((flaggedPair (rotation2 theta) (rotation2 (-theta)))ᴴ *
          flaggedPair (rotation2 phi) (rotation2 (-phi))) n :=
      appendFlag_lift_cross R (rotation2 theta) (rotation2 (-theta))
        (rotation2 phi) (rotation2 (-phi)) n
    _ = _ := by
      change liftMatrix R ((coherent2 theta)ᴴ * coherent2 phi) n = _
      rw [coherent2_cross, liftMatrix_smul, liftMatrix_one]

theorem queryMatrix3_isometry (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (t : ℝ) (n : ℕ) : (queryMatrix3 R K t n)ᴴ * queryMatrix3 R K t n = 1 := by
  rw [queryMatrix3_cross R K hK]
  simp only [sub_self, Real.cos_zero, activeDormantGram_one, liftMatrix_one]

theorem queryMatrix2_isometry (t : ℝ) (n : ℕ) :
    (queryMatrix2 R t n)ᴴ * queryMatrix2 R t n = 1 := by
  rw [queryMatrix2_cross]
  simp

def bandSign3 : M3 := Matrix.diagonal ![1, 1, -1]

theorem bandSign3_isometry : bandSign3ᴴ * bandSign3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bandSign3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem gram_two_band (c : ℝ) : activeDormantGram c =
    (((1 + c) / 2 : ℝ) : ℂ) • (1 : M3) -
      (((1 - c) / 2 : ℝ) : ℂ) • bandSign3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [activeDormantGram, bandSign3, Matrix.smul_apply] <;> ring

theorem lift_bandSign3_isometry (n : ℕ) :
    (liftMatrix R bandSign3 n)ᴴ * liftMatrix R bandSign3 n = 1 := by
  rw [liftMatrix_cross, bandSign3_isometry, liftMatrix_one]

def queryIso3 (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (t : ℝ) (n : ℕ) :
    Space R 3 n →ₗᵢ[ℂ] Space R 3 (n + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (queryMatrix3 R K t n) (queryMatrix3_isometry R K hK t n)

def queryIso2 (t : ℝ) (n : ℕ) : Space R 2 n →ₗᵢ[ℂ] Space R 2 (n + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (queryMatrix2 R t n) (queryMatrix2_isometry R t n)

def bandIso3 (n : ℕ) : Space R 3 n →ₗᵢ[ℂ] Space R 3 n :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (liftMatrix R bandSign3 n) (lift_bandSign3_isometry R n)

theorem queryIso3_cross (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (n : ℕ) (x y : Space R 3 n) :
    inner ℂ (queryIso3 R K hK theta n x) (queryIso3 R K hK phi n y) =
      (((1 + Real.cos (phi - theta)) / 2 : ℝ) : ℂ) * inner ℂ x y -
        (((1 - Real.cos (phi - theta)) / 2 : ℝ) : ℂ) *
          inner ℂ x (bandIso3 R n y) := by
  change inner ℂ ((queryMatrix3 R K theta n).toEuclideanLin x)
    ((queryMatrix3 R K phi n).toEuclideanLin y) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, queryMatrix3_cross R K hK, gram_two_band,
    liftMatrix_sub, liftMatrix_smul, liftMatrix_smul, liftMatrix_one]
  exact matrix_band_inner _ _ _ x y

theorem queryIso2_cross (theta phi : ℝ) (n : ℕ) (x y : Space R 2 n) :
    inner ℂ (queryIso2 R theta n x) (queryIso2 R phi n y) =
      (Real.cos (phi - theta) : ℂ) * inner ℂ x y := by
  change inner ℂ ((queryMatrix2 R theta n).toEuclideanLin x)
    ((queryMatrix2 R phi n).toEuclideanLin y) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, queryMatrix2_cross]
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right, matrix_one_apply]

/-- Actual raw three-dimensional device, arbitrary finite references, all old
flags, and all specified common controls. Freshness is in the query's type. -/
theorem actual_reference_run3_overlap
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    overlapFloor (Real.cos (phi - theta)) T ≤
      ‖inner ℂ (queryRun (queryIso3 R K hK theta) control initial T)
        (queryRun (queryIso3 R K hK phi) control initial T)‖ := by
  exact queryRun_overlap_lower (Real.cos (phi - theta)) hc (Real.cos_le_one _)
    (queryIso3 R K hK theta) (queryIso3 R K hK phi) (bandIso3 R)
    (queryIso3_cross R K hK theta phi) control initial hnorm T

/-- The actual corrected qubit device has exact overlap for every common
control, including controls on arbitrary finite references and past flags. -/
theorem actual_reference_run2_inner
    (theta phi : ℝ)
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    inner ℂ (queryRun (queryIso2 R theta) control initial T)
      (queryRun (queryIso2 R phi) control initial T) =
        (Real.cos (phi - theta) : ℂ) ^ T := by
  exact queryRun_inner_eq_scalar_pow (Real.cos (phi - theta))
    (queryIso2 R theta) (queryIso2 R phi) (queryIso2_cross R theta phi)
    control initial hnorm T

end Physical

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference
