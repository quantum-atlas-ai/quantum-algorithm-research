import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
/-!
# Actual parallel tensor kernels for the fresh-sign device

The rectangular matrix below is built from the actual uncorrected coherent
kernel, one tensor factor for each query slot. Its input has no incoming
flags. An arbitrary finite reference is retained by an identity factor.

The cross Gram is computed from these matrices. Its diagonal entries are
products of `cos (phi - theta)` and `1`, so every normalized common input
(including data entangled with a finite reference) has real output overlap
at least `cos (phi - theta) ^ T` when the cosine is nonnegative. The tensor
product of active basis inputs attains equality.

This is a matrix theorem about the stated parallel device family. The
recursion does not itself supply a circuit cost ledger, a compilation of
arbitrary CP strategies, or an optimality theorem for a broader model.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallel

open Matrix
open FreshDeviceKernel
open scoped BigOperators Kronecker

universe u

/-- A right-associated tensor register, including its one-dimensional empty case. -/
def TensorIndex (I : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => I × TensorIndex I n

instance tensorIndexFintype (I : Type u) [Fintype I] :
    (n : ℕ) → Fintype (TensorIndex I n)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | n + 1 =>
      letI := tensorIndexFintype I n
      inferInstanceAs (Fintype (I × TensorIndex I n))

instance tensorIndexDecidableEq (I : Type u) [DecidableEq I] :
    (n : ℕ) → DecidableEq (TensorIndex I n)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u + 1})
  | n + 1 =>
      letI := tensorIndexDecidableEq I n
      inferInstanceAs (DecidableEq (I × TensorIndex I n))

abbrev InputIndex (T : ℕ) := TensorIndex (Fin 3) T
abbrev OutputIndex (T : ℕ) := TensorIndex (Fin 3 ⊕ Fin 3) T

/-- The literal tensor recursion on actual rectangular query kernels. -/
def parallelKernel (K : M3) (eta : ℝ) :
    (T : ℕ) → Matrix (OutputIndex T) (InputIndex T) ℂ
  | 0 => (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
  | T + 1 => rawCoherent3 K eta ⊗ₖ parallelKernel K eta T

/-- Actual action on all parallel inputs and a common finite reference. -/
def referenceKernel (R : Type*) [DecidableEq R] (K : M3) (eta : ℝ) (T : ℕ) :
    Matrix (OutputIndex T × R) (InputIndex T × R) ℂ :=
  parallelKernel K eta T ⊗ₖ (1 : Matrix R R ℂ)

/-- The third coordinate is dormant; both other coordinates are active. -/
def localWeight (c : ℝ) (i : Fin 3) : ℝ := if i = 2 then 1 else c

/-- Each diagonal entry is a literal product of active/dormant weights. -/
def sectorWeight (c : ℝ) : (T : ℕ) → InputIndex T → ℝ
  | 0, _ => 1
  | T + 1, i => localWeight c i.1 * sectorWeight c T i.2

/-- Number of active coordinates in a tensor basis sector. -/
def activeCount : (T : ℕ) → InputIndex T → ℕ
  | 0, _ => 0
  | T + 1, i => (if i.1 = 2 then 0 else 1) + activeCount T i.2

/-- The tensor product of the computed one-query cross Grams. -/
def parallelGram (c : ℝ) :
    (T : ℕ) → Matrix (InputIndex T) (InputIndex T) ℂ
  | 0 => Matrix.diagonal (fun _ : InputIndex 0 => (1 : ℂ))
  | T + 1 => activeDormantGram c ⊗ₖ parallelGram c T

theorem sectorWeight_eq_pow (c : ℝ) (T : ℕ) (i : InputIndex T) :
    sectorWeight c T i = c ^ activeCount T i := by
  induction T with
  | zero => simp [sectorWeight, activeCount]
  | succ T ih =>
      rcases i with ⟨j, i⟩
      by_cases hj : j = 2
      · simp [sectorWeight, activeCount, localWeight, hj, ih]
      · simp [sectorWeight, activeCount, localWeight, hj, ih, pow_add]

theorem localWeight_nonneg (c : ℝ) (hc0 : 0 ≤ c) (i : Fin 3) :
    0 ≤ localWeight c i := by
  unfold localWeight
  split_ifs
  · exact zero_le_one
  · exact hc0

theorem le_localWeight (c : ℝ) (hc1 : c ≤ 1) (i : Fin 3) :
    c ≤ localWeight c i := by
  unfold localWeight
  split_ifs <;> simp_all

theorem sectorWeight_nonneg (c : ℝ) (hc0 : 0 ≤ c) (T : ℕ) (i : InputIndex T) :
    0 ≤ sectorWeight c T i := by
  induction T with
  | zero => simp [sectorWeight]
  | succ T ih =>
      exact mul_nonneg (localWeight_nonneg c hc0 i.1) (ih i.2)

theorem pow_le_sectorWeight (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (T : ℕ) (i : InputIndex T) : c ^ T ≤ sectorWeight c T i := by
  induction T with
  | zero => simp [sectorWeight]
  | succ T ih =>
      change c ^ (T + 1) ≤ localWeight c i.1 * sectorWeight c T i.2
      rw [pow_succ']
      exact mul_le_mul (le_localWeight c hc1 i.1) (ih i.2)
        (pow_nonneg hc0 T) (localWeight_nonneg c hc0 i.1)

private theorem activeDormantGram_diagonal (c : ℝ) :
    activeDormantGram c = Matrix.diagonal (fun i => (localWeight c i : ℂ)) := by
  unfold activeDormantGram
  congr 1
  funext i
  fin_cases i <;> norm_num [localWeight, Matrix.cons_val_two, Fin.ext_iff]

/-- Matrix equality computed from the actual kernels, with no Gram premise. -/
theorem parallelKernel_cross (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (T : ℕ) :
    (parallelKernel K theta T)ᴴ * parallelKernel K phi T =
      parallelGram (Real.cos (phi - theta)) T := by
  induction T with
  | zero =>
      change ((1 : Matrix PUnit.{1} PUnit.{1} ℂ)ᴴ *
          (1 : Matrix PUnit.{1} PUnit.{1} ℂ) : Matrix PUnit.{1} PUnit.{1} ℂ) =
        Matrix.diagonal (fun _ : PUnit.{1} => (1 : ℂ))
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.diagonal_one]
  | succ T ih =>
      change (rawCoherent3 K theta ⊗ₖ parallelKernel K theta T)ᴴ *
          (rawCoherent3 K phi ⊗ₖ parallelKernel K phi T) =
        activeDormantGram (Real.cos (phi - theta)) ⊗ₖ
          parallelGram (Real.cos (phi - theta)) T
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        rawCoherent3_cross K hK, ih]

theorem parallelGram_diagonal (c : ℝ) (T : ℕ) :
    parallelGram c T = Matrix.diagonal (fun i => (sectorWeight c T i : ℂ)) := by
  induction T with
  | zero =>
      simp only [parallelGram, sectorWeight, Complex.ofReal_one]
  | succ T ih =>
      change activeDormantGram c ⊗ₖ parallelGram c T = _
      rw [activeDormantGram_diagonal, ih, Matrix.diagonal_kronecker_diagonal]
      congr 1
      funext i
      simp only [sectorWeight, Complex.ofReal_mul]

theorem parallelGram_one (T : ℕ) :
    parallelGram 1 T = (1 : Matrix (InputIndex T) (InputIndex T) ℂ) := by
  rw [parallelGram_diagonal]
  have hs : (fun i : InputIndex T => (sectorWeight 1 T i : ℂ)) =
      (fun _ : InputIndex T => (1 : ℂ)) := by
    funext i
    rw [sectorWeight_eq_pow]
    simp only [one_pow, Complex.ofReal_one]
  rw [hs]
  exact Matrix.diagonal_one

theorem parallelKernel_isometry (K : M3)
    (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (eta : ℝ) (T : ℕ) :
    (parallelKernel K eta T)ᴴ * parallelKernel K eta T = 1 := by
  rw [parallelKernel_cross K hK]
  simpa using parallelGram_one T

section Reference

variable (R : Type*) [Fintype R] [DecidableEq R]

/-- The actual reference-preserving cross Gram is diagonal in the full input. -/
theorem actual_parallel_cross (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (T : ℕ) :
    (referenceKernel R K theta T)ᴴ * referenceKernel R K phi T =
      Matrix.diagonal (fun i : InputIndex T × R =>
        (sectorWeight (Real.cos (phi - theta)) T i.1 : ℂ)) := by
  unfold referenceKernel
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, parallelKernel_cross K hK,
    parallelGram_diagonal]
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp only [mul_one]

theorem referenceKernel_isometry (K : M3)
    (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (eta : ℝ) (T : ℕ) :
    (referenceKernel R K eta T)ᴴ * referenceKernel R K eta T = 1 := by
  unfold referenceKernel
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, parallelKernel_isometry K hK,
    Matrix.one_kronecker_one]

theorem referenceKernel_preserves_inner (K : M3)
    (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (eta : ℝ) (T : ℕ)
    (x y : InputIndex T × R → ℂ) :
    star (referenceKernel R K eta T *ᵥ x) ⬝ᵥ
        (referenceKernel R K eta T *ᵥ y) = star x ⬝ᵥ y := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    referenceKernel_isometry R K hK, Matrix.vecMul_one]

private theorem physical_diagonal_inner {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (x : I → ℂ) :
    star x ⬝ᵥ (Matrix.diagonal (fun i => (w i : ℂ)) *ᵥ x) =
      ((∑ i, w i * Complex.normSq (x i) : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hnorm : star (x i) * x i = (Complex.normSq (x i) : ℂ) := by
    simpa only [Complex.star_def] using
      (Complex.normSq_eq_conj_mul_self (z := x i)).symm
  calc
    star (x i) * ((w i : ℂ) * x i) =
        (w i : ℂ) * (star (x i) * x i) := by ring
    _ = _ := by rw [hnorm]

private theorem physical_normSq_sum {I : Type*} [Fintype I]
    (x : I → ℂ) (hx : star x ⬝ᵥ x = 1) : ∑ i, Complex.normSq (x i) = 1 := by
  have he : ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) = star x ⬝ᵥ x := by
    simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Complex.star_def] using
      (Complex.normSq_eq_conj_mul_self (z := x i))
  have hr := congrArg Complex.re (he.trans hx)
  simpa only [Complex.ofReal_re, Complex.one_re] using hr

/-- The physical output inner product is a real weighted average of actual sectors. -/
theorem actual_parallel_inner (K : M3)
    (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (theta phi : ℝ) (T : ℕ)
    (x : InputIndex T × R → ℂ) :
    star (referenceKernel R K theta T *ᵥ x) ⬝ᵥ
        (referenceKernel R K phi T *ᵥ x) =
      ((∑ i : InputIndex T × R,
        sectorWeight (Real.cos (phi - theta)) T i.1 * Complex.normSq (x i) : ℝ) : ℂ) := by
  calc
    _ = star x ⬝ᵥ (((referenceKernel R K theta T)ᴴ *
          referenceKernel R K phi T) *ᵥ x) := by
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = _ := by
      rw [actual_parallel_cross R K hK]
      exact physical_diagonal_inner _ x

/-- Arbitrary entangled common inputs have normalized outputs and real overlap at least `c^T`. -/
theorem actual_parallel_same_input (K : M3)
    (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ)
    (x : InputIndex T × R → ℂ) (hx : star x ⬝ᵥ x = 1) :
    star (referenceKernel R K theta T *ᵥ x) ⬝ᵥ
        (referenceKernel R K theta T *ᵥ x) = 1 ∧
    star (referenceKernel R K phi T *ᵥ x) ⬝ᵥ
        (referenceKernel R K phi T *ᵥ x) = 1 ∧
    (star (referenceKernel R K theta T *ᵥ x) ⬝ᵥ
        (referenceKernel R K phi T *ᵥ x)).im = 0 ∧
    Real.cos (phi - theta) ^ T ≤
      (star (referenceKernel R K theta T *ᵥ x) ⬝ᵥ
        (referenceKernel R K phi T *ᵥ x)).re := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [referenceKernel_preserves_inner R K hK, hx]
  · rw [referenceKernel_preserves_inner R K hK, hx]
  · rw [actual_parallel_inner R K hK]
    exact Complex.ofReal_im _
  · rw [actual_parallel_inner R K hK, Complex.ofReal_re]
    calc
      Real.cos (phi - theta) ^ T =
          ∑ i : InputIndex T × R,
            Real.cos (phi - theta) ^ T * Complex.normSq (x i) := by
        rw [← Finset.mul_sum, physical_normSq_sum x hx, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right
          (pow_le_sectorWeight (Real.cos (phi - theta)) hc0 (Real.cos_le_one _) T i.1)
          (Complex.normSq_nonneg (x i))

/-- Every data factor is the first active basis vector. -/
def activeIndex : (T : ℕ) → InputIndex T
  | 0 => PUnit.unit
  | T + 1 => (0, activeIndex T)

/-- A normalized product probe, with any chosen reference basis vector. -/
def activeProbe (T : ℕ) (r : R) : InputIndex T × R → ℂ :=
  Pi.single (activeIndex T, r) 1

theorem activeProbe_normalized (T : ℕ) (r : R) :
    star (activeProbe R T r) ⬝ᵥ activeProbe R T r = 1 := by
  simp [activeProbe, Pi.star_single]

theorem activeIndex_weight (c : ℝ) (T : ℕ) :
    sectorWeight c T (activeIndex T) = c ^ T := by
  induction T with
  | zero => simp [sectorWeight]
  | succ T ih =>
      simp [sectorWeight, activeIndex, localWeight, ih, pow_succ']

/-- The actual active product probe attains the overlap `c^T`, even at `T=0` and `c=0`. -/
theorem actual_active_product_probe (K : M3)
    (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (theta phi : ℝ) (T : ℕ) (r : R) :
    star (referenceKernel R K theta T *ᵥ activeProbe R T r) ⬝ᵥ
        (referenceKernel R K phi T *ᵥ activeProbe R T r) =
      (Real.cos (phi - theta) ^ T : ℂ) := by
  calc
    _ = star (activeProbe R T r) ⬝ᵥ
        (((referenceKernel R K theta T)ᴴ * referenceKernel R K phi T) *ᵥ
          activeProbe R T r) := by
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = _ := by
      rw [actual_parallel_cross R K hK]
      simp [activeProbe, Pi.star_single, activeIndex_weight]

end Reference

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallel
