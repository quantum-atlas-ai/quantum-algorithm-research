import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Literal fresh-sign query kernels

The active two-dimensional rotation and its three-dimensional extension are
actual unitary matrices. The returned flag uses `Sum.inl` and `Sum.inr` as the
two sign labels. Its amplitudes are normalized by the actual inverse square
root of two. Cross Grams are computed from those matrices, not supplied as
premises. An arbitrary known left unitary cancels from the actual conjugated
ordinary-query branches.

These kernels do not define a whole adaptive protocol or
prove an amplitude-estimation theorem. No assumption about a desired output
law or a desired cross Gram is introduced.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel

open Matrix
open scoped BigOperators

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- The actual rotation on the active plane. -/
noncomputable def rotation2 (t : ℝ) : M2 :=
  !![(Real.cos t : ℂ), -(Real.sin t : ℂ);
     (Real.sin t : ℂ), (Real.cos t : ℂ)]

/-- The active rotation with one dormant coordinate. -/
noncomputable def rotation3 (t : ℝ) : M3 :=
  !![(Real.cos t : ℂ), -(Real.sin t : ℂ), 0;
     (Real.sin t : ℂ), (Real.cos t : ℂ), 0;
     0, 0, 1]

theorem rotation2_zero : rotation2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation2]

theorem rotation3_zero : rotation3 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation3]

/-- Actual two-dimensional branch cross Gram. -/
theorem rotation2_cross (theta phi : ℝ) :
    (rotation2 theta)ᴴ * rotation2 phi = rotation2 (phi - theta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Real.cos_sub, Real.sin_sub,
      ← Complex.cos_conj, ← Complex.sin_conj] <;> ring

/-- Actual three-dimensional branch cross Gram. -/
theorem rotation3_cross (theta phi : ℝ) :
    (rotation3 theta)ᴴ * rotation3 phi = rotation3 (phi - theta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Real.cos_sub, Real.sin_sub,
      ← Complex.cos_conj, ← Complex.sin_conj] <;> ring

theorem rotation2_unitary (t : ℝ) : rotation2 t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, rotation2_cross]
  simpa using rotation2_zero

theorem rotation3_unitary (t : ℝ) : rotation3 t ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, rotation3_cross]
  simpa using rotation3_zero

/-- The two eigenvalues used in the exact active/dormant recurrence. -/
noncomputable def activeDormantGram (c : ℝ) : M3 :=
  Matrix.diagonal ![(c : ℂ), (c : ℂ), 1]

theorem activeDormantGram_one : activeDormantGram 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [activeDormantGram]

private theorem rotation2_average (t : ℝ) :
    (1 / 2 : ℂ) • (rotation2 t + rotation2 (-t)) =
      (Real.cos t : ℂ) • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation2, Matrix.smul_apply] <;> ring

private theorem rotation3_average (t : ℝ) :
    (1 / 2 : ℂ) • (rotation3 t + rotation3 (-t)) =
      activeDormantGram (Real.cos t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation3, activeDormantGram, Matrix.smul_apply] <;> ring

/-- The actual scalar amplitude of each fresh uniform flag. -/
noncomputable def flagWeight : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem flagWeight_star_mul : star flagWeight * flagWeight = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [flagWeight, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hs]
  norm_num

/-- Append one fresh flag and retain both complete branch amplitudes. -/
noncomputable def flaggedPair {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℂ :=
  flagWeight • Matrix.fromRows A B

/-- The flag's actual cross Gram is the half-sum of the branch cross Grams. -/
theorem flaggedPair_cross {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (flaggedPair A B)ᴴ * flaggedPair C D =
      (1 / 2 : ℂ) • (Aᴴ * C + Bᴴ * D) := by
  unfold flaggedPair
  rw [Matrix.conjTranspose_smul,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.fromCols_mul_fromRows, flagWeight_star_mul]

noncomputable def coherent2 (t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  flaggedPair (rotation2 t) (rotation2 (-t))

noncomputable def coherent3 (t : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℂ :=
  flaggedPair (rotation3 t) (rotation3 (-t))

/-- The qubit fresh device has a scalar cross Gram on the whole input space. -/
theorem coherent2_cross (theta phi : ℝ) :
    (coherent2 theta)ᴴ * coherent2 phi =
      (Real.cos (phi - theta) : ℂ) • (1 : M2) := by
  unfold coherent2
  rw [flaggedPair_cross, rotation2_cross, rotation2_cross]
  have hangle : -phi - -theta = -(phi - theta) := by ring
  rw [hangle]
  exact rotation2_average (phi - theta)

/-- The actual three-dimensional fresh device has the claimed diagonal cross Gram. -/
theorem coherent3_cross (theta phi : ℝ) :
    (coherent3 theta)ᴴ * coherent3 phi =
      activeDormantGram (Real.cos (phi - theta)) := by
  unfold coherent3
  rw [flaggedPair_cross, rotation3_cross, rotation3_cross]
  have hangle : -phi - -theta = -(phi - theta) := by ring
  rw [hangle]
  exact rotation3_average (phi - theta)

theorem coherent2_isometry (t : ℝ) : (coherent2 t)ᴴ * coherent2 t = 1 := by
  rw [coherent2_cross]
  simp

theorem coherent3_isometry (t : ℝ) : (coherent3 t)ᴴ * coherent3 t = 1 := by
  rw [coherent3_cross]
  simpa using activeDormantGram_one

/-- The computed matrix Gram directly controls the actual output-vector inner product. -/
theorem coherent3_cross_inner (theta phi : ℝ) (x y : Fin 3 → ℂ) :
    star (coherent3 theta *ᵥ x) ⬝ᵥ (coherent3 phi *ᵥ y) =
      star x ⬝ᵥ (activeDormantGram (Real.cos (phi - theta)) *ᵥ y) := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    coherent3_cross]

theorem coherent3_preserves_inner (t : ℝ) (x y : Fin 3 → ℂ) :
    star (coherent3 t *ᵥ x) ⬝ᵥ (coherent3 t *ᵥ y) = star x ⬝ᵥ y := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    coherent3_isometry, Matrix.vecMul_one]

theorem coherent2_preserves_inner (t : ℝ) (x y : Fin 2 → ℂ) :
    star (coherent2 t *ᵥ x) ⬝ᵥ (coherent2 t *ᵥ y) = star x ⬝ᵥ y := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    coherent2_isometry, Matrix.vecMul_one]

/-- The reflection fixes the known anchor and reverses the active rotation. -/
def reflection3 : M3 := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

theorem reflection3_self_adjoint : reflection3ᴴ = reflection3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection3, Matrix.conjTranspose_apply]

theorem reflection3_involution : reflection3 * reflection3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.cons_val_two]

theorem reflection3_rotation (t : ℝ) :
    reflection3 * rotation3 t * reflection3 = rotation3 (-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection3, rotation3, Matrix.mul_apply, Fin.sum_univ_three]

def signFrame3 (s : Bool) : M3 := if s then reflection3 else 1

theorem signFrame3_self_adjoint (s : Bool) : (signFrame3 s)ᴴ = signFrame3 s := by
  cases s <;> simp [signFrame3, reflection3_self_adjoint]

theorem signFrame3_involution (s : Bool) : signFrame3 s * signFrame3 s = 1 := by
  cases s <;> simp [signFrame3, reflection3_involution]

theorem signFrame3_unitary (s : Bool) : signFrame3 s ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    signFrame3_self_adjoint, signFrame3_involution]

noncomputable def signBranch3 (t : ℝ) (s : Bool) : M3 :=
  if s then rotation3 (-t) else rotation3 t

theorem signFrame3_conjugates (t : ℝ) (s : Bool) :
    signFrame3 s * rotation3 t * signFrame3 s = signBranch3 t s := by
  cases s <;> simp [signFrame3, signBranch3, reflection3_rotation]

/-- An ordinary-forward query with known `K` left factor. -/
noncomputable def ordinaryOracle3 (K : M3) (t : ℝ) : M3 := K * rotation3 t

/-- There is exactly one occurrence of the ordinary oracle between known frames. -/
noncomputable def rawBranch3 (K : M3) (t : ℝ) (s : Bool) : M3 :=
  signFrame3 s * ordinaryOracle3 K t * signFrame3 s

noncomputable def branchCorrection3 (K : M3) (s : Bool) : M3 :=
  signFrame3 s * Kᴴ * signFrame3 s

theorem rawBranch3_unitary (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (t : ℝ) (s : Bool) : rawBranch3 K t s ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  unfold rawBranch3 ordinaryOracle3
  exact (Matrix.unitaryGroup (Fin 3) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin 3) ℂ).mul_mem (signFrame3_unitary s)
      ((Matrix.unitaryGroup (Fin 3) ℂ).mul_mem hK (rotation3_unitary t)))
    (signFrame3_unitary s)

theorem branchCorrection3_unitary (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (s : Bool) : branchCorrection3 K s ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hKH : Kᴴ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using hK.2
  unfold branchCorrection3
  exact (Matrix.unitaryGroup (Fin 3) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin 3) ℂ).mul_mem (signFrame3_unitary s) hKH)
    (signFrame3_unitary s)

/-- Known postprocessing cancels `K` from the actual returned branch. -/
theorem corrected_rawBranch3 (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (t : ℝ) (s : Bool) :
    branchCorrection3 K s * rawBranch3 K t s = signBranch3 t s := by
  have hKK : Kᴴ * K = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hK.1
  unfold branchCorrection3 rawBranch3 ordinaryOracle3
  calc
    (signFrame3 s * Kᴴ * signFrame3 s) *
        (signFrame3 s * (K * rotation3 t) * signFrame3 s) =
      signFrame3 s * Kᴴ * (signFrame3 s * signFrame3 s) * K *
        rotation3 t * signFrame3 s := by simp only [Matrix.mul_assoc]
    _ = signFrame3 s * (Kᴴ * K) * rotation3 t * signFrame3 s := by
      rw [signFrame3_involution, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = signFrame3 s * rotation3 t * signFrame3 s := by
      rw [hKK, Matrix.mul_one]
    _ = signBranch3 t s := signFrame3_conjugates t s

/-- The cross Gram is computed before correction and uses no commutation of `K`. -/
theorem rawBranch3_cross (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (s : Bool) :
    (rawBranch3 K theta s)ᴴ * rawBranch3 K phi s = signBranch3 (phi - theta) s := by
  have hKK : Kᴴ * K = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hK.1
  unfold rawBranch3 ordinaryOracle3
  calc
    (signFrame3 s * (K * rotation3 theta) * signFrame3 s)ᴴ *
        (signFrame3 s * (K * rotation3 phi) * signFrame3 s) =
      signFrame3 s * (rotation3 theta)ᴴ * Kᴴ *
        (signFrame3 s * signFrame3 s) * K * rotation3 phi * signFrame3 s := by
          simp only [Matrix.conjTranspose_mul, signFrame3_self_adjoint, Matrix.mul_assoc]
    _ = signFrame3 s * ((rotation3 theta)ᴴ * (Kᴴ * K) * rotation3 phi) *
        signFrame3 s := by
      rw [signFrame3_involution, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = signFrame3 s * ((rotation3 theta)ᴴ * rotation3 phi) * signFrame3 s := by
      rw [hKK, Matrix.mul_one]
    _ = signFrame3 s * rotation3 (phi - theta) * signFrame3 s := by
      rw [rotation3_cross]
    _ = signBranch3 (phi - theta) s := signFrame3_conjugates (phi - theta) s

noncomputable def rawCoherent3 (K : M3) (t : ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℂ :=
  flaggedPair (rawBranch3 K t false) (rawBranch3 K t true)

/-- Even before the known label correction, the actual coherent Gram is diagonal. -/
theorem rawCoherent3_cross (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) :
    (rawCoherent3 K theta)ᴴ * rawCoherent3 K phi =
      activeDormantGram (Real.cos (phi - theta)) := by
  unfold rawCoherent3
  rw [flaggedPair_cross, rawBranch3_cross K hK, rawBranch3_cross K hK]
  simpa only [signBranch3, Bool.false_eq_true, if_false, if_true] using
    rotation3_average (phi - theta)

theorem rawCoherent3_isometry (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (t : ℝ) : (rawCoherent3 K t)ᴴ * rawCoherent3 K t = 1 := by
  rw [rawCoherent3_cross K hK]
  simpa using activeDormantGram_one

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
