module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarAccuracy
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarAssemblyData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarTransport

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Fixed-plane factors consume the actual rational scalar producer -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

theorem binomial_plane_isometry (right : Bool) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (binomialPlaneFrame right) := by
  cases right <;> unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [binomialPlaneFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ] <;> decide

theorem binomial_middle_permutation_unitary :
    binomialMiddlePermutation ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [binomialMiddlePermutation,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

private theorem rotation_coordinates (t : ℚ) (N : ℕ) :
    binomialApproxRotation t N = binomialScalarMatrix (binomialScalarSphere (t,0) N).2.2
      0 (binomialScalarSphere (t,0) N).1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [binomialApproxRotation,binomialScalarMatrix]

/-- Swapping the real scalar coordinates preserves the scalar producer's full error. -/
theorem binomial_rotation_accuracy (t : ℚ) (η : ℚ) (ht : t^2 ≤ 1) (hη : 0 < η) :
    let N := binomialScalarPrecisionGrid η
    binomialApproxRotation t N ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ‖binomialApproxRotation t N-binomialScalarMatrix (binomialResidual (t : ℝ)) 0 t‖ ≤ (η : ℝ) := by
  have hc : rationalBinomialComplexSquare (t,0) ≤ 1 := by simpa [rationalBinomialComplexSquare] using ht
  obtain ⟨_,he,hN,_⟩ := binomial_scalar_precision (t,0) η hc hη
  let N := binomialScalarPrecisionGrid η
  let v := binomialScalarSphere (t,0) N
  have hz : v.2.1 = 0 := by simp [v,binomialScalarSphere]
  have hu := binomial_scalar_sphere (t,0) N hc hN
  change v.1^2+v.2.1^2+v.2.2^2=1 at hu
  rw [hz] at hu
  have huR : (v.1 : ℝ)^2+(v.2.2 : ℝ)^2=1 := by exact_mod_cast (by simpa using hu : v.1^2+v.2.2^2=1)
  refine ⟨?_,?_⟩
  · rw [rotation_coordinates]
    apply binomial_scalar_matrix_unitary
    change (v.2.2 : ℝ)^2+0^2+(v.1 : ℝ)^2=1
    nlinarith
  · have hηR : (0 : ℝ) < η := by exact_mod_cast hη
    have he2 : ‖binomialScalarGate (t,0) N-binomialScalarDilation (rationalBinomialComplex (t,0))‖^2 < (η : ℝ)^2 := by
      nlinarith [norm_nonneg (binomialScalarGate (t,0) N-binomialScalarDilation (rationalBinomialComplex (t,0)))]
    rw [binomial_scalar_gate_coordinates,binomial_scalar_ideal_coordinates,
      binomial_scalar_matrix_sub,binomial_scalar_matrix_norm_sq] at he2
    have hn := binomial_scalar_matrix_norm_sq
      ((v.2.2 : ℝ)-binomialResidual (t : ℝ)) 0 ((v.1 : ℝ)-(t : ℝ))
    norm_num only [rationalBinomialComplexSquare, Rat.cast_add, Rat.cast_pow,
      Rat.cast_zero, add_zero, sub_zero] at he2
    change ((v.1 : ℝ)-(t : ℝ))^2+(v.2.1 : ℝ)^2+
      ((v.2.2 : ℝ)-binomialResidual (t : ℝ))^2 < (η : ℝ)^2 at he2
    rw [rotation_coordinates,binomial_scalar_matrix_sub,sub_self]
    change ‖binomialScalarMatrix ((v.2.2 : ℝ)-binomialResidual (t : ℝ)) 0 ((v.1 : ℝ)-(t : ℝ))‖ ≤ (η : ℝ)
    nlinarith [sq_nonneg (v.2.1 : ℝ)]

/-- Both old plane factors are fixed embeddings, not newly chosen completions. -/
theorem binomial_plane_model (right : Bool) (t : ℝ) :
    binomialFrameExtension (binomialPlaneFrame right) (binomialScalarMatrix (binomialResidual t) 0 t) =
      if right then binomialPairRight t else binomialPairLeft t := by
  cases right <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [binomialFrameExtension,binomialPlaneFrame,binomialScalarMatrix,
      binomialPairRight,binomialPairLeft,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

/-- The old middle factor is a fixed output permutation after one scalar gate. -/
theorem binomial_middle_model (t : ℝ) (d : ℂ) :
    binomialMiddlePermutation * binomialFrameExtension (binomialPlaneFrame false)
      (binomialScalarDilation (binomialCoupling t d)) = binomialPairMiddle t d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialMiddlePermutation,binomialFrameExtension,binomialPlaneFrame,
      binomialScalarDilation,binomialPairMiddle,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fin.sum_univ_succ,Matrix.one_apply]

end QuantumAlgorithmResearch.MultivarNorm
