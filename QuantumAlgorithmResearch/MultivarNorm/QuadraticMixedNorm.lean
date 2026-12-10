module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedWitnessData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialNorm
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Exact mixed-word witness norms and necessary compression scales -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

private def mixedE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

private theorem mixedE01_norm : ‖mixedE01‖ = 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  have hEP : mixedE01ᴴ * mixedE01 = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mixedE01, P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose]
  have hPP : Pᴴ * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose]
  have hP0 : P ≠ 0 := by
    intro hz
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hz
    norm_num [P] at h11
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hPsquare := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hPP] at hPsquare
  have hPnorm : ‖P‖ = 1 := by nlinarith
  have hEsquare := Matrix.l2_opNorm_conjTranspose_mul_self mixedE01
  rw [hEP, hPnorm] at hEsquare
  nlinarith [norm_nonneg mixedE01]

private theorem mixed_polynomial_eq_smul (neg : Bool) (lam mu : ℂ) :
    lam • (quadraticMixedTuple neg false * quadraticMixedTuple neg true) +
      mu • (quadraticMixedTuple neg true * quadraticMixedTuple neg false) =
        quadraticMixedAmplitude neg lam mu • mixedE01 := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases neg <;>
    norm_num [quadraticMixedTuple, quadraticMixedAmplitude, mixedE01,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- G133: arbitrary complex coefficients retain their interference exactly. -/
theorem quadratic_mixed_norm (neg : Bool) (lam mu : ℂ) :
    ‖lam • (quadraticMixedTuple neg false * quadraticMixedTuple neg true) +
      mu • (quadraticMixedTuple neg true * quadraticMixedTuple neg false)‖ =
        ‖quadraticMixedAmplitude neg lam mu‖ := by
  rw [mixed_polynomial_eq_smul, norm_smul, mixedE01_norm, mul_one]

/-- G134: any exact unitary compression must pay at least the witness norm.
This constrains normalization, without bounding the number of queries. -/
theorem quadratic_mixed_normalization_floor (neg : Bool)
    (H : Type) [Fintype H] [DecidableEq H] (lam mu : ℂ)
    (a : ℝ) (ha : 0 < a) (W : Matrix H H ℂ) (L R : Matrix H (Fin 2) ℂ)
    (he : ProjectedUnitaryEncoding ((a : ℂ)⁻¹ •
      (lam • (quadraticMixedTuple neg false * quadraticMixedTuple neg true) +
        mu • (quadraticMixedTuple neg true * quadraticMixedTuple neg false))) W L R) :
    ‖quadraticMixedAmplitude neg lam mu‖ ≤ a := by
  have hn := Qatlib.Concepts.BlockEncoding.EncodingCore.l2_norm_compress_le_one
    he.left_isometry he.unitary he.right_isometry
  rw [he.encoded, norm_smul, quadratic_mixed_norm, norm_inv] at hn
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hn
  have hdiv : ‖quadraticMixedAmplitude neg lam mu‖ / a ≤ 1 := by
    simpa only [div_eq_mul_inv, mul_comm] using hn
  simpa using (div_le_iff₀ ha).mp hdiv

end QuantumAlgorithmResearch.MultivarNorm
