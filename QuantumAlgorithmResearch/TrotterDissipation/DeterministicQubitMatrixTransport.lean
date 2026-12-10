module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrixModel
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitNormalForm
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyBasic
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyLower
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyUpper
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Actual CPTP conjugation, normalized-target covariance, and sharp qubit approximation. -/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix
open Matrix
open scoped ComplexOrder

theorem targetMassForMatrix_pos (M : Operator 2) (hM : IsUnit M)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) : 0 < targetMassForMatrix M ψ := by
  have hψ0 : ψ ≠ 0 := by
    intro hz
    simp [Qatlib.Foundations.PureStateMath.Normalized, hz] at hψ
  have hv : M *ᵥ ψ ≠ 0 := by
    intro hz
    apply hψ0
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hM)
    simpa using hz
  have hv' : ∃ i, (M *ᵥ ψ) i ≠ 0 := by
    simpa only [ne_eq, funext_iff, Pi.zero_apply, not_forall] using hv
  obtain ⟨i, hi⟩ := hv'
  have hp : 0 < ‖(M *ᵥ ψ) i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  exact hp.trans_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖(M *ᵥ ψ) j‖)
    (Finset.mem_univ i))

theorem targetDensityForMatrix_isDensity (M : Operator 2) (hM : IsUnit M)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    IsDensityOperator (targetDensityForMatrix M ψ) := by
  have hp := targetMassForMatrix_pos M hM ψ hψ
  have hi : (0 : ℂ) ≤ (targetMassForMatrix M ψ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hp.le)
  refine ⟨(outerProduct_posSemidef _).smul hi, ?_⟩
  rw [targetDensityForMatrix, Matrix.trace_smul, trace_outerProduct]
  change ((targetMassForMatrix M ψ)⁻¹ : ℂ) * (targetMassForMatrix M ψ : ℂ) = 1
  exact_mod_cast inv_mul_cancel₀ (ne_of_gt hp)

theorem targetMassForMatrix_scale (s : ℝ) (M : Operator 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetMassForMatrix ((s : ℂ) • M) ψ = s ^ 2 * targetMassForMatrix M ψ := by
  simp only [targetMassForMatrix, Matrix.smul_mulVec, Pi.smul_apply, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

private theorem outerProduct_real_smul (s : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    outerProduct ((s : ℂ) • ψ) = ((s ^ 2 : ℝ) : ℂ) • outerProduct ψ := by
  ext i j
  simp [outerProduct_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem targetDensityForMatrix_scale (s : ℝ) (hs : 0 < s) (M : Operator 2)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetDensityForMatrix ((s : ℂ) • M) ψ = targetDensityForMatrix M ψ := by
  simp only [targetDensityForMatrix, targetMassForMatrix_scale, Matrix.smul_mulVec,
    outerProduct_real_smul, smul_smul]
  congr 1
  push_cast
  have hc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [_root_.mul_inv_rev, hc]

theorem targetMassForMatrix_unitary_left (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (M : Operator 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetMassForMatrix (U.val * M) ψ = targetMassForMatrix M ψ := by
  unfold targetMassForMatrix
  rw [← Matrix.mulVec_mulVec]
  simp_rw [← Complex.normSq_eq_norm_sq]
  exact sum_normSq_mulVec_of_mem_unitaryGroup U.property (M *ᵥ ψ)

theorem targetDensityForMatrix_unitary_left (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (M : Operator 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetDensityForMatrix (U.val * M) ψ = U.val * targetDensityForMatrix M ψ * U.valᴴ := by
  simp only [targetDensityForMatrix, targetMassForMatrix_unitary_left,
    ← Matrix.mulVec_mulVec, ← conjBranch_outerProduct, conjBranch_apply,
    Matrix.mul_smul, Matrix.smul_mul]

theorem targetDensityForMatrix_mul_right (M N : Operator 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetDensityForMatrix (M * N) ψ = targetDensityForMatrix M (N *ᵥ ψ) := by
  simp only [targetDensityForMatrix, targetMassForMatrix, ← Matrix.mulVec_mulVec]

theorem unitaryChannel_apply (U : Matrix.unitaryGroup (Fin 2) ℂ) (ρ : Operator 2) :
    (unitaryChannel U).map ρ = U.val * ρ * U.valᴴ := by
  simp [unitaryChannel, unitaryInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches]

private theorem unitary_left_inverse (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    U.valᴴ * U.val = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using U.property.1

private theorem unitary_right_inverse (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    U.val * U.valᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using U.property.2

private theorem star_val (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (star U).val = U.valᴴ := rfl

theorem unitary_normalized (U : Matrix.unitaryGroup (Fin 2) ℂ)
    {ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)} (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) : Qatlib.Foundations.PureStateMath.Normalized (U.val *ᵥ ψ) :=
  normalized_applyGate U.property hψ

theorem targetDensity_normal_form (κ s : ℝ) (hs : 0 < s)
    (U V : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetDensityForMatrix ((s : ℂ) • (U.val * DeterministicQubitFamily.targetMatrix κ * V.valᴴ)) ψ =
      U.val * DeterministicQubitFamily.targetDensity κ (V.valᴴ *ᵥ ψ) * U.valᴴ := by
  rw [targetDensityForMatrix_scale s hs, Matrix.mul_assoc,
    targetDensityForMatrix_unitary_left, targetDensityForMatrix_mul_right]
  rfl

theorem transportChannel_apply (U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : QuantumChannel 2 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    (transportChannel U V Φ).map (outerProduct ψ) =
      U.val * Φ.map (outerProduct (V.valᴴ *ᵥ ψ)) * U.valᴴ := by
  simp only [transportChannel, Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.comp, LinearMap.comp_apply, unitaryChannel_apply,
    star_val, Matrix.conjTranspose_conjTranspose]
  congr 2
  apply congrArg Φ.map
  simpa only [conjBranch_apply, Matrix.conjTranspose_conjTranspose] using
    conjBranch_outerProduct V.valᴴ ψ

theorem pullbackChannel_apply (U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : QuantumChannel 2 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    (pullbackChannel U V Φ).map (outerProduct ψ) =
      U.valᴴ * Φ.map (outerProduct (V.val *ᵥ ψ)) * U.val := by
  simp only [pullbackChannel, Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.comp, LinearMap.comp_apply, unitaryChannel_apply,
    star_val, Matrix.conjTranspose_conjTranspose]
  congr 2
  apply congrArg Φ.map
  exact conjBranch_outerProduct V.val ψ

theorem error_transport (κ s : ℝ) (hs : 0 < s)
    (U V : Matrix.unitaryGroup (Fin 2) ℂ) (Φ : QuantumChannel 2 2)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    errorForMatrix ((s : ℂ) • (U.val * DeterministicQubitFamily.targetMatrix κ * V.valᴴ))
      (transportChannel U V Φ) ψ =
      DeterministicQubitFamily.approximationError κ Φ (V.valᴴ *ᵥ ψ) := by
  unfold errorForMatrix DeterministicQubitFamily.approximationError
  rw [transportChannel_apply, targetDensity_normal_form κ s hs,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hu : U.val.Isometry := by exact unitary_left_inverse U
  rw [Matrix.traceNorm_isometry_right (u := U.val) (by convert hu using 1),
    Matrix.traceNorm_isometry_left (u := U.val) (by convert hu using 1)]

theorem targetDensity_pullback (κ s : ℝ) (hs : 0 < s)
    (U V : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    U.valᴴ * targetDensityForMatrix
      ((s : ℂ) • (U.val * DeterministicQubitFamily.targetMatrix κ * V.valᴴ))
      (V.val *ᵥ ψ) * U.val = DeterministicQubitFamily.targetDensity κ ψ := by
  rw [targetDensity_normal_form κ s hs]
  have hv : V.valᴴ *ᵥ (V.val *ᵥ ψ) = ψ := by
    rw [Matrix.mulVec_mulVec, unitary_left_inverse, Matrix.one_mulVec]
  rw [hv]
  simp only [Matrix.mul_assoc, unitary_left_inverse, Matrix.mul_one]
  rw [← Matrix.mul_assoc, unitary_left_inverse, Matrix.one_mul]

theorem error_pullback (κ s : ℝ) (hs : 0 < s)
    (U V : Matrix.unitaryGroup (Fin 2) ℂ) (Φ : QuantumChannel 2 2)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    DeterministicQubitFamily.approximationError κ (pullbackChannel U V Φ) ψ =
      errorForMatrix ((s : ℂ) • (U.val * DeterministicQubitFamily.targetMatrix κ * V.valᴴ))
        Φ (V.val *ᵥ ψ) := by
  unfold errorForMatrix DeterministicQubitFamily.approximationError
  rw [pullbackChannel_apply]
  have he : U.valᴴ * Φ.map (outerProduct (V.val *ᵥ ψ)) * U.val -
        DeterministicQubitFamily.targetDensity κ ψ =
      U.valᴴ * (Φ.map (outerProduct (V.val *ᵥ ψ)) - targetDensityForMatrix
        ((s : ℂ) • (U.val * DeterministicQubitFamily.targetMatrix κ * V.valᴴ))
        (V.val *ᵥ ψ)) * U.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, targetDensity_pullback κ s hs]
  rw [he]
  have hu : U.valᴴ.Isometry := by
    change U.valᴴᴴ * U.valᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact unitary_right_inverse U
  have hr := Matrix.traceNorm_isometry_right (A := U.valᴴ *
    (Φ.map (outerProduct (V.val *ᵥ ψ)) - targetDensityForMatrix
      ((s : ℂ) • (U.val * DeterministicQubitFamily.targetMatrix κ * V.valᴴ))
      (V.val *ᵥ ψ))) (u := U.valᴴ) (by convert hu using 1)
  rw [Matrix.conjTranspose_conjTranspose] at hr
  rw [hr, Matrix.traceNorm_isometry_left (u := U.valᴴ) (by convert hu using 1)]

theorem normal_form_feasible_iff (M : Operator 2) (κ s : ℝ) (hκ : 1 ≤ κ) (hs : 0 < s)
    (U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (hM : M = (s : ℂ) • (U.val * DeterministicQubitFamily.targetMatrix κ * V.valᴴ))
    (δ : ℝ) :
    (∃ Φ : QuantumChannel 2 2,
      ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → errorForMatrix M Φ ψ ≤ δ) ↔
      DeterministicQubitFamily.sharpError κ ≤ δ := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    apply DeterministicQubitFamily.deterministic_family_error_lower_bound κ hκ
      (pullbackChannel U V Φ) δ
    intro ψ hψ
    rw [error_pullback κ s hs]
    rw [← hM]
    exact hΦ (V.val *ᵥ ψ) (unitary_normalized V hψ)
  · intro hδ
    refine ⟨transportChannel U V (DeterministicQubitFamily.channel κ hκ), ?_⟩
    intro ψ hψ
    rw [hM, error_transport κ s hs]
    exact (DeterministicQubitFamily.explicit_family_error_le κ hκ _
      (unitary_normalized (star V) hψ)).trans hδ

theorem normal_form_sharp_attainment (M : Operator 2) (κ s : ℝ) (hκ : 1 ≤ κ) (hs : 0 < s)
    (U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (hM : M = (s : ℂ) • (U.val * DeterministicQubitFamily.targetMatrix κ * V.valᴴ)) :
    ∃ Φ : QuantumChannel 2 2,
      (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
        errorForMatrix M Φ ψ ≤ DeterministicQubitFamily.sharpError κ) ∧
      (∃ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ ∧
        errorForMatrix M Φ ψ = DeterministicQubitFamily.sharpError κ) := by
  rcases DeterministicQubitFamily.explicit_family_optimal_error κ hκ with
    ⟨hub, ψ, hψ, heq⟩
  refine ⟨transportChannel U V (DeterministicQubitFamily.channel κ hκ), ?_, ?_⟩
  · intro χ hχ
    rw [hM, error_transport κ s hs]
    exact hub _ (unitary_normalized (star V) hχ)
  · refine ⟨V.val *ᵥ ψ, unitary_normalized V hψ, ?_⟩
    rw [hM, error_transport κ s hs, Matrix.mulVec_mulVec, unitary_left_inverse,
      Matrix.one_mulVec]
    exact heq

theorem matrix_optimal_approximation_of_scaled_diagonal
    (hnormal : MatrixScaledDiagonalSpecification) : MatrixOptimalApproximationSpecification := by
  constructor
  · intro M hM δ
    rcases hnormal M hM with ⟨hκ, s, U, V, hs, hform⟩
    exact normal_form_feasible_iff M (euclideanConditionNumber M) s hκ hs U V hform δ
  · intro M hM
    rcases hnormal M hM with ⟨hκ, s, U, V, hs, hform⟩
    exact normal_form_sharp_attainment M (euclideanConditionNumber M) s hκ hs U V hform

theorem matrix_optimal_approximation : MatrixOptimalApproximationSpecification :=
  matrix_optimal_approximation_of_scaled_diagonal matrix_scaled_diagonal_normal_form

theorem matrix_feasible_error : MatrixFeasibleErrorSpecification :=
  matrix_optimal_approximation.1

theorem matrix_sharp_attainment : MatrixSharpAttainmentSpecification :=
  matrix_optimal_approximation.2

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix
