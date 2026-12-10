module

public import QuantumAlgorithmResearch.TrotterDissipation.Model
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Attaining the abstract success bound

The normalized target operator is a contraction and preserves every target ray.
Its uniform success lower bound depends only on the target condition number.
These statements concern a linear successful branch; they do not assert that an
arbitrary contraction has a supplied efficient circuit implementation.
-/

namespace QuantumAlgorithmResearch.TrotterDissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The norm of the canonical successful branch on an arbitrary input. -/
theorem optimalBranch_norm (M : E ≃L[ℂ] E) (x : E) :
    ‖optimalBranch M x‖ = ‖M.toContinuousLinearMap‖⁻¹ * ‖M x‖ := by
  change ‖(‖M.toContinuousLinearMap‖⁻¹ : ℂ) • M x‖ = _
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]

/-- The operator-norm rescaling makes the canonical branch contractive. -/
theorem optimalBranch_norm_le [Nontrivial E] (M : E ≃L[ℂ] E) (x : E) :
    ‖optimalBranch M x‖ ≤ ‖x‖ := by
  rw [optimalBranch_norm]
  calc
    ‖M.toContinuousLinearMap‖⁻¹ * ‖M x‖ ≤
        ‖M.toContinuousLinearMap‖⁻¹ *
          (‖M.toContinuousLinearMap‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (M.toContinuousLinearMap.le_opNorm x)
        (inv_nonneg.mpr (norm_nonneg _))
    _ = ‖x‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt M.norm_pos), one_mul]

/-- Invertibility supplies the matching lower norm estimate. -/
theorem optimalBranch_norm_ge [Nontrivial E] (M : E ≃L[ℂ] E) (x : E) :
    (conditionNumber M)⁻¹ * ‖x‖ ≤ ‖optimalBranch M x‖ := by
  have hx : ‖x‖ ≤ ‖M.symm.toContinuousLinearMap‖ * ‖M x‖ := by
    simpa using M.symm.toContinuousLinearMap.le_opNorm (M x)
  have hx' : ‖M.symm.toContinuousLinearMap‖⁻¹ * ‖x‖ ≤ ‖M x‖ := by
    calc
      ‖M.symm.toContinuousLinearMap‖⁻¹ * ‖x‖ ≤
          ‖M.symm.toContinuousLinearMap‖⁻¹ *
            (‖M.symm.toContinuousLinearMap‖ * ‖M x‖) :=
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖M x‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt M.norm_symm_pos), one_mul]
  rw [optimalBranch_norm, conditionNumber]
  calc
    (‖M.toContinuousLinearMap‖ * ‖M.symm.toContinuousLinearMap‖)⁻¹ * ‖x‖ =
        ‖M.toContinuousLinearMap‖⁻¹ *
          (‖M.symm.toContinuousLinearMap‖⁻¹ * ‖x‖) := by
      rw [mul_inv_rev]
      ring
    _ ≤ ‖M.toContinuousLinearMap‖⁻¹ * ‖M x‖ :=
      mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr (norm_nonneg _))

/-- The canonical branch attains the condition-number success bound in the
abstract contraction model, with exact ray correctness on every input. -/
theorem optimalBranch_attains [Nontrivial E] (M : E ≃L[ℂ] E) :
    PreservesTargetRays M (optimalBranch M) ∧
    TraceContractive (fun _ : Unit => optimalBranch M) ∧
    UniformSuccess (fun _ : Unit => optimalBranch M) ((conditionNumber M)⁻¹ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨(‖M.toContinuousLinearMap‖⁻¹ : ℂ), rfl⟩
  · intro x
    have h := (sq_le_sq₀ (norm_nonneg (optimalBranch M x)) (norm_nonneg x)).2
      (optimalBranch_norm_le M x)
    simpa [branchMass] using h
  · intro x
    have hc : 0 ≤ (conditionNumber M)⁻¹ * ‖x‖ :=
      mul_nonneg (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (norm_nonneg _)
    have h := (sq_le_sq₀ hc (norm_nonneg (optimalBranch M x))).2
      (optimalBranch_norm_ge M x)
    simpa [branchMass, mul_pow] using h

/-- A positive common attenuation cancels from the canonical success operator,
including the zero operator and the trivial ambient space. -/
theorem optimalBranch_positive_scale (T : E →L[ℂ] E) (s : ℝ) (hs : 0 < s) :
    (‖(s : ℂ) • T‖⁻¹ : ℂ) • ((s : ℂ) • T) =
      (‖T‖⁻¹ : ℂ) • T := by
  have hsC : (s : ℂ) ≠ 0 := by
    simpa using (ne_of_gt hs)
  have hcoeff : ((s * ‖T‖ : ℝ) : ℂ)⁻¹ * (s : ℂ) = (‖T‖ : ℂ)⁻¹ := by
    rw [Complex.ofReal_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hsC, mul_one]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, smul_smul, hcoeff]

end QuantumAlgorithmResearch.TrotterDissipation
