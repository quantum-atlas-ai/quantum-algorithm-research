module

public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!

# Stable correction of primitive samples
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFCarrierInverse

/-- An approximate linear right inverse with residual norm below one
gives an exact right inverse with a quantitative operator norm bound. -/
theorem exact_right_inverse_of_near_identity
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (A : E →L[𝕜] F) (B : F →L[𝕜] E) (M θ : ℝ)
    (hB : ‖B‖ ≤ M) (hθ : θ < 1)
    (hnear : ‖ContinuousLinearMap.id 𝕜 F - A.comp B‖ ≤ θ) :
    ∃ R : F →L[𝕜] E, A.comp R = ContinuousLinearMap.id 𝕜 F ∧
      ‖R‖ ≤ M / (1 - θ) := by
  let e : F →L[𝕜] F := 1 - A.comp B
  have he : ‖e‖ ≤ θ := hnear
  let u : (F →L[𝕜] F)ˣ := Units.oneSub e (he.trans_lt hθ)
  let v : F →L[𝕜] F := ↑u⁻¹
  have hvalue : (↑u : F →L[𝕜] F) = A.comp B := by
    change 1 - (1 - A.comp B) = A.comp B
    exact sub_sub_self _ _
  have huv : (↑u : F →L[𝕜] F) * v = 1 := Units.mul_inv u
  have hcorr : v = 1 + e * v := by
    change (1 - e) * v = 1 at huv
    rw [sub_mul, one_mul] at huv
    simpa only [sub_add_cancel] using congrArg (fun w => w + e * v) huv
  have hv : ‖v‖ ≤ 1 + θ * ‖v‖ := calc
    ‖v‖ = ‖(1 : F →L[𝕜] F) + e * v‖ := congrArg norm hcorr
    _ ≤ ‖(1 : F →L[𝕜] F)‖ + ‖e * v‖ := norm_add_le _ _
    _ ≤ 1 + θ * ‖v‖ := add_le_add ContinuousLinearMap.norm_id_le
      ((norm_mul_le e v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg v)))
  have hv_bound : ‖v‖ ≤ 1 / (1 - θ) := by
    apply (le_div_iff₀ (sub_pos.mpr hθ)).2
    calc
      ‖v‖ * (1 - θ) = ‖v‖ - θ * ‖v‖ := by ring
      _ ≤ 1 := by linarith only [hv]
  refine ⟨B.comp v, ?_, ?_⟩
  · change (A.comp B) * v = 1
    rw [← hvalue]
    exact huv
  · calc
      ‖B.comp v‖ ≤ ‖B‖ * ‖v‖ := ContinuousLinearMap.opNorm_comp_le B v
      _ ≤ M * (1 / (1 - θ)) :=
        mul_le_mul hB hv_bound (norm_nonneg v) ((norm_nonneg B).trans hB)
      _ = M / (1 - θ) := by rw [mul_one_div]

/-- Errors in the sampled primitive map propagate through an ideal
right inverse with a loss equal to the product of the two norms. -/
theorem exact_right_inverse_of_sample_perturbation
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (A A₀ : E →L[𝕜] F) (B : F →L[𝕜] E) (M η : ℝ)
    (hB : ‖B‖ ≤ M) (hη : 0 ≤ η) (hsmall : η * M < 1)
    (h₀ : A₀.comp B = ContinuousLinearMap.id 𝕜 F) (hA : ‖A₀ - A‖ ≤ η) :
    ∃ R : F →L[𝕜] E, A.comp R = ContinuousLinearMap.id 𝕜 F ∧
      ‖R‖ ≤ M / (1 - η * M) := by
  apply exact_right_inverse_of_near_identity A B M (η * M) hB hsmall
  rw [← h₀, ← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le (A₀ - A) B).trans
    (mul_le_mul hA hB (norm_nonneg B) hη)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFCarrierInverse
