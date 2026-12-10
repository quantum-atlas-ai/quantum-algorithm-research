module

public import QuantumAlgorithmResearch.TrotterDissipation.RayRigidity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.TrotterDissipation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A homogeneous squared bound controls the operator norm without assuming an extremizer. -/
theorem weighted_opNorm_sq_le (T : E →L[ℂ] E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, a * ‖T x‖ ^ 2 ≤ b * ‖x‖ ^ 2) :
    a * ‖T‖ ^ 2 ≤ b := by
  by_cases ha0 : a = 0
  · simpa [ha0] using hb
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hdiv : 0 ≤ b / a := div_nonneg hb ha
  have hroot : (Real.sqrt (b / a)) ^ 2 = b / a := Real.sq_sqrt hdiv
  have hn : ‖T‖ ≤ Real.sqrt (b / a) := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    have hx : ‖T x‖ ^ 2 ≤ (b / a) * ‖x‖ ^ 2 := by
      have hx := (le_div_iff₀ ha').2 (show ‖T x‖ ^ 2 * a ≤ b * ‖x‖ ^ 2 by
        simpa [mul_comm] using h x)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hx
    have hs : (Real.sqrt (b / a) * ‖x‖) ^ 2 = (b / a) * ‖x‖ ^ 2 := by
      rw [mul_pow, hroot]
    nlinarith [norm_nonneg (T x), mul_nonneg (Real.sqrt_nonneg (b / a)) (norm_nonneg x)]
  have hn2 : ‖T‖ ^ 2 ≤ b / a := by nlinarith [norm_nonneg T, Real.sqrt_nonneg (b / a)]
  have hf := (le_div_iff₀ ha').mp hn2
  nlinarith


/-- An invertible nonzero-space target has condition number at least one. -/
theorem conditionNumber_ge_one [Nontrivial E] (M : E ≃L[ℂ] E) :
    1 ≤ conditionNumber M := by
  have h := M.toContinuousLinearMap.opNorm_comp_le M.symm.toContinuousLinearMap
  simpa [ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.norm_id,
    conditionNumber] using h

/-- Every exact successful family has worst-input success at most inverse condition squared.
This is a fixed one-input operation bound, not a state-preparation query lower bound. -/
theorem exact_success_le_conditionNumber [Nontrivial E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) (p : ℝ)
    (hK : ∀ j, PreservesTargetRays M (K j)) (htrace : TraceContractive K)
    (hsuccess : UniformSuccess K p) : p ≤ (conditionNumber M)⁻¹ ^ 2 := by
  by_cases hp : p ≤ 0
  · exact hp.trans (sq_nonneg _)
  have hp' : 0 < p := lt_of_not_ge hp
  obtain ⟨w, hw, hmass⟩ := branchMass_eq_weighted_target M K hK
  have hM : w * ‖M.toContinuousLinearMap‖ ^ 2 ≤ 1 := by
    apply weighted_opNorm_sq_le _ hw (by norm_num)
    intro x
    simpa only [one_mul, ContinuousLinearEquiv.coe_coe, ← hmass x] using htrace x
  have hI : p * ‖M.symm.toContinuousLinearMap‖ ^ 2 ≤ w := by
    apply weighted_opNorm_sq_le _ hp'.le hw
    intro y
    have hy := hsuccess (M.symm y)
    rw [hmass, M.apply_symm_apply] at hy
    exact hy
  have hκ : 0 < conditionNumber M := lt_of_lt_of_le zero_lt_one (conditionNumber_ge_one M)
  have htotal : p * conditionNumber M ^ 2 ≤ 1 := by
    calc
      p * conditionNumber M ^ 2 =
          (p * ‖M.symm.toContinuousLinearMap‖ ^ 2) * ‖M.toContinuousLinearMap‖ ^ 2 := by
            simp only [conditionNumber]; ring
      _ ≤ w * ‖M.toContinuousLinearMap‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hI (sq_nonneg _)
      _ ≤ 1 := hM
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hκ)).2 htotal
  simpa only [one_div, inv_pow] using hdiv

end QuantumAlgorithmResearch.TrotterDissipation
