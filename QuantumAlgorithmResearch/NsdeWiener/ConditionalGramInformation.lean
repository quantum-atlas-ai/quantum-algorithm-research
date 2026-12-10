module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Quadratic bridge compensation and information

A finite diagonal of a projection has capacity one per spectral mode and
total capacity at most its rank. The threshold bound controls how much
quadratic variance these observations can explain. The mixed bridge
integral gives the signed coupling of the first and third observed modes.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- A nonnegative diagonal with entries at most one and total mass at most
the number of high-weight modes captures at most the weight of those modes.
The weights of the selected modes lie above a common nonnegative threshold. -/
public theorem quadratic_spectral_capture_le_selected
    {ι : Type*} [Fintype ι]
    (selected : Finset ι) (weight diagonal : ι → ℝ) (threshold : ℝ)
    (hThreshold : 0 ≤ threshold)
    (hSelected : ∀ i ∈ selected, threshold ≤ weight i)
    (hUnselected : ∀ i ∉ selected, weight i ≤ threshold)
    (hDiagonal : ∀ i, 0 ≤ diagonal i ∧ diagonal i ≤ 1)
    (hRank : ∑ i, diagonal i ≤ (selected.card : ℝ)) :
    (∑ i, weight i * diagonal i) ≤ ∑ i ∈ selected, weight i := by
  classical
  have hTerm (i : ι) :
      (weight i - threshold) * diagonal i ≤
        if i ∈ selected then weight i - threshold else 0 := by
    by_cases hi : i ∈ selected
    · rw [ite_eq_left hi]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hDiagonal i).2 (sub_nonneg.mpr (hSelected i hi))
    · rw [ite_eq_right hi]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hUnselected i hi)) (hDiagonal i).1
  calc
    _ = (∑ i, (weight i - threshold) * diagonal i) + threshold * (∑ i, diagonal i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (∑ i, if i ∈ selected then weight i - threshold else 0) +
        threshold * (selected.card : ℝ) :=
      add_le_add (Finset.sum_le_sum (fun i _ => hTerm i))
        (mul_le_mul_of_nonneg_left hRank hThreshold)
    _ = _ := by
      rw [Finset.sum_ite_mem_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring

/-- The centered increment response and the third Legendre primitive
have a negative mixed integral. This supplies the signed endpoint–odd
cross term of the conditional quadratic bridge compensation. -/
public theorem centered_increment_odd_primitive_integral :
    (∫ t in (0 : ℝ)..1, (t - 1 / 2) * (2 * t ^ 3 - 3 * t ^ 2 + t)) = -1 / 60 := by
  let f := fun t : ℝ => (t - 1 / 2) * (2 * t ^ 3 - 3 * t ^ 2 + t)
  let F := fun t : ℝ => (2 / 5) * t ^ 5 - t ^ 4 + (5 / 6) * t ^ 3 - (1 / 4) * t ^ 2
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hF (t : ℝ) : HasDerivAt F (f t) t := by
    dsimp only [F, f]
    have hDeriv := ((((hasDerivAt_pow 5 t).const_mul (2 / 5)).sub
      (hasDerivAt_pow 4 t)).add ((hasDerivAt_pow 3 t).const_mul (5 / 6))).sub
      ((hasDerivAt_pow 2 t).const_mul (1 / 4))
    exact hDeriv.congr_deriv (by ring)
  change (∫ t in (0 : ℝ)..1, f t) = -1 / 60
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hf.intervalIntegrable 0 1)]
  norm_num [F]

end QuantumAlgorithmResearch.NsdeWiener
