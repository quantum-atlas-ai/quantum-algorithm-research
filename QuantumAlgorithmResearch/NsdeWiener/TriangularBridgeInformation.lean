module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Hidden directions for a grid with Brownian bridge areas

The first two observations correspond to affine deterministic kernels on
each cell. The quadratic Legendre mode annihilates both kernels, while its
primitive has strictly positive energy. A diagonal bound then converts
the response in independent cell directions into a finite second-moment
lower bound.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

private theorem integral_unit_of_antiderivative {f F : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ x, HasDerivAt F (f x) x) :
    (∫ x in (0 : ℝ)..1, f x) = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)

/-- The quadratic Legendre direction is orthogonal to both endpoint and
area kernels. Its unit-cell energy and the energy of its primitive are exact. -/
public theorem hidden_bridge_legendre_integrals :
    (∫ x in (0 : ℝ)..1, 6 * x ^ 2 - 6 * x + 1) = 0 ∧
    (∫ x in (0 : ℝ)..1, (1 / 2 - x) * (6 * x ^ 2 - 6 * x + 1)) = 0 ∧
    (∫ x in (0 : ℝ)..1, (6 * x ^ 2 - 6 * x + 1) ^ 2) = 1 / 5 ∧
    (∫ x in (0 : ℝ)..1, (2 * x ^ 3 - 3 * x ^ 2 + x) ^ 2) = 1 / 210 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := integral_unit_of_antiderivative
      (f := fun x => 6 * x ^ 2 - 6 * x + 1)
      (F := fun x => 2 * x ^ 3 - 3 * x ^ 2 + x) (by fun_prop) (fun x => by
        have hDeriv := (((hasDerivAt_pow 3 x).const_mul 2).sub
          ((hasDerivAt_pow 2 x).const_mul 3)).add (hasDerivAt_id' x)
        exact hDeriv.congr_deriv (by ring))
    norm_num at h ⊢
    exact h
  · have h := integral_unit_of_antiderivative
      (f := fun x => (1 / 2 - x) * (6 * x ^ 2 - 6 * x + 1))
      (F := fun x => -(3 / 2) * x ^ 4 + 3 * x ^ 3 - 2 * x ^ 2 + (1 / 2) * x)
      (by fun_prop) (fun x => by
        have hDeriv := ((((hasDerivAt_pow 4 x).const_mul (-(3 / 2))).add
          ((hasDerivAt_pow 3 x).const_mul 3)).sub
          ((hasDerivAt_pow 2 x).const_mul 2)).add
          ((hasDerivAt_id' x).const_mul (1 / 2))
        exact hDeriv.congr_deriv (by ring))
    norm_num at h ⊢
    exact h
  · have h := integral_unit_of_antiderivative
      (f := fun x => (6 * x ^ 2 - 6 * x + 1) ^ 2)
      (F := fun x => (36 / 5) * x ^ 5 - 18 * x ^ 4 + 16 * x ^ 3 - 6 * x ^ 2 + x)
      (by fun_prop) (fun x => by
        have hDeriv := (((((hasDerivAt_pow 5 x).const_mul (36 / 5)).sub
          ((hasDerivAt_pow 4 x).const_mul 18)).add
          ((hasDerivAt_pow 3 x).const_mul 16)).sub
          ((hasDerivAt_pow 2 x).const_mul 6)).add (hasDerivAt_id' x)
        exact hDeriv.congr_deriv (by ring))
    norm_num at h ⊢
    exact h
  · have h := integral_unit_of_antiderivative
      (f := fun x => (2 * x ^ 3 - 3 * x ^ 2 + x) ^ 2)
      (F := fun x => (4 / 7) * x ^ 7 - 2 * x ^ 6 + (13 / 5) * x ^ 5 -
        (3 / 2) * x ^ 4 + (1 / 3) * x ^ 3)
      (by fun_prop) (fun x => by
        have hDeriv := (((((hasDerivAt_pow 7 x).const_mul (4 / 7)).sub
          ((hasDerivAt_pow 6 x).const_mul 2)).add
          ((hasDerivAt_pow 5 x).const_mul (13 / 5))).sub
          ((hasDerivAt_pow 4 x).const_mul (3 / 2))).add
          ((hasDerivAt_pow 3 x).const_mul (1 / 3))
        exact hDeriv.congr_deriv (by ring))
    norm_num at h ⊢
    exact h

/-- A uniform lower bound on the response in every hidden cell direction
bounds twice the squared Frobenius norm of the quadratic coefficient. -/
public theorem twice_frobenius_sq_ge_diagonal_cells {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (q : ℝ) (hq : 0 ≤ q) (hdiag : ∀ i, q ≤ |A i i|) :
    2 * (Fintype.card ι : ℝ) * q ^ 2 ≤ 2 * ∑ i, ∑ j, A i j ^ 2 := by
  have hrow (i : ι) : q ^ 2 ≤ ∑ j, A i j ^ 2 := by
    calc
      _ ≤ |A i i| ^ 2 := pow_le_pow_left₀ hq (hdiag i) 2
      _ = A i i ^ 2 := sq_abs _
      _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : ι) _ => hrow i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  calc
    _ = 2 * ((Fintype.card ι : ℝ) * q ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

end QuantumAlgorithmResearch.NsdeWiener
