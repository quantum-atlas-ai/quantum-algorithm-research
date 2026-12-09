module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedMultipliers

@[expose] public section

/-!
# Noncommutative word telescoping in the original Gibbs norm

The exact telescoping identity retains a prefix to the left of each
commutator and a suffix to its right. Their two operator-norm costs multiply.
In particular, bounds by M for both do give M squared, including when both
words lie in the same quantum block. No commutativity of the letters is used.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- The commutator expands over every letter of an arbitrary ordered word. -/
theorem list_prod_commutator_eq_sum (L : List (Operator D)) (Y : Operator D) :
    L.prod * Y - Y * L.prod =
      ∑ i ∈ Finset.range L.length,
        (L.take i).prod * (L[i]! * Y - Y * L[i]!) * (L.drop (i + 1)).prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.prod_cons, List.take_zero, List.prod_nil, one_mul,
        List.getElem!_cons_zero, List.drop_succ_cons, List.drop_zero, zero_add,
        List.take_succ_cons, List.getElem!_cons_succ, List.prod_cons]
      have hshift :
          (∑ i ∈ Finset.range L.length,
            (A * (L.take i).prod) * (L[i]! * Y - Y * L[i]!) *
              (L.drop (i + 1)).prod) =
            A * (L.prod * Y - Y * L.prod) := by
        rw [ih, Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.mul_assoc]
      rw [hshift]
      noncomm_ring

/-- The full dimension-free weighted word bound, with each actual prefix/suffix. -/
theorem kmsNorm_list_prod_commutator_le {ρ : Operator D} (hρ : ρ.PosDef)
    (L : List (Operator D)) (Y : Operator D) :
    kmsNorm ρ (L.prod * Y - Y * L.prod) ≤
      ∑ i ∈ Finset.range L.length,
        (‖sharp ρ (L.take i).prod‖ * ‖flat ρ (L.drop (i + 1)).prod‖) *
          kmsNorm ρ (L[i]! * Y - Y * L[i]!) := by
  rw [list_prod_commutator_eq_sum]
  refine (kmsNorm_sum_le_source ρ (Finset.range L.length) _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  exact kmsNorm_sandwiched_commutator_le hρ _ _ _ _

/-- Uniform bounds on both words give the square of their common multiplier cost. -/
theorem kmsNorm_list_prod_commutator_le_of_prefix_suffix_bound
    {ρ : Operator D} (hρ : ρ.PosDef) (L : List (Operator D)) (Y : Operator D)
    (M : ℝ) (hM : 0 ≤ M)
    (hleft : ∀ i < L.length, ‖sharp ρ (L.take i).prod‖ ≤ M)
    (hright : ∀ i < L.length, ‖flat ρ (L.drop (i + 1)).prod‖ ≤ M) :
    kmsNorm ρ (L.prod * Y - Y * L.prod) ≤
      M ^ 2 * ∑ i ∈ Finset.range L.length, kmsNorm ρ (L[i]! * Y - Y * L[i]!) := by
  refine (kmsNorm_list_prod_commutator_le hρ L Y).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hp : ‖sharp ρ (L.take i).prod‖ * ‖flat ρ (L.drop (i + 1)).prod‖ ≤ M ^ 2 := by
    simpa only [pow_two] using mul_le_mul (hleft i hi') (hright i hi')
      (norm_nonneg _) hM
  exact mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
