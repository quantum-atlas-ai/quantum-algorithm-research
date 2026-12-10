module

public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Each original position retains both of its subsystem components. -/
def tensorPairLift (z : Matrix I I ℂ × Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  z.1 ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ z.2

private def tensorLeftAlg : Matrix I I ℂ →ₐ[ℝ] Matrix (I × J) (I × J) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix J J ℂ)
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker A B _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]

private def tensorRightAlg : Matrix J J ℂ →ₐ[ℝ] Matrix (I × J) (I × J) ℂ where
  toFun B := (1 : Matrix I I ℂ) ⊗ₖ B
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ A B
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]

private def tensorPairLinear : (Matrix I I ℂ × Matrix J J ℂ) →ₗ[ℝ]
    Matrix (I × J) (I × J) ℂ :=
  (tensorLeftAlg (I := I) (J := J)).toLinearMap.comp (LinearMap.fst ℝ _ _) +
    (tensorRightAlg (I := I) (J := J)).toLinearMap.comp (LinearMap.snd ℝ _ _)

theorem tensorPairLift_smul (c : ℝ) (z : Matrix I I ℂ × Matrix J J ℂ) :
    tensorPairLift (c • z) = c • tensorPairLift z :=
  (tensorPairLinear (I := I) (J := J)).map_smul c z

/-- The two subsystem generators commute across the tensor partition. -/
theorem tensor_pair_exp (A : Matrix I I ℂ) (B : Matrix J J ℂ) (t : ℝ) :
    NormedSpace.exp (t • tensorPairLift (A,B)) =
      NormedSpace.exp (t • A) ⊗ₖ NormedSpace.exp (t • B) := by
  letI : NormedAlgebra ℚ (Matrix (I × J) (I × J) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hleft : NormedSpace.exp ((t • A) ⊗ₖ (1 : Matrix J J ℂ)) =
      NormedSpace.exp (t • A) ⊗ₖ (1 : Matrix J J ℂ) := by
    exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (tensorLeftAlg (I := I) (J := J))
      (tensorLeftAlg (I := I) (J := J)).toLinearMap.continuous_of_finiteDimensional
      (t • A) (by simp only [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).symm
  have hright : NormedSpace.exp ((1 : Matrix I I ℂ) ⊗ₖ (t • B)) =
      (1 : Matrix I I ℂ) ⊗ₖ NormedSpace.exp (t • B) := by
    exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (tensorRightAlg (I := I) (J := J))
      (tensorRightAlg (I := I) (J := J)).toLinearMap.continuous_of_finiteDimensional
      (t • B) (by simp only [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).symm
  have hc : Commute ((t • A) ⊗ₖ (1 : Matrix J J ℂ))
      ((1 : Matrix I I ℂ) ⊗ₖ (t • B)) := by
    change _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [mul_one, one_mul]
  change NormedSpace.exp (t • (A ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ B)) = _
  rw [smul_add, ← smul_kronecker t A (1 : Matrix J J ℂ),
    ← kronecker_smul t (1 : Matrix I I ℂ) B]
  rw [NormedSpace.exp_add_of_commute hc, hleft, hright, ← mul_kronecker_mul,
    mul_one, one_mul]

theorem tensor_pair_word (pairs : List (Matrix I I ℂ × Matrix J J ℂ)) (t : ℝ) :
    suzukiExponentialWord (pairs.map tensorPairLift) t =
      suzukiExponentialWord (pairs.map Prod.fst) t ⊗ₖ
        suzukiExponentialWord (pairs.map Prod.snd) t := by
  induction pairs with
  | nil => simp [suzukiExponentialWord]
  | cons z pairs ih =>
    rcases z with ⟨A,B⟩
    simp only [List.map_cons, suzukiExponentialWord, List.prod_cons] at ih ⊢
    rw [tensor_pair_exp, ih, ← mul_kronecker_mul]

private def pairedStages (pairs : List (Matrix I I ℂ × Matrix J J ℂ)) :
    ℕ → List (Matrix I I ℂ × Matrix J J ℂ)
  | 0 => pairs.map (fun z => (1/2 : ℝ) • z) ++
      pairs.reverse.map (fun z => (1/2 : ℝ) • z)
  | k+1 =>
    let xs := pairedStages pairs k
    let a := xs.map (fun z => recursiveSuzukiScale k • z)
    let b := xs.map (fun z => (1-4*recursiveSuzukiScale k) • z)
    a ++ a ++ b ++ a ++ a

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem pairedStages_map {K : Type} [Fintype K] [DecidableEq K]
    (f : (Matrix I I ℂ × Matrix J J ℂ) →ₗ[ℝ] Matrix K K ℂ)
    (pairs : List (Matrix I I ℂ × Matrix J J ℂ)) (k : ℕ) :
    (pairedStages pairs k).map f = recursiveSuzukiGenerators (pairs.map f) k := by
  induction k with
  | zero => simp only [pairedStages, recursiveSuzukiGenerators, List.map_append,
      List.map_map, List.map_reverse, Function.comp_def, map_smul]
  | succ k ih =>
    have hh := congrArg (fun xs : List (Matrix K K ℂ) =>
      xs.map (fun X => recursiveSuzukiScale k • X) ++
      xs.map (fun X => recursiveSuzukiScale k • X) ++
      xs.map (fun X => (1-4*recursiveSuzukiScale k) • X) ++
      xs.map (fun X => recursiveSuzukiScale k • X) ++
      xs.map (fun X => recursiveSuzukiScale k • X)) ih
    simpa only [pairedStages, recursiveSuzukiGenerators, List.map_append,
      List.map_map, Function.comp_def, map_smul] using! hh


/-- Actual recursive words factor without deleting any pair positions. -/
theorem tensor_pair_suzuki_word (pairs : List (Matrix I I ℂ × Matrix J J ℂ))
    (k : ℕ) (t : ℝ) :
    suzukiExponentialWord (recursiveSuzukiGenerators (pairs.map tensorPairLift) k) t =
      suzukiExponentialWord (recursiveSuzukiGenerators (pairs.map Prod.fst) k) t ⊗ₖ
        suzukiExponentialWord (recursiveSuzukiGenerators (pairs.map Prod.snd) k) t := by
  have hl := pairedStages_map (LinearMap.fst ℝ (Matrix I I ℂ) (Matrix J J ℂ)) pairs k
  have hr := pairedStages_map (LinearMap.snd ℝ (Matrix I I ℂ) (Matrix J J ℂ)) pairs k
  change (pairedStages pairs k).map Prod.fst =
    recursiveSuzukiGenerators (pairs.map Prod.fst) k at hl
  change (pairedStages pairs k).map Prod.snd =
    recursiveSuzukiGenerators (pairs.map Prod.snd) k at hr
  have h := pairedStages_map (tensorPairLinear (I := I) (J := J)) pairs k
  change (pairedStages pairs k).map tensorPairLift =
    recursiveSuzukiGenerators (pairs.map tensorPairLift) k at h
  simpa only [h, hl, hr] using! tensor_pair_word (pairedStages pairs k) t

private theorem tensor_pow (A : Matrix I I ℂ) (B : Matrix J J ℂ) (r : ℕ) :
    (A ⊗ₖ B)^r = (A^r) ⊗ₖ (B^r) := by
  induction r with
  | zero => simp only [pow_zero, one_kronecker_one]
  | succ r ih => rw [pow_succ, ih, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

/-- Exact execution products, including zero repetitions and empty indices. -/
theorem tensor_pair_suzuki_execution (pairs : List (Matrix I I ℂ × Matrix J J ℂ))
    (k r : ℕ) (t : ℝ) :
    (recursiveSuzukiWord (pairs.map tensorPairLift) k t r).prod =
      (recursiveSuzukiWord (pairs.map Prod.fst) k t r).prod ⊗ₖ
        (recursiveSuzukiWord (pairs.map Prod.snd) k t r).prod := by
  have hp {K : Type} [Fintype K] [DecidableEq K] (xs : List (Matrix K K ℂ)) :
      (recursiveSuzukiWord xs k t r).prod =
        suzukiExponentialWord (recursiveSuzukiGenerators xs k) (t/r)^r := by
    simp [recursiveSuzukiWord, List.prod_flatten, suzukiExponentialWord]
  rw [hp, hp, hp, tensor_pair_suzuki_word, tensor_pow]

omit [Fintype I] [Fintype J] in
theorem tensor_pair_sum (pairs : List (Matrix I I ℂ × Matrix J J ℂ)) :
    (pairs.map tensorPairLift).sum =
      tensorPairLift ((pairs.map Prod.fst).sum, (pairs.map Prod.snd).sum) := by
  induction pairs with
  | nil => simp [tensorPairLift]
  | cons z pairs ih =>
    simp only [List.map_cons, List.sum_cons, ih, tensorPairLift, add_kronecker,
      kronecker_add]
    abel

theorem tensor_pair_ideal (pairs : List (Matrix I I ℂ × Matrix J J ℂ)) (t : ℝ) :
    NormedSpace.exp (t • (pairs.map tensorPairLift).sum) =
      NormedSpace.exp (t • (pairs.map Prod.fst).sum) ⊗ₖ
        NormedSpace.exp (t • (pairs.map Prod.snd).sum) := by
  rw [tensor_pair_sum, tensor_pair_exp]

/-- The inverse ideal evolution and the same actual execution factor together. -/
theorem tensor_pair_relative_execution (pairs : List (Matrix I I ℂ × Matrix J J ℂ))
    (k r : ℕ) (t : ℝ) :
    NormedSpace.exp ((-t) • (pairs.map tensorPairLift).sum)*
        (recursiveSuzukiWord (pairs.map tensorPairLift) k t r).prod =
      (NormedSpace.exp ((-t) • (pairs.map Prod.fst).sum)*
        (recursiveSuzukiWord (pairs.map Prod.fst) k t r).prod) ⊗ₖ
      (NormedSpace.exp ((-t) • (pairs.map Prod.snd).sum)*
        (recursiveSuzukiWord (pairs.map Prod.snd) k t r).prod) := by
  rw [tensor_pair_ideal, tensor_pair_suzuki_execution, ← mul_kronecker_mul]

private theorem source_filter_zero_product {K M : Type} [Fintype K] [_decidableK : DecidableEq K]
    [Monoid M] (E : ℝ → Matrix K K ℂ → M) (hzero : ∀ a, E a 0 = 1)
    (xs : List (Matrix K K ℂ)) (a : ℝ) :
    (xs.map (E a)).prod =
      ((xs.filter (fun X => decide (X ≠ 0))).map (E a)).prod := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    by_cases hX : X = 0
    · subst X
      simpa only [List.map_cons, List.prod_cons, hzero, one_mul,
        List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        if_false] using! ih
    · simpa only [List.map_cons, List.prod_cons, List.filter_cons, hX, ne_eq,
        not_false_eq_true, decide_true, if_true] using! congrArg (E a X * ·) ih

private theorem filtered_stage_product {K M : Type} [Fintype K] [DecidableEq K]
    [Monoid M] (E : ℝ → Matrix K K ℂ → M) (hzero : ∀ a, E a 0 = 1)
    (hscale : ∀ a b X, E a (b • X) = E (a*b) X)
    (xs : List (Matrix K K ℂ)) (k : ℕ) (a : ℝ) :
    ((recursiveSuzukiGenerators xs k).map (E a)).prod =
      ((recursiveSuzukiGenerators (xs.filter (fun X => decide (X ≠ 0))) k).map (E a)).prod := by
  induction k generalizing a with
  | zero =>
    simp only [recursiveSuzukiGenerators, List.map_append, List.prod_append,
      List.map_map, Function.comp_def, hscale]
    rw [source_filter_zero_product E hzero xs,
      source_filter_zero_product E hzero xs.reverse]
    rw [List.filter_reverse]
  | succ k ih =>
    simp only [recursiveSuzukiGenerators, List.map_append, List.prod_append,
      List.map_map, Function.comp_def, hscale]
    simp only [ih]

omit [Fintype J] [DecidableEq J] in
/-- Zero generators may be removed from an analysis reference at arbitrary
source positions, while the original recursive execution stays unchanged. -/
theorem suzuki_word_filter_zero (xs : List (Matrix I I ℂ)) (k : ℕ) (t : ℝ) :
    suzukiExponentialWord (recursiveSuzukiGenerators xs k) t =
      suzukiExponentialWord
        (recursiveSuzukiGenerators (xs.filter (fun X => decide (X ≠ 0))) k) t := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact filtered_stage_product (fun (a : ℝ) (X : Matrix I I ℂ) => NormedSpace.exp (a • X))
    (by intro a; simp)
    (by
      intro a b X
      rw [smul_smul]) xs k t

omit [Fintype J] [DecidableEq J] in
theorem suzuki_execution_filter_zero (xs : List (Matrix I I ℂ)) (k r : ℕ) (t : ℝ) :
    (recursiveSuzukiWord xs k t r).prod =
      (recursiveSuzukiWord (xs.filter (fun X => decide (X ≠ 0))) k t r).prod := by
  have h := suzuki_word_filter_zero xs k (t/r)
  simpa only [recursiveSuzukiWord, List.prod_flatten, List.map_replicate,
    List.prod_replicate, suzukiExponentialWord] using! congrArg (fun A => A^r) h

#print axioms suzuki_word_filter_zero
#print axioms suzuki_execution_filter_zero
#print axioms tensorPairLift
#print axioms tensorPairLift_smul
#print axioms tensor_pair_exp
#print axioms tensor_pair_word
#print axioms tensor_pair_suzuki_word
#print axioms tensor_pair_suzuki_execution
#print axioms tensor_pair_sum
#print axioms tensor_pair_ideal
#print axioms tensor_pair_relative_execution
end TrotterNonquadraticResearch
