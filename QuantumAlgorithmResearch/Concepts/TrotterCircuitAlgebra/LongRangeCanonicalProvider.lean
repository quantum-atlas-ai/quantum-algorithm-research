module

public import Qatlib.Foundations.OperatorErrors.OperatorError
public import Qatlib.Concepts.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Foundations.OperatorErrors.OperatorError
/-! A finite-input local provider is queried at canonical positive time.
Negative time uses the literal adjoint word, and zero time forces an empty
identity word. Full operator error, rather than phase-quotiented error, is used. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def adjointLocalWord (word : List (Matrix I I ℂ)) : List (Matrix I I ℂ) :=
  word.reverse.map Matrix.conjTranspose

omit [Fintype I] [DecidableEq I] in
theorem adjointLocalWord_length (word : List (Matrix I I ℂ)) :
    (adjointLocalWord word).length = word.length := by
  simp only [adjointLocalWord,List.length_map,List.length_reverse]

omit [Fintype I] [DecidableEq I] in
theorem adjointLocalWord_involutive (word : List (Matrix I I ℂ)) :
    adjointLocalWord (adjointLocalWord word) = word := by
  simp only [adjointLocalWord,List.map_reverse,List.reverse_reverse,List.map_map,
    Function.comp_def,Matrix.conjTranspose_conjTranspose,List.map_id']

theorem adjointLocalWord_prod (word : List (Matrix I I ℂ)) :
    (adjointLocalWord word).prod = word.prodᴴ := by
  induction word with
  | nil => simp [adjointLocalWord]
  | cons U rest ih =>
    simp only [adjointLocalWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one,Matrix.conjTranspose_mul]
    exact congrArg (fun X => X*Uᴴ) ih

def canonicalLocalWord (positive : ℚ → List (Matrix I I ℂ)) (q : ℚ) :
    List (Matrix I I ℂ) :=
  if q = 0 then [] else if q < 0 then adjointLocalWord (positive |q|) else positive |q|

omit [Fintype I] [DecidableEq I] in
theorem canonicalLocalWord_zero (positive : ℚ → List (Matrix I I ℂ)) :
    canonicalLocalWord positive 0 = [] := by simp [canonicalLocalWord]

omit [Fintype I] [DecidableEq I] in
theorem canonicalLocalWord_neg (positive : ℚ → List (Matrix I I ℂ)) (q : ℚ) :
    canonicalLocalWord positive (-q) = adjointLocalWord (canonicalLocalWord positive q) := by
  by_cases hzero : q = 0
  · subst q
    simp [canonicalLocalWord,adjointLocalWord]
  · by_cases hneg : q < 0
    · have hnot : ¬ -q < 0 := by linarith
      simp [canonicalLocalWord,hzero,neg_ne_zero.mpr hzero,hneg,hnot,adjointLocalWord_involutive]
    · have hpos : 0 < q := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hzero)
      have hn : -q < 0 := by linarith
      simp [canonicalLocalWord,hzero,neg_ne_zero.mpr hzero,hneg,hn]

omit [Fintype I] [DecidableEq I] in
theorem canonicalLocalWord_length (positive : ℚ → List (Matrix I I ℂ)) (q : ℚ) :
    (canonicalLocalWord positive q).length = if q = 0 then 0 else (positive |q|).length := by
  unfold canonicalLocalWord
  split_ifs <;> simp only [List.length_nil,adjointLocalWord_length]

private theorem word_unitary (word : List (Matrix I I ℂ))
    (hword : ∀ U ∈ word, U ∈ Matrix.unitaryGroup I ℂ) : word.prod ∈ Matrix.unitaryGroup I ℂ := by
  induction word with
  | nil => exact Submonoid.one_mem _
  | cons U rest ih =>
    exact mul_mem (hword U (by simp)) (ih (fun X hX => hword X (by simp [hX])))

theorem canonicalLocalWord_unitary (positive : ℚ → List (Matrix I I ℂ))
    (hpositive : ∀ q, 0 < q → ∀ U ∈ positive q, U ∈ Matrix.unitaryGroup I ℂ) (q : ℚ) :
    (canonicalLocalWord positive q).prod ∈ Matrix.unitaryGroup I ℂ := by
  unfold canonicalLocalWord
  split_ifs with hzero hneg
  · exact Submonoid.one_mem _
  · rw [adjointLocalWord_prod]
    simpa only [Matrix.star_eq_conjTranspose] using!
      Unitary.star_mem (word_unitary _ (hpositive |q| (abs_pos.mpr hzero)))
  · exact word_unitary _ (hpositive |q| (abs_pos.mpr hzero))

private theorem exp_time_adjoint (K : Matrix I I ℂ) (hK : Kᴴ = -K) (s : ℝ) :
    (NormedSpace.exp (s • K))ᴴ = NormedSpace.exp ((-s) • K) := by
  rw [← Matrix.exp_conjTranspose]
  congr 1
  simp [Matrix.conjTranspose_smul,hK,smul_neg,neg_smul]

/-- Only the local positive-time accuracy contract is assumed. The dispatcher
proves the negative-time contract and exact zero identity itself. -/
theorem canonicalLocalWord_error (positive : ℚ → List (Matrix I I ℂ))
    (K : Matrix I I ℂ) (hK : Kᴴ = -K) (eta : ℝ) (heta : 0 ≤ eta)
    (hpositive : ∀ q : ℚ, 0 < q →
      ‖(positive q).prod-NormedSpace.exp ((q : ℝ) • K)‖ ≤ eta) (q : ℚ) :
    ‖(canonicalLocalWord positive q).prod-NormedSpace.exp ((q : ℝ) • K)‖ ≤ eta := by
  unfold canonicalLocalWord
  split_ifs with hzero hneg
  · subst q
    simpa only [List.prod_nil,Rat.cast_zero,zero_smul,NormedSpace.exp_zero,sub_self,norm_zero] using! heta
  · rw [adjointLocalWord_prod]
    have hexp : NormedSpace.exp ((q : ℝ) • K) =
        (NormedSpace.exp (((|q| : ℚ) : ℝ) • K))ᴴ := by
      rw [exp_time_adjoint K hK,abs_of_neg hneg,Rat.cast_neg,neg_neg]
    rw [hexp,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    exact hpositive |q| (abs_pos.mpr hzero)
  · simpa only [abs_of_nonneg (le_of_not_gt hneg)] using! hpositive q
      (lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hzero))

#print axioms adjointLocalWord
#print axioms adjointLocalWord_length
#print axioms adjointLocalWord_involutive
#print axioms adjointLocalWord_prod
#print axioms canonicalLocalWord
#print axioms canonicalLocalWord_zero
#print axioms canonicalLocalWord_neg
#print axioms canonicalLocalWord_length
#print axioms canonicalLocalWord_unitary
#print axioms canonicalLocalWord_error
end TrotterLongRangeResearch
