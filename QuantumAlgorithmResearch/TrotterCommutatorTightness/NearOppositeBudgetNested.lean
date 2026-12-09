import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeBudgetLetters
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Raw nested-commutator tuples retain every stage position, with a single
epsilon factor paid at the innermost bracket and 2 per remaining adjoint. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.LieStrang

def budgetMassProduct (ps : List (Polynomial LocalMatrix)) : ℝ :=
  (ps.map polynomialMass).prod

theorem budgetMassProduct_nonneg (ps : List (Polynomial LocalMatrix)) :
    0 ≤ budgetMassProduct ps := by
  unfold budgetMassProduct
  exact List.prod_nonneg (by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact polynomialMass_nonneg p)

theorem budget_fold_bound (ps : List (Polynomial LocalMatrix)) (B : LocalMatrix)
    (ε : ℝ) (hε : |ε| ≤ 1) :
    ‖(ps.map (polynomialEval ε)).foldl (fun D A => pfComm A D) B‖ ≤
      (2 : ℝ)^ps.length * budgetMassProduct ps * ‖B‖ := by
  induction ps generalizing B with
  | nil => simp [budgetMassProduct]
  | cons p ps ih =>
    simp only [List.map_cons,List.foldl_cons]
    have hc : ‖pfComm (polynomialEval ε p) B‖ ≤ 2*polynomialMass p*‖B‖ :=
      (TrotterBudgetConstantsResearch.comm_norm_le _ _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (budgetPolynomial_eval_norm p ε hε) (by norm_num))
          (norm_nonneg B))
    calc
      _ ≤ (2 : ℝ)^ps.length * budgetMassProduct ps * ‖pfComm (polynomialEval ε p) B‖ := ih _
      _ ≤ (2 : ℝ)^ps.length * budgetMassProduct ps * (2*polynomialMass p*‖B‖) :=
        mul_le_mul_of_nonneg_left hc
          (mul_nonneg (by positivity) (budgetMassProduct_nonneg ps))
      _ = _ := by simp only [List.length_cons,budgetMassProduct,List.map_cons,List.prod_cons,pow_succ]; ring

theorem budget_nested_pair_bound (p q : Polynomial LocalMatrix)
    (ps : List (Polynomial LocalMatrix)) (hp : IsBudgetLetter p) (hq : IsBudgetLetter q)
    (ε : ℝ) (hε : |ε| ≤ 1) :
    ‖pfNestedCommList ((p::q::ps).map (polynomialEval ε))‖ ≤
      |ε| * (2 : ℝ)^ps.length * budgetMassProduct (p::q::ps) := by
  simp only [List.map_cons,pfNestedCommList,List.foldl_cons]
  calc
    _ ≤ (2 : ℝ)^ps.length * budgetMassProduct ps *
        ‖pfComm (polynomialEval ε q) (polynomialEval ε p)‖ := budget_fold_bound ps _ ε hε
    _ ≤ (2 : ℝ)^ps.length * budgetMassProduct ps *
        (|ε| * polynomialMass q * polynomialMass p) :=
      mul_le_mul_of_nonneg_left (budgetLetter_comm_bound q p hq hp ε)
        (mul_nonneg (by positivity) (budgetMassProduct_nonneg ps))
    _ = _ := by simp only [budgetMassProduct,List.map_cons,List.prod_cons]; ring

theorem budget_nested_length_bound (ps : List (Polynomial LocalMatrix))
    (hp : ∀ p ∈ ps,IsBudgetLetter p) (m : ℕ) (hm : ps.length=m+2)
    (ε : ℝ) (hε : |ε| ≤ 1) :
    ‖pfNestedCommList (ps.map (polynomialEval ε))‖ ≤
      |ε| * (2 : ℝ)^m * budgetMassProduct ps := by
  cases ps with
  | nil => simp at hm
  | cons p ps =>
    cases ps with
    | nil => simp at hm
    | cons q ps =>
      have hlen : ps.length=m := by simp only [List.length_cons] at hm; omega
      simpa only [hlen] using budget_nested_pair_bound p q ps
        (hp p (by simp)) (hp q (by simp)) ε hε

theorem budget_raw_tuple_bound (ps : List (Polynomial LocalMatrix))
    (hp : ∀ p ∈ ps,IsBudgetLetter p) (m : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    pfCommAlphaSelf (ps.map (polynomialEval ε)) (m+2) ≤
      |ε| * (2 : ℝ)^m * polynomialListMass ps^(m+2) := by
  have hid : pfCommAlphaSelf (ps.map (polynomialEval ε)) (m+2) =
      ∑ idx : Fin (m+2) → Fin ps.length,
        ‖pfNestedCommList ((List.ofFn (fun i => ps.get (idx i))).map (polynomialEval ε))‖ := by
    let e : Fin (ps.map (polynomialEval ε)).length ≃ Fin ps.length := finCongr (by simp)
    let E : (Fin (m+2) → Fin ps.length) ≃
        (Fin (m+2) → Fin (ps.map (polynomialEval ε)).length) :=
      Equiv.arrowCongr (Equiv.refl _) e.symm
    unfold pfCommAlphaSelf
    rw [← Equiv.sum_comp E]
    apply Finset.sum_congr rfl
    intro idx _
    apply congrArg (fun xs : List LocalMatrix => ‖pfNestedCommList xs‖)
    unfold pfChosenList
    rw [← List.ofFn_eq_map,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [Function.comp_def,E,e,Equiv.arrowCongr]
  rw [hid]
  calc
    _ ≤ ∑ idx : Fin (m+2) → Fin ps.length,
        |ε| * (2 : ℝ)^m * budgetMassProduct (List.ofFn (fun i => ps.get (idx i))) := by
      apply Finset.sum_le_sum
      intro idx _
      apply budget_nested_length_bound _ _ m (by simp) ε hε
      intro p hmem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
      exact hp _ (List.get_mem ps _)
    _ = |ε| * (2 : ℝ)^m *
        ∑ idx : Fin (m+2) → Fin ps.length,∏ i,polynomialMass (ps.get (idx i)) := by
      simp only [budgetMassProduct,List.map_ofFn,List.prod_ofFn,Function.comp_def,Finset.mul_sum]
    _ = _ := by
      rw [← Fintype.sum_pow (fun j : Fin ps.length => polynomialMass (ps.get j)) (m+2)]
      congr 2
      rw [← List.sum_ofFn]
      change (List.ofFn (polynomialMass ∘ ps.get)).sum = _
      rw [← List.map_ofFn,List.ofFn_get]
      rfl

#print axioms budget_fold_bound
#print axioms budget_nested_pair_bound
#print axioms budget_nested_length_bound
#print axioms budget_raw_tuple_bound
end TrotterNearOppositeResearch
