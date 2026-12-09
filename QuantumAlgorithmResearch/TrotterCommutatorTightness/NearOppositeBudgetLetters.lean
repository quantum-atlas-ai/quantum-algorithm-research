import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositePolynomialSource
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeConsumer
import QuantumAlgorithmResearch.TrotterCommutatorTightness.OrderedBudgetConstants
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingOrderedRaw
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Actual signed source letters and the epsilon-sensitive innermost bracket.
The coefficient mass remains the original finite polynomial support sum. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.LieStrang

theorem polynomialMass_affine (A B : LocalMatrix) :
    polynomialMass (Polynomial.C A+Polynomial.monomial 1 B)=‖A‖+‖B‖ := by
  have hs : (Polynomial.C A+Polynomial.monomial 1 B).support ⊆ ({0,1} : Finset ℕ) := by
    apply Polynomial.support_add.trans
    apply Finset.union_subset
    · exact (Polynomial.support_C_subset A).trans (by simp)
    · exact (Polynomial.support_monomial' 1 B).trans (by simp)
  unfold polynomialMass
  rw [Polynomial.sum_eq_of_subset (fun _ a => ‖a‖) (by simp) hs]
  simp

def budgetBase : Bool → Polynomial LocalMatrix
  | false => polynomialA
  | true => polynomialB

theorem budgetBase_mass (b : Bool) : polynomialMass (budgetBase b)=1 := by
  have hX : ‖axisX‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.2
  have hY : ‖axisY‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.1
  cases b <;> simp only [budgetBase,polynomialA,polynomialB,polynomialMass_affine,
    norm_smul,Real.norm_eq_abs,hX,hY] <;> norm_num

def IsBudgetLetter (p : Polynomial LocalMatrix) : Prop :=
  ∃ (a : ℝ) (b : Bool),p=a • budgetBase b

theorem isBudgetLetter_smul (p : Polynomial LocalMatrix) (hp : IsBudgetLetter p) (a : ℝ) :
    IsBudgetLetter (a • p) := by
  obtain ⟨c,b,rfl⟩ := hp
  exact ⟨a*c,b,(mul_smul _ _ _).symm⟩

theorem polynomialSuzuki_budgetLetters (k : ℕ) :
    ∀ p ∈ polynomialSuzuki [polynomialA,polynomialB] k,IsBudgetLetter p := by
  have hA : IsBudgetLetter polynomialA := ⟨1,false,by simp [budgetBase]⟩
  have hB : IsBudgetLetter polynomialB := ⟨1,true,by simp [budgetBase]⟩
  induction k with
  | zero =>
    intro p hp
    simp only [polynomialSuzuki,List.map_cons,List.map_nil,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append,
      List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact isBudgetLetter_smul _ hA _
    · exact isBudgetLetter_smul _ hB _
    · exact isBudgetLetter_smul _ hB _
    · exact isBudgetLetter_smul _ hA _
  | succ k ih =>
    intro p hp
    have hmap (a : ℝ) (p : Polynomial LocalMatrix)
        (hp : p ∈ (polynomialSuzuki [polynomialA,polynomialB] k).map (fun q => a • q)) :
        IsBudgetLetter p := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact isBudgetLetter_smul q (ih q hq) a
    simp only [polynomialSuzuki,List.mem_append,or_assoc] at hp
    rcases hp with hp1 | hp2 | hp3 | hp4 | hp5
    · exact hmap _ p hp1
    · exact hmap _ p hp2
    · exact hmap _ p hp3
    · exact hmap _ p hp4
    · exact hmap _ p hp5

theorem budgetBase_comm_bound (b c : Bool) (ε : ℝ) :
    ‖pfComm (polynomialEval ε (budgetBase b)) (polynomialEval ε (budgetBase c))‖ ≤ |ε| := by
  have hc : ‖pfComm (nearA ε) (nearB ε)‖ ≤ |ε| := by
    change ‖nearA ε*nearB ε-nearB ε*nearA ε‖ ≤ _
    rw [near_commutator,norm_smul,Real.norm_eq_abs]
    have hn : ‖axisX*axisY‖ ≤ 1 := by
      have hX : ‖axisX‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.2
      have hY : ‖axisY‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.1
      exact (norm_mul_le _ _).trans_eq
        (by rw [hX,hY]; norm_num)
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg ε)).trans_eq (mul_one _)
  cases b <;> cases c <;> simp only [budgetBase,polynomialA_eval,polynomialB_eval]
  · simp only [pfComm,sub_self,norm_zero]; exact abs_nonneg ε
  · exact hc
  · simpa only [pfComm,norm_sub_rev] using hc
  · simp only [pfComm,sub_self,norm_zero]; exact abs_nonneg ε

theorem budgetLetter_comm_bound (p q : Polynomial LocalMatrix)
    (hp : IsBudgetLetter p) (hq : IsBudgetLetter q) (ε : ℝ) :
    ‖pfComm (polynomialEval ε p) (polynomialEval ε q)‖ ≤
      |ε| * polynomialMass p * polynomialMass q := by
  obtain ⟨a,b,rfl⟩ := hp
  obtain ⟨c,d,rfl⟩ := hq
  have he (X Y : LocalMatrix) : pfComm (a • X) (c • Y)=(a*c) • pfComm X Y := by
    simp only [pfComm,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub]
    module
  rw [map_smul,map_smul,he,norm_smul,Real.norm_eq_abs,abs_mul,
    polynomialMass_smul,polynomialMass_smul,budgetBase_mass,budgetBase_mass]
  have h := mul_le_mul_of_nonneg_left (budgetBase_comm_bound b d ε)
    (mul_nonneg (abs_nonneg a) (abs_nonneg c))
  nlinarith only [h]

theorem budgetPolynomial_eval_norm (p : Polynomial LocalMatrix) (ε : ℝ) (hε : |ε| ≤ 1) :
    ‖polynomialEval ε p‖ ≤ polynomialMass p := by
  simpa only [pow_zero,one_mul] using
    polynomialEval_order_bound p 0 ε hε (by intro n hn; omega)

#print axioms polynomialMass_affine
#print axioms budgetBase_mass
#print axioms polynomialSuzuki_budgetLetters
#print axioms budgetBase_comm_bound
#print axioms budgetLetter_comm_bound
end TrotterNearOppositeResearch
