import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeMCX
import QuantumAlgorithmResearch.CouplingWarmStart.ComparatorFactory
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators
set_option autoImplicit false

/-! Independent same-word consumers. h=0 is a mathematical extension: Python
factory_word requires h>=1. These statements do not identify measured native
branches with source selection, nor compile the shared-prefix comparator. -/
namespace IndependentNativeGoodFlagAudit

theorem h1_literal_native_word : factoryGoodFlagWord 1 =
    [.x 1, .h 3, .cx 1 3, .tdg 3, .cx 2 3, .t 3,
     .cx 1 3, .tdg 3, .cx 2 3, .t 1, .t 3,
     .h 3, .cx 2 1, .t 2, .tdg 1, .cx 2 1, .x 1] := by with_unfolding_all rfl

theorem h2_literal_native_blocks : factoryGoodFlagWord 2 =
    [.x 1,.x 2] ++
    [.h 5,.cx 1 5,.tdg 5,.cx 3 5,.t 5,.cx 1 5,.tdg 5,.cx 3 5,
      .t 1,.t 5,.h 5,.cx 3 1,.t 3,.tdg 1,.cx 3 1] ++
    [.h 4,.cx 2 4,.tdg 4,.cx 5 4,.t 4,.cx 2 4,.tdg 4,.cx 5 4,
      .t 2,.t 4,.h 4,.cx 5 2,.t 5,.tdg 2,.cx 5 2] ++
    [.h 5,.cx 1 5,.tdg 5,.cx 3 5,.t 5,.cx 1 5,.tdg 5,.cx 3 5,
      .t 1,.t 5,.h 5,.cx 3 1,.t 3,.tdg 1,.cx 3 1] ++ [.x 2,.x 1] := by with_unfolding_all rfl

theorem h0_mathematical_extension :
    factoryNativeWidth 0=3 ∧ factoryGoodFlagWord 0=[.cx 1 2] := by
  constructor <;> with_unfolding_all rfl

theorem exact_width_and_paid_cost (h : ℕ) (hh : 1≤h) :
    factoryNativeWidth h=2*h+2 ∧
    finiteWordLegal (factoryNativeWidth h) (factoryGoodFlagWord h)=true ∧
    QueryCount (finiteCodeCircuit (factoryNativeWidth h) (factoryGoodFlagWord h))=0 ∧
    GateCount (finiteCodeCircuit (factoryNativeWidth h) (factoryGoodFlagWord h))=32*h-15 := by
  exact ⟨factoryNativeWidth_eq h hh,factoryGoodFlagWord_legal h,factoryGoodFlagWord_counts h hh⟩

/-- With x=0,f=1 and g initially true, the actual word clears g. It would
therefore be incorrect to assert that every output g equals the event. -/
theorem initial_good_true_complements :
    Run (1 : Matrix (Reg (factoryNativeWidth 1)) (Reg (factoryNativeWidth 1)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth 1) (factoryGoodFlagWord 1))
      (Qatlib.Foundations.PureStateMath.Ket (factoryNativeCleanInput 1 ![false,false,true,true])) =
      Qatlib.Foundations.PureStateMath.Ket (factoryNativeCleanInput 1 ![false,false,true,false]) := by
  have he : factoryGoodBaseCopy 1 ![false,false,true,true] = ![false,false,true,false] := by
    funext i
    fin_cases i <;> with_unfolding_all rfl
  rw [factoryGoodFlagWord_clean_basis, he]

theorem initial_good_false_copies :
    Run (1 : Matrix (Reg (factoryNativeWidth 1)) (Reg (factoryNativeWidth 1)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth 1) (factoryGoodFlagWord 1))
      (Qatlib.Foundations.PureStateMath.Ket (factoryNativeCleanInput 1 ![false,false,true,false])) =
      Qatlib.Foundations.PureStateMath.Ket (factoryNativeCleanInput 1 ![false,false,true,true]) := by
  have he : factoryGoodBaseCopy 1 ![false,false,true,false] = ![false,false,true,true] := by
    funext i
    fin_cases i <;> with_unfolding_all rfl
  rw [factoryGoodFlagWord_clean_basis, he]

/-- Raw clean initialization frame and literal good XOR permutation. This
matrix equation preserves all complex amplitudes, including initial g=1. -/
theorem literal_complex_matrix_consumer (h : ℕ) :
    let E : Matrix (Reg (factoryNativeWidth h)) (Reg (h+3)) ℂ :=
      fun y x => if y=(fun w => if hw : w.val<h+3 then x ⟨w.val,hw⟩ else false) then 1 else 0
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h) * E =
      E * permMatrix (fun x : Reg (h+3) =>
        Function.update x (⟨h+2,by omega⟩ : Fin (h+3))
          (x ⟨h+2,by omega⟩ ^^
            (x ⟨h+1,by omega⟩ &&
              (List.ofFn (fun i : Fin h => (⟨i.val+1,by omega⟩ : Fin (h+3)))).all
                (fun w => !(x w))))) := by
  exact factoryGoodFlagWord_intertwine h

/-- Reading Python reference wires directly as Frozen coordinates reverses
numeric significance; an asymmetric threshold distinguishes the frames. -/
theorem h3_bit_order_witness :
    bitVecEquiv 3 ![true,false,false]=4 ∧
    bitVecEquiv 3 (fun i => (![true,false,false] : Reg 3) i.rev)=1 ∧
    ¬ (bitVecEquiv 3 ![true,false,false]).val<2 ∧
    (bitVecEquiv 3 (fun i => (![true,false,false] : Reg 3) i.rev)).val<2 := by decide

theorem simultaneous_hadamard_reversal (h : ℕ) (x y : Reg h) :
    HadamardN h (fun i => x i.rev) (fun i => y i.rev)=HadamardN h x y := by
  simp only [HadamardN, Matrix.of_apply]
  exact Equiv.prod_comp Fin.revPerm (fun i => Hadamard (x i) (y i))

/-- No density, Hermitian, normalization, or initial-good-zero hypothesis. -/
theorem actual_conjugation_arbitrary_complex_operator (h : ℕ)
    (X : Matrix (Reg (h+3)) (Reg (h+3)) ℂ) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h) *
      (factoryNativeCleanFrame h * X * (factoryNativeCleanFrame h)ᴴ) *
      (finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h))ᴴ =
    factoryNativeCleanFrame h *
      (permMatrix (factoryGoodBaseCopy h) * X * (permMatrix (factoryGoodBaseCopy h))ᴴ) *
      (factoryNativeCleanFrame h)ᴴ := factoryGoodFlagWord_conjugation h X

theorem clean_frame_preserves_all_overlaps (h : ℕ) :
    (factoryNativeCleanFrame h)ᴴ * factoryNativeCleanFrame h=1 :=
  factoryNativeCleanFrame_isometry h

end IndependentNativeGoodFlagAudit
