import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeComparator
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

/-! Same-word threshold tests and true full-complex source consumers.
This does not yet compile the H layers/full measured retry factory or prove
native initialization/reset, Python extraction, host fees or reference lift. -/
namespace IndependentNativeComparatorAudit

/-- Complete h1 asymmetric two-label native word: A0=1, A1=2. -/
theorem h1_asymmetric_literal_word :
    factoryComparatorWord 1 (fun b => if b then 2 else 1) =
      [.x 0,.x 1,.h 2,.cx 1 2,.tdg 2,.cx 0 2,.t 2,
       .cx 1 2,.tdg 2,.cx 0 2,.t 1,.t 2,.h 2,.cx 0 1,.t 0,.tdg 1,.cx 0 1,
       .x 1,.x 0,.cx 0 2] := by with_unfolding_all rfl

/-- Complete h2 A=2 native entry; the lower zero bit still has a prefix bank. -/
theorem h2_asymmetric_literal_word : factoryThresholdWord 2 true 2 =
    [.x 2,.h 3,.cx 2 3,.tdg 3,.cx 0 3,.t 3,.cx 2 3,.tdg 3,.cx 0 3,
      .t 2,.t 3,.h 3,.cx 0 2,.t 0,.tdg 2,.cx 0 2,.x 2] ++
    [.h 5,.cx 2 5,.tdg 5,.cx 0 5,.t 5,.cx 2 5,.tdg 5,.cx 0 5,
      .t 2,.t 5,.h 5,.cx 0 2,.t 0,.tdg 2,.cx 0 2] ++
    [.h 5,.cx 2 5,.tdg 5,.cx 0 5,.t 5,.cx 2 5,.tdg 5,.cx 0 5,
      .t 2,.t 5,.h 5,.cx 0 2,.t 0,.tdg 2,.cx 0 2] := by with_unfolding_all rfl

/-- A=100 still computes/uncomputes the lower-zero equality node (6,2,7).
The adjacent X2/X2 are intentionally retained: this checks the literal word. -/
theorem h3_four_internal_zero_literal_blocks : factoryThresholdWord 3 false 4 =
    [.x 0,.x 3] ++ finiteToffoliWord 0 3 4 ++ [.x 3] ++
      finiteToffoliWord 0 3 6 ++ [.x 2] ++ finiteToffoliWord 6 2 7 ++ [.x 2] ++
      [.x 2] ++ finiteToffoliWord 6 2 7 ++ [.x 2] ++ finiteToffoliWord 0 3 6 ++ [.x 0] := by
  with_unfolding_all rfl

theorem h3_four_actual_native_count :
    GateCount (finiteCodeCircuit (factoryNativeWidth 3) (factoryThresholdWord 3 false 4))=83 := by
  rw [(finiteCodeCircuit_counts _ _).2,h3_four_internal_zero_literal_blocks]
  decide

theorem zero_entry_all_labels (h : ℕ) (b : Bool) : factoryThresholdWord h b 0=[] := by
  simp [factoryThresholdWord]

theorem full_entry_both_labels :
    factoryThresholdWord 2 false 4=[.x 0,.cx 0 3,.x 0] ∧
      factoryThresholdWord 2 true 4=[.cx 0 3] := by
  constructor <;> with_unfolding_all rfl

/-- Every raw physical input, arbitrary flag, and precisely clean scratch.
The selected label is read directly from physical wire zero. -/
theorem raw_physical_threshold_basis (h : ℕ) (label : Bool) (A : ℕ) (hA : A≤2^h)
    (x : Reg (factoryNativeWidth h)) (hclean : ∀ w∈factoryNativeScratch h,x w=false) :
    Run (1 : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth h) (factoryThresholdWord h label A)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x (factoryNativeFlag h)
        (x (factoryNativeFlag h) ^^ ((x ⟨0,by unfold factoryNativeWidth; omega⟩ == label) &&
          decide ((bitVecEquiv h (factoryComparatorReadReference h x)).val<A)))) := by
  exact factoryThresholdWord_basis h label A hA x hclean

/-- Literal initialization frame, with complete reference and label coherence. -/
theorem raw_source_matrix_intertwine (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) :
    let J : Matrix (Reg (factoryNativeWidth h)) (FactoryBasis h) ℂ :=
      fun y z => if y=factoryNativeCleanInput h (factorySourceBaseInput h z false) then 1 else 0
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A) * J =
      J * permMatrix (fun z : FactoryBasis h =>
        if (bitVecEquiv h z.1.2).val<A z.1.1 then (z.1,!z.2) else z) := by
  exact factoryComparatorWord_source_intertwine h A hA

theorem arbitrary_complex_operator_conjugation (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A) *
      (factoryNativeSourceFrame h * X * (factoryNativeSourceFrame h)ᴴ) *
      (finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A))ᴴ =
    factoryNativeSourceFrame h *
      (permMatrix (factoryComparator h A) * X * (permMatrix (factoryComparator h A))ᴴ) *
      (factoryNativeSourceFrame h)ᴴ := factoryComparatorWord_conjugation h A hA X

/-- The actual word is charged, independently of host generation or reset. -/
theorem exact_actual_word_ledger (h : ℕ) (A : Bool → ℕ) :
    finiteWordLegal (factoryNativeWidth h) (factoryComparatorWord h A)=true ∧
      QueryCount (finiteCodeCircuit (factoryNativeWidth h) (factoryComparatorWord h A))=0 ∧
      GateCount (finiteCodeCircuit (factoryNativeWidth h) (factoryComparatorWord h A))≤102*h+6 :=
  ⟨factoryComparatorWord_legal h A,factoryComparatorWord_counts h A⟩

private def asymmetricThresholds (b : Bool) : ℕ := if b then 5 else 2
private theorem asymmetric_bounds (b : Bool) : asymmetricThresholds b≤2^3 := by
  cases b <;> decide

/-- Physical reading uses h..1: the two asymmetric source vectors decode as
4 and 1 respectively, despite their LSB-first physical arrangement. -/
theorem h3_nonzero_read_numeric_witness :
    (bitVecEquiv 3 (factoryComparatorReadReference 3
      (factoryNativeSourceInput 3 ((false,![true,false,false]),false)))).val=4 ∧
    (bitVecEquiv 3 (factoryComparatorReadReference 3
      (factoryNativeSourceInput 3 ((false,![false,false,true]),true)))).val=1 := by
  rw [factoryComparatorReadReference_source,factoryComparatorReadReference_source]
  decide

/-- Initial f=true is flipped to false on the accepted x=1, label0 branch. -/
theorem h3_initial_flag_true_flips :
    Run (1 : Matrix (Reg (factoryNativeWidth 3)) (Reg (factoryNativeWidth 3)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth 3) (factoryComparatorWord 3 asymmetricThresholds))
      (Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput 3 ((false,![false,false,true]),true))) =
      Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput 3 ((false,![false,false,true]),false)) := by
  rw [factoryComparatorWord_source_basis 3 asymmetricThresholds asymmetric_bounds]
  have he : factoryComparator 3 asymmetricThresholds ((false,![false,false,true]),true) =
      ((false,![false,false,true]),false) := by with_unfolding_all decide
  rw [he]

/-- Both labels remain coherent with relative phase I; the accepted label0
flag flips while the rejected label1 x=6 flag stays true. -/
theorem h3_coherent_labels_and_initial_flags :
    let U := finiteCodeWordMatrix (factoryNativeWidth 3) (factoryComparatorWord 3 asymmetricThresholds)
    U *ᵥ (Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput 3 ((false,![false,false,true]),true)) +
      Complex.I • Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput 3 ((true,![true,true,false]),true))) =
      Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput 3 ((false,![false,false,true]),false)) +
        Complex.I • Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput 3 ((true,![true,true,false]),true)) := by
  dsimp only
  rw [Matrix.mulVec_add,Matrix.mulVec_smul]
  have h0 := h3_initial_flag_true_flips
  have h1 := factoryComparatorWord_source_basis 3 asymmetricThresholds asymmetric_bounds
    ((true,![true,true,false]),true)
  rw [finite_phase_word_run] at h0 h1
  have he : factoryComparator 3 asymmetricThresholds ((true,![true,true,false]),true) =
      ((true,![true,true,false]),true) := by with_unfolding_all decide
  rw [he] at h1
  exact congrArg₂ (fun u v => u+Complex.I • v) h0 h1

end IndependentNativeComparatorAudit
