import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanRefreshData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Literal cleanup subword of the actual biased-refresh compiler

The data comes from compile_access(biased_refresh(1,(2,1)),3,2). Both native
words and both positive lowerings are checked literally, at the original wire
positions. Only their freshly allocated constant/node wires start zero. This
is not the weight-tree/OAA program or the final observed channel theorem.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators

theorem refreshCopy_native :
    grandBooleanNative refreshCopyDAG refreshCopyOut refreshCopyEmbedding = refreshCopyNative := by decide

theorem refreshClear_native :
    grandBooleanNative refreshClearDAG refreshClearOut refreshClearEmbedding = refreshClearNative := by decide

theorem refreshCopy_code :
    grandBooleanCode refreshCopyDAG refreshCopyOut refreshCopyEmbedding = refreshCopyLowered := by
  rw [grandBooleanCode, refreshCopy_native]
  decide

theorem refreshClear_code :
    grandBooleanCode refreshClearDAG refreshClearOut refreshClearEmbedding = refreshClearLowered := by
  rw [grandBooleanCode, refreshClear_native]
  decide

/-- Original bank locations and both newly allocated work regions. All other
physical wires retain their background, with no clean spectator premise. -/
def refreshBooleanState (background : Reg 4160) (a j r x : Bool) : Reg 4160 := fun i =>
  if i.val=0 then a else if i.val=1 then j else if i.val=2 then r
  else if i.val=4140 then x else if 4141 ≤ i.val then false else background i

private theorem copy_value (a j r x : Bool) :
    booleanDAGOutput refreshCopyDAG refreshCopyOut (![a,j,r]) (![x]) = ![x ^^ j] := by
  cases a <;> cases j <;> cases r <;> cases x <;> decide

private theorem snoc_value {m n : ℕ} (g : BooleanDAG m n)
    (node : BooleanNode (m+n)) (x : Reg m) (i : Fin (m+(n+1))) :
    booleanDAGValue (g.snoc node) x i =
      if hi : i.val < m+n then booleanDAGValue g x ⟨i.val,hi⟩
      else booleanNodeValue node (booleanDAGValue g x) := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [booleanDAGValue]

private theorem nil_value {m : ℕ} (x : Reg m) : booleanDAGValue (.nil : BooleanDAG m 0) x = x := rfl

private theorem clear_value (x r a j : Bool) :
    booleanDAGOutput refreshClearDAG refreshClearOut (![x,r]) (![a,j]) = ![a ^^ r,j ^^ x] := by
  funext i
  fin_cases i <;>
    simp [booleanDAGOutput, refreshClearDAG, refreshClearOut, snoc_value, nil_value, booleanNodeValue]

private theorem copy_embed (background : Reg 4160) (a j r x0 x1 : Bool) :
    wireContextExtend refreshCopyEmbedding (refreshBooleanState background a j r x0)
      (booleanDAGInput 3 6 1 (![a,j,r]) (![x1])) = refreshBooleanState background a j r x1 := by
  classical
  funext i
  by_cases hi : ∃ u, refreshCopyEmbedding u=i
  · obtain ⟨u,rfl⟩ := hi
    rw [(wire_context_extend _ _ refreshCopyEmbedding _).1]
    fin_cases u <;> simp [refreshCopyEmbedding, refreshBooleanState, booleanDAGInput]
  · rw [(wire_context_extend _ _ refreshCopyEmbedding _).2.1 _ _ hi]
    have hout : i.val ≠ 4140 := by
      intro h
      apply hi
      refine ⟨9,?_⟩
      apply Fin.ext
      simpa [refreshCopyEmbedding] using h.symm
    simp [refreshBooleanState, hout]

private theorem clear_embed (background : Reg 4160) (a0 j0 a j r x : Bool) :
    wireContextExtend refreshClearEmbedding (refreshBooleanState background a0 j0 r x)
      (booleanDAGInput 2 13 2 (![x,r]) (![a,j])) = refreshBooleanState background a j r x := by
  classical
  funext i
  by_cases hi : ∃ u, refreshClearEmbedding u=i
  · obtain ⟨u,rfl⟩ := hi
    rw [(wire_context_extend _ _ refreshClearEmbedding _).1]
    fin_cases u <;> simp [refreshClearEmbedding, refreshBooleanState, booleanDAGInput]
  · rw [(wire_context_extend _ _ refreshClearEmbedding _).2.1 _ _ hi]
    have h0 : i.val ≠ 0 := by
      intro h
      apply hi
      refine ⟨15,?_⟩
      apply Fin.ext
      simpa [refreshClearEmbedding] using h.symm
    have h1 : i.val ≠ 1 := by
      intro h
      apply hi
      refine ⟨16,?_⟩
      apply Fin.ext
      simpa [refreshClearEmbedding] using h.symm
    simp [refreshBooleanState, h0, h1]

theorem refreshCopy_action (background : Reg 4160) (a j r x : Bool) :
    ApplyGate (finiteCodeWordMatrix 4160 refreshCopyLowered)
      (Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background a j r x)) =
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background a j r (x ^^ j)) := by
  have h := grandBooleanCode_basis refreshCopyDAG refreshCopyOut refreshCopyEmbedding
    (refreshBooleanState background a j r x) (![a,j,r]) (![x])
  rw [refreshCopy_code, copy_value, copy_embed, copy_embed] at h
  exact h

theorem refreshClear_action (background : Reg 4160) (a j r x : Bool) :
    ApplyGate (finiteCodeWordMatrix 4160 refreshClearLowered)
      (Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background a j r x)) =
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background (a ^^ r) (j ^^ x) r x) := by
  have h := grandBooleanCode_basis refreshClearDAG refreshClearOut refreshClearEmbedding
    (refreshBooleanState background a j r x) (![x,r]) (![a,j])
  rw [refreshClear_code, clear_value, clear_embed, clear_embed] at h
  exact h

def refreshBooleanFullCode : List FiniteGateCode := refreshCopyLowered ++ refreshClearLowered

/-- Full phase-one action on all four bank bits, including invalid old/rank
values and arbitrary initial output. No zero extension replaces a raw value. -/
theorem refreshBooleanFull_action (background : Reg 4160) (a j r x : Bool) :
    ApplyGate (finiteCodeWordMatrix 4160 refreshBooleanFullCode)
      (Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background a j r x)) =
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background (a ^^ r) x r (x ^^ j)) := by
  have hj : (j ^^ (x ^^ j)) = x := by cases j <;> cases x <;> decide
  rw [refreshBooleanFullCode, finiteWordMatrix_append, applyGate_mul,
    refreshCopy_action, refreshClear_action, hj]

/-- On valid support with new-output zero the actual same word clears old and
rank exactly, preserving seed/new-state and every outside wire and phase. -/
theorem refreshBooleanFull_valid (background : Reg 4160) (j r : Bool) :
    ApplyGate (finiteCodeWordMatrix 4160 refreshBooleanFullCode)
      (Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background r j r false)) =
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background false false r j) := by
  rw [refreshBooleanFull_action]
  simp

/-- Entangled outside/selector/reference inputs are allowed; the complete
coherent sum retains every branch. Only the two work banks start zero. -/
theorem refreshBooleanFull_coherent (T : Type) [Fintype T]
    (background : T → Reg 4160) (amplitude : T → Reg 4 → ℂ) :
    ApplyGate (finiteCodeWordMatrix 4160 refreshBooleanFullCode)
      (∑ t, ∑ v, amplitude t v •
        Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState (background t) (v 0) (v 1) (v 2) (v 3))) =
      ∑ t, ∑ v, amplitude t v •
        Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState (background t) (v 0 ^^ v 2) (v 3) (v 2) (v 3 ^^ v 1)) := by
  classical
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  simp_rw [show ∀ t (v : Reg 4), finiteCodeWordMatrix 4160 refreshBooleanFullCode *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState (background t) (v 0) (v 1) (v 2) (v 3)) =
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState (background t) (v 0 ^^ v 2) (v 3) (v 2) (v 3 ^^ v 1)) from
      fun t v => refreshBooleanFull_action (background t) (v 0) (v 1) (v 2) (v 3)]

/-- The same literal word has the real paid fixed-gate count. -/
theorem refreshBooleanFull_resources :
    finiteWordLegal 4160 refreshBooleanFullCode = true ∧
      QueryCount (finiteCodeCircuit 4160 refreshBooleanFullCode) = 0 ∧
      GateCount (finiteCodeCircuit 4160 refreshBooleanFullCode) = 119 := by
  have hc := grandBooleanCode_legal refreshCopyDAG refreshCopyOut refreshCopyEmbedding
  have hd := grandBooleanCode_legal refreshClearDAG refreshClearOut refreshClearEmbedding
  rw [refreshCopy_code] at hc
  rw [refreshClear_code] at hd
  refine ⟨?_, (finiteCodeCircuit_counts 4160 _).1, ?_⟩
  · simpa only [refreshBooleanFullCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using And.intro hc hd
  · rw [(finiteCodeCircuit_counts 4160 _).2]
    decide
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
