import QuantumAlgorithmResearchTests.CouplingCPGrandBooleanData
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanResources
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanRefresh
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

/-! Strict actual finite-word consumers: shared Boolean AST, literal native and
lowered data, arbitrary initial outputs, complete physical phase, coherent
outside wires, and the actual source's invalid-raw-value control. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPGrandBoolean
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open Tests.CouplingCPGrandBooleanData
open Matrix
open scoped BigOperators

example : grandBooleanNative actualDAG actualOut actualEmbedding = actualNative := by decide

private theorem actual_code : grandBooleanCode actualDAG actualOut actualEmbedding = actualLowered := by
  unfold grandBooleanCode
  rw [show grandBooleanNative actualDAG actualOut actualEmbedding = actualNative by decide]
  decide

/-- The actual shared graph computes OR and AND, including both target columns. -/
example (a b c d : Bool) :
    booleanDAGOutput actualDAG actualOut (![a,b]) (![c,d]) =
      ![c ^^ (a || b),d ^^ (a && b)] := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

example (background : Reg 12) (x y : Reg 2) :
    ApplyGate (finiteCodeWordMatrix 12 actualLowered)
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend actualEmbedding background (booleanDAGInput 2 6 2 x y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend actualEmbedding background
        (booleanDAGInput 2 6 2 x (booleanDAGOutput actualDAG actualOut x y))) := by
  rw [← actual_code]
  exact grandBooleanCode_basis actualDAG actualOut actualEmbedding background x y

example : finiteWordLegal 12 actualLowered = true ∧
    QueryCount (finiteCodeCircuit 12 actualLowered) = 0 ∧
    GateCount (finiteCodeCircuit 12 actualLowered) = 46 := by
  have h := grandBooleanCode_resources actualDAG actualOut actualEmbedding
  rw [actual_code] at h
  exact ⟨h.1,h.2.1,h.2.2.1.trans (by decide)⟩

example {m n o L : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) (T : Type) [Fintype T]
    (outside : T → Reg L) (amplitude : T → Reg m → Reg o → ℂ) :
    ApplyGate (finiteCodeWordMatrix L (grandBooleanCode g out e))
      (∑ t, ∑ x, ∑ y, amplitude t x y •
        Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (outside t) (booleanDAGInput m n o x y))) =
      ∑ t, ∑ x, ∑ y, amplitude t x y •
        Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (outside t)
          (booleanDAGInput m n o x (fun j => y j ^^ booleanDAGValue g x (out j)))) :=
  grandBooleanCode_coherent_family g out e T outside amplitude

/-- Same actual source word, with all invalid banks and output columns retained. -/
example (background : Reg 4160) (a j r x : Bool) :
    ApplyGate (finiteCodeWordMatrix 4160 (refreshCopyLowered ++ refreshClearLowered))
      (Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background a j r x)) =
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background (a ^^ r) x r (x ^^ j)) :=
  refreshBooleanFull_action background a j r x

example (background : Reg 4160) (j r : Bool) :
    ApplyGate (finiteCodeWordMatrix 4160 (refreshCopyLowered ++ refreshClearLowered))
      (Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background r j r false)) =
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background false false r j) :=
  refreshBooleanFull_valid background j r

/-- An invalid preimage label still copies its raw one bit. Zero masking would
change the actual whole-space word, even though supported masses are zero. -/
example (background : Reg 4160) :
    ApplyGate (finiteCodeWordMatrix 4160 refreshCopyLowered)
      (Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background false true true false)) =
      Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState background false true true true) := by
  simpa using refreshCopy_action background false true true false

example (T : Type) [Fintype T] (outside : T → Reg 4160) (amplitude : T → Reg 4 → ℂ) :
    ApplyGate (finiteCodeWordMatrix 4160 (refreshCopyLowered ++ refreshClearLowered))
      (∑ t, ∑ v, amplitude t v •
        Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState (outside t) (v 0) (v 1) (v 2) (v 3))) =
      ∑ t, ∑ v, amplitude t v •
        Qatlib.Foundations.PureStateMath.Ket (refreshBooleanState (outside t) (v 0 ^^ v 2) (v 3) (v 2) (v 3 ^^ v 1)) :=
  refreshBooleanFull_coherent T outside amplitude

example : finiteWordLegal 4160 (refreshCopyLowered ++ refreshClearLowered) = true ∧
    QueryCount (finiteCodeCircuit 4160 (refreshCopyLowered ++ refreshClearLowered)) = 0 ∧
    GateCount (finiteCodeCircuit 4160 (refreshCopyLowered ++ refreshClearLowered)) = 119 :=
  refreshBooleanFull_resources

/-- Empty typed input/node/output banks are permitted by the same implementation. -/
example : grandBooleanCode (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil : BooleanDAG 0 0)
    (Fin.elim0 : Fin 0 → Fin 0) (Function.Embedding.refl (Fin 0)) = [] := rfl
-- Preserve the published equation API after changing executable traversal.
example {m A L : ℕ} (e : Fin A ↪ Fin L) (h : m+0 ≤ A) :
    grandBooleanComputeNative e (.nil : BooleanDAG m 0) h = [] :=
  grandBooleanComputeNative.eq_1 e h

example {m A L : ℕ} (e : Fin A ↪ Fin L) (n : ℕ) (g : BooleanDAG m n)
    (node : BooleanNode (m+n)) (h : m+(n+1) ≤ A) :
    grandBooleanComputeNative e (g.snoc node) h =
      grandBooleanComputeNative e g (by omega) ++ grandBooleanNodeNative node (by omega) e :=
  grandBooleanComputeNative.eq_2 e n g node h

example {m A L : ℕ} (e : Fin A ↪ Fin L) (n : ℕ) (g : BooleanDAG m n)
    (h : m+n ≤ A) :
    grandBooleanComputeNative e g h =
      match n,g,h with
      | _,.nil,_ => []
      | _,.snoc previous node,h =>
        grandBooleanComputeNative e previous (by omega) ++
          grandBooleanNodeNative node (by omega) e :=
  grandBooleanComputeNative.eq_def e n g h

end Tests.CouplingCPGrandBoolean
