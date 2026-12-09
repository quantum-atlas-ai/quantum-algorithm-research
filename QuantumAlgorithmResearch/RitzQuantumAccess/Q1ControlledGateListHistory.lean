import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ControlledGateList
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterHistoryStep
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.OperatorAccess.EncodedAccess

/-! Actual outer control of one complete paid history step. The old material
word, the complete code checker and its output flag are all controlled. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ControlledHistoryStep
open Matrix
open scoped Classical
set_option autoImplicit false

noncomputable def steps {W d L : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W))
    (e : Fin (PaidFilterHistoryStep.width p d) ↪ Fin L) (c : Fin L) :
    List (ReflectionGate L) :=
  ControlledGateList.steps e c (PaidFilterHistoryStep.steps p j gs)

/-- Graph scratch starts clean through the actual history frame. Every old
material wire, every history flag and every outside spectator can be arbitrary. -/
theorem action {W d L : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (e : Fin (PaidFilterHistoryStep.width p d) ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (s : Reg L) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg d × Reg W)) :
    Run 1 (reflectionCompile (steps p j gs e c))
      (wireContextEmbed e s (PaidFilterHistoryStep.H p d *ᵥ ψ))=
      wireContextEmbed e s (PaidFilterHistoryStep.H p d *ᵥ
        (if s c then Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (PaidFilterHistoryStep.V p gs) *ᵥ ψ else ψ)) := by
  have h := ControlledGateList.action e c hc s (PaidFilterHistoryStep.steps p j gs)
    (PaidFilterHistoryStep.resources p j gs hgs).1 (PaidFilterHistoryStep.H p d *ᵥ ψ)
  change Run 1 (reflectionCompile (ControlledGateList.steps e c
    (PaidFilterHistoryStep.steps p j gs))) _ = _
  rw [h]
  cases s c
  · simp only [Bool.false_eq_true,if_false]
  · simp only [if_true,run_reflectionCompile,ApplyGate]
    rw [Matrix.mulVec_mulVec,PaidFilterHistoryStep.step_intertwine p j gs hgs,
      Matrix.mulVec_mulVec]

/-- The entire paid step, including the checker, is charged on every use. -/
theorem resources {W d L : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (e : Fin (PaidFilterHistoryStep.width p d) ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) :
    reflectionLegal (steps p j gs e c) ∧
      (steps p j gs e c).length ≤
        15*(gs.length+(PaidFilterSquare.checkSteps p).length) ∧
      (steps p j gs e c).length ≤ 15*(gs.length+30*p.nodes+1) ∧
      QueryCount (reflectionCompile (steps p j gs e c))=0 ∧
      GateCount (reflectionCompile (steps p j gs e c))=(steps p j gs e c).length ∧
      reflectionProgramMatrix (steps p j gs e c) ∈ Matrix.unitaryGroup (Reg L) ℂ := by
  have old := PaidFilterHistoryStep.resources p j gs hgs
  have new := ControlledGateList.resources e c hc (PaidFilterHistoryStep.steps p j gs) old.1
  refine ⟨new.1,?_,?_,new.2.2.2.1,new.2.2.2.2.1,new.2.2.2.2.2⟩
  · simpa only [steps,old.2.1] using new.2.2.1
  · exact le_trans new.2.2.1 (Nat.mul_le_mul_left 15 old.2.2.1)

end QuantumAlgorithmResearch.RitzQuantumAccess.ControlledHistoryStep
