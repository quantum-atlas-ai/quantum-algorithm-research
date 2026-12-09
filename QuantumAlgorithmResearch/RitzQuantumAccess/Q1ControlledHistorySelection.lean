import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ControlledGateListHistory
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterPower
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
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-!
The actual controlled history list selects an actual sublist of paid rounds.
Every inactive round is the identity on all raw work; active rounds retain
their own failure flags. Control predicates are supplied as physical bits,
not as matrix oracles. Their actual coin producer is connected separately.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ControlledHistorySelection
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

noncomputable def steps {W d L : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W))
    (e : Fin (PaidFilterHistoryStep.width p d) ↪ Fin L)
    (c : Fin d → Fin L) (js : List (Fin d)) : List (ReflectionGate L) :=
  (js.map (fun j => ControlledHistoryStep.steps p j gs e (c j))).flatten

def selected {d L : ℕ} (c : Fin d → Fin L) (s : Reg L) (js : List (Fin d)) :=
  js.filter (fun j => s (c j))

/-- Complete raw execution, including arbitrary old work and history bits. -/
theorem action {W d L : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (e : Fin (PaidFilterHistoryStep.width p d) ↪ Fin L)
    (c : Fin d → Fin L) (hc : ∀ j, ¬ ∃ i, e i=c j)
    (s : Reg L) (js : List (Fin d))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (PaidFilterHistoryStep.width p d))) :
    Run 1 (reflectionCompile (steps p gs e c js)) (wireContextEmbed e s ψ)=
      wireContextEmbed e s
        (Run 1 (reflectionCompile (PaidFilterPower.wordFor p gs (selected c s js))) ψ) := by
  induction js generalizing ψ with
  | nil => simp [steps,selected,PaidFilterPower.wordFor,reflectionCompile]
  | cons j js ih =>
    rw [show steps p gs e c (j::js)=
        ControlledHistoryStep.steps p j gs e (c j)++steps p gs e c js by rfl,
      reflectionCompile_append,run_append]
    change Run 1 (reflectionCompile (steps p gs e c js))
      (Run 1 (reflectionCompile (ControlledGateList.steps e (c j)
        (PaidFilterHistoryStep.steps p j gs))) (wireContextEmbed e s ψ))=_
    rw [ControlledGateList.action e (c j) (hc j) s
      (PaidFilterHistoryStep.steps p j gs) (PaidFilterHistoryStep.resources p j gs hgs).1,
      ih]
    cases hs : s (c j) <;>
      simp only [selected,List.filter_cons,hs,Bool.false_eq_true,if_false,if_true,
        PaidFilterPower.wordFor,List.map_cons,List.flatten_cons,
        reflectionCompile_append,run_append]

/-- The selected actual word has the required power corner. Distinct flags
are the only history condition; unused flags remain retained and zero. -/
theorem selected_corner {I : Type} [Fintype I] [DecidableEq I] {W d L : ℕ}
    (p : BooleanDAGWord W 1) (code : I → Reg W) (hinj : Function.Injective code)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x=decide (¬ ∃ i, code i=x))
    (c : Fin d → Fin L) (s : Reg L) (js : List (Fin d)) (hjs : js.Nodup) :
    (PaidFilterPower.frame p d code)ᴴ *
      reflectionProgramMatrix (PaidFilterPower.wordFor p gs (selected c s js)) *
      PaidFilterPower.frame p d code =
      ((finiteBasisPadding code)ᴴ*reflectionProgramMatrix gs*finiteBasisPadding code)^
        (selected c s js).length :=
  PaidFilterPower.wordFor_corner p code hinj gs hgs hbit d (selected c s js)
    (hjs.filter _)

/-- The gate budget charges every statically present controlled round. It
does not charge only the branch-dependent number of active rounds. -/
theorem resources {W d L : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (e : Fin (PaidFilterHistoryStep.width p d) ↪ Fin L)
    (c : Fin d → Fin L) (hc : ∀ j, ¬ ∃ i, e i=c j) (js : List (Fin d)) :
    reflectionLegal (steps p gs e c js) ∧
      (steps p gs e c js).length≤
        js.length*(15*(gs.length+(PaidFilterSquare.checkSteps p).length)) ∧
      QueryCount (reflectionCompile (steps p gs e c js))=0 ∧
      GateCount (reflectionCompile (steps p gs e c js))=(steps p gs e c js).length ∧
      reflectionProgramMatrix (steps p gs e c js)∈Matrix.unitaryGroup (Reg L) ℂ := by
  have h : reflectionLegal (steps p gs e c js) ∧
      (steps p gs e c js).length≤
        js.length*(15*(gs.length+(PaidFilterSquare.checkSteps p).length)) := by
    induction js with
    | nil => simp [steps,reflectionLegal]
    | cons j js ih =>
      have hj := ControlledHistoryStep.resources p j gs hgs e (c j) (hc j)
      constructor
      · simpa only [steps,List.map_cons,List.flatten_cons,reflectionLegal_append] using
          And.intro hj.1 ih.1
      · change (ControlledHistoryStep.steps p j gs e (c j)++steps p gs e c js).length≤_
        rw [List.length_append,List.length_cons,Nat.add_mul,one_mul]
        omega
  exact ⟨h.1,h.2,queryCount_reflectionCompile _,gateCount_reflectionCompile _,
    reflectionProgramMatrix_unitary _ h.1⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ControlledHistorySelection
