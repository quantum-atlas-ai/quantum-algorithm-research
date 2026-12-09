import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPhaseData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
# Computed threshold mean in one explicit physical register

Both injections share only the dedicated contiguous threshold output. The
actual arithmetic list and its adjoint are each charged in the combined list.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false

def q1ComputedMeanWires {M m : ℕ} (p : BooleanDAGWord M m) : ℕ := M+p.nodes+(4*m+1)

def q1ComputedMeanArithInject {M m : ℕ} (p : BooleanDAGWord M m) :
    Fin (M+p.nodes+m) ↪ Fin (q1ComputedMeanWires p) :=
  ⟨fun j => ⟨j.val,by have := j.isLt; dsimp only [q1ComputedMeanWires]; omega⟩,
    by intro i j h; apply Fin.ext; exact congrArg (fun z : Fin (q1ComputedMeanWires p) => z.val) h⟩

def q1ComputedMeanCompareInject {M m : ℕ} (p : BooleanDAGWord M m) :
    Fin (Q1ComparisonWires m) ↪ Fin (q1ComputedMeanWires p) :=
  ⟨fun j => ⟨M+p.nodes+j.val,by have := j.isLt; dsimp only [q1ComputedMeanWires,Q1ComparisonWires] at *; omega⟩,
    by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega⟩

noncomputable def q1ComputedMeanArithSteps {M m : ℕ} (p : BooleanDAGWord M m) :
    List (ReflectionGate (q1ComputedMeanWires p)) :=
  (booleanDAGSteps p.graph p.output).map (knownWireGateMap (q1ComputedMeanArithInject p))

noncomputable def q1ComputedMeanCompareSteps {M m : ℕ} (p : BooleanDAGWord M m) :
    List (ReflectionGate (q1ComputedMeanWires p)) :=
  (q1ComparisonMeanSteps m).map (knownWireGateMap (q1ComputedMeanCompareInject p))

noncomputable def q1ComputedMeanSteps {M m : ℕ} (p : BooleanDAGWord M m) :
    List (ReflectionGate (q1ComputedMeanWires p)) :=
  q1ComputedMeanArithSteps p ++ q1ComputedMeanCompareSteps p ++ reflectionAdjoint (q1ComputedMeanArithSteps p)

def q1ComputedMeanInput {M m : ℕ} (p : BooleanDAGWord M m) (x : Reg M) : Reg (q1ComputedMeanWires p) :=
  fun j => if hj : j.val < M then x ⟨j.val,hj⟩ else false

noncomputable def q1ComputedMeanFrame {M m : ℕ} (p : BooleanDAGWord M m) :
    Matrix (Reg (q1ComputedMeanWires p)) (Reg M) ℂ :=
  fun y x => if y=q1ComputedMeanInput p x then 1 else 0

def q1ComputedMeanWord {M m : ℕ} (p : BooleanDAGWord M m) (x : Reg M) : Reg m :=
  fun j => booleanDAGValue p.graph x (p.output j)

end QuantumAlgorithmResearch.RitzQuantumAccess
