import QuantumAlgorithmResearch.RitzQuantumAccess.Q1EntryMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMeanData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# A physical four-by-four block for any computed word with four entry input bits

The supplied prefix is unchanged by the logical row/column labels. All word
production, comparison and matrix-wrapper gates are in the same actual list.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1TailInput (M : ℕ) (s : Reg M) (e : Reg 4) : Reg (M+4) := fun j =>
  if hj : j.val < M then s ⟨j.val,hj⟩ else e ⟨j.val-M,by have := j.isLt; omega⟩

def q1TailMatrixLabelInject (M m : ℕ) (p : BooleanDAGWord (M+4) m) : Fin 4 ↪ Fin (q1ComputedMeanWires p) :=
  ⟨fun j => ⟨M+j.val,by
    have := j.isLt
    change _ < M+4+p.nodes+(4*m+1)
    omega⟩,by intro i j h; apply Fin.ext; have hh := congrArg (fun z : Fin (q1ComputedMeanWires p) => z.val) h; dsimp only at hh; omega⟩

noncomputable def q1TailMatrixFrame (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    Matrix (Reg (q1ComputedMeanWires p)) (Fin 2 × Fin 2) ℂ :=
  q1EntryMatrixFrame (q1TailMatrixLabelInject M m p) (q1ComputedMeanInput p (q1TailInput M s (fun _ => false)))

noncomputable def q1TailMatrixSteps (M m : ℕ) (p : BooleanDAGWord (M+4) m) :
    List (ReflectionGate (q1ComputedMeanWires p)) :=
  q1EntryMatrixSteps (q1TailMatrixLabelInject M m p) (q1ComputedMeanSteps p)

noncomputable def q1TailMatrixSignal (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i k => (q1ComparisonValue m (q1ComputedMeanWord p (q1TailInput M s (q1FormedEntryBits i k))) : ℂ)

end QuantumAlgorithmResearch.RitzQuantumAccess
