import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AllFormedQuotientData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Actual four-by-four entry access wrapper

Two row Hadamards and two physical swaps supply left/right label frames. The
literal adjoint of the left preparation is executed, including every swap.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false

noncomputable def q1EntryLabelInput {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q)
    (i k : Fin 2 × Fin 2) : Reg q := wireContextExtend e s (q1FormedEntryBits i k)

noncomputable def q1EntryLabelFrame {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) :
    Matrix (Reg q) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  fun x p => if x=q1EntryLabelInput e s p.1 p.2 then 1 else 0

noncomputable def q1EntryMatrixFrame {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) :
    Matrix (Reg q) (Fin 2 × Fin 2) ℂ :=
  fun x k => if x=q1EntryLabelInput e s (0,0) k then 1 else 0

noncomputable def q1EntryRowSteps {q : ℕ} (e : Fin 4 ↪ Fin q) : List (ReflectionGate q) :=
  [.inl (e 0,Hadamard),.inl (e 1,Hadamard)]

noncomputable def q1EntrySwapSteps {q : ℕ} (e : Fin 4 ↪ Fin q) : List (ReflectionGate q) :=
  knownSwapSteps (e 0) (e 2) ++ knownSwapSteps (e 1) (e 3)

/-- Left preparation includes both real swaps after the row Hadamards. -/
noncomputable def q1EntryLeftSteps {q : ℕ} (e : Fin 4 ↪ Fin q) : List (ReflectionGate q) :=
  q1EntryRowSteps e ++ q1EntrySwapSteps e

noncomputable def q1EntryMatrixSteps {q : ℕ} (e : Fin 4 ↪ Fin q) (gs : List (ReflectionGate q)) :
    List (ReflectionGate q) := q1EntryRowSteps e ++ gs ++ reflectionAdjoint (q1EntryLeftSteps e)

end QuantumAlgorithmResearch.RitzQuantumAccess
