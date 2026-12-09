import QuantumAlgorithmResearch.RitzQuantumAccess.Q1EntryMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableThresholdData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# The actual table matrix-access circuit in the existing global register

The four entry bits are literal initial-input wires. Table/frequency contents
remain supplied data; their production is not encoded in the clean frame.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1TableMatrixLabelInject (n w b d : ℕ) : Fin 4 ↪
    Fin (q1ComputedMeanWires (booleanTableThresholdProgram n w b d)) :=
  ⟨fun j => ⟨22*(w+1)+2*n+j.val,by
    have := j.isLt
    change _ < booleanTableThresholdInputWidth n w+(booleanTableThresholdProgram n w b d).nodes+(4*(b+6)+1)
    dsimp only [booleanTableThresholdInputWidth]
    omega⟩,by
      intro i j h
      apply Fin.ext
      have hh := congrArg (fun z : Fin (q1ComputedMeanWires (booleanTableThresholdProgram n w b d)) => z.val) h
      change 22*(w+1)+2*n+i.val=22*(w+1)+2*n+j.val at hh
      omega⟩

def q1TableMatrixBackground (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    Reg (q1ComputedMeanWires (booleanTableThresholdProgram n w b d)) :=
  q1ComputedMeanInput (booleanTableThresholdProgram n w b d)
    (booleanTableThresholdInput n w a f (fun _ => false))

noncomputable def q1TableMatrixFrame (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    Matrix (Reg (q1ComputedMeanWires (booleanTableThresholdProgram n w b d))) (Fin 2 × Fin 2) ℂ :=
  q1EntryMatrixFrame (q1TableMatrixLabelInject n w b d) (q1TableMatrixBackground n w b d a f)

noncomputable def q1TableMatrixSteps (n w b d : ℕ) :
    List (ReflectionGate (q1ComputedMeanWires (booleanTableThresholdProgram n w b d))) :=
  q1EntryMatrixSteps (q1TableMatrixLabelInject n w b d)
    (q1ComputedMeanSteps (booleanTableThresholdProgram n w b d))

noncomputable def q1TableEntrySignal (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i k => (q1ComparisonValue (b+6) (booleanTableThresholdResult n w b d
    (booleanTableThresholdInput n w a f (q1FormedEntryBits i k))) : ℂ)

end QuantumAlgorithmResearch.RitzQuantumAccess
