import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamilyData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
# The original direct-entry frequency word at arbitrary grid size

These definitions only expose the existing `q1NodalDirectEntryProgram N p`
and the same actual tail/mean/swap word at general N. They add no Fourier
transform, alias-packing circuit, mass bank, or supplied entry oracle.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1NodalDirectFrequencyWidth (N p : ℕ) : ℕ :=
  q1ComputedMeanWires (q1NodalDirectEntryProgram N p)

noncomputable def q1NodalDirectFrequencyFrame (N p : ℕ) :
    Matrix (Reg (q1NodalDirectFrequencyWidth N p)) (Q1AliasCoords N) ℂ :=
  q1TailFamilyFrame (2*N.size) (q1NodalDirectEntryThresholdBits p)
    (q1NodalDirectEntryProgram N p)
    (fun k : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N k.1 k.2)

noncomputable def q1NodalDirectFrequencySteps (N p : ℕ) :
    List (ReflectionGate (q1NodalDirectFrequencyWidth N p)) :=
  q1TailMatrixSteps (2*N.size) (q1NodalDirectEntryThresholdBits p)
    (q1NodalDirectEntryProgram N p)

end QuantumAlgorithmResearch.RitzQuantumAccess
