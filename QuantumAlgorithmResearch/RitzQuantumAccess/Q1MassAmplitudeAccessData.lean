import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! Actual diagonal amplitude access data.
Correctness, ports, and resources are separate obligations.
No full coordinate conversion or composed Ritz access is asserted. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1MassAmplitudeRootProgram
  q1MassAmplitudeNumeratorProgram q1NodalGreenEntryPrefix q1CosWordProgram

noncomputable def q1MassAmplitudeFamily (N : ℕ) :
    Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.diagonal (fun a => (q1MassAmplitude N a.2 a.1 : ℂ))

def q1MassAmplitudeAccessWidth (N p : ℕ) : ℕ :=
  q1ComputedMeanWires (q1MassAmplitudeProgram N p)

noncomputable def q1MassAmplitudeAccessFrame (N p : ℕ) :
    Matrix (Reg (q1MassAmplitudeAccessWidth N p)) (Q1AliasCoords N) ℂ :=
  (q1ComputedMeanFrame (q1MassAmplitudeProgram N p)).submatrix id
    (fun a => q1NodalGreenInput N a.2.1 a.2.2 a.1)

noncomputable def q1MassAmplitudeAccessSteps (N p : ℕ) :
    List (ReflectionGate (q1MassAmplitudeAccessWidth N p)) :=
  q1ComputedMeanSteps (q1MassAmplitudeProgram N p)

end QuantumAlgorithmResearch.RitzQuantumAccess
