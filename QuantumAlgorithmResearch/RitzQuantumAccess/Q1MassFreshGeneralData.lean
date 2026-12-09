import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshBankData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccessGeneralData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
# Two actual mass banks around the direct frequency word at every grid size

The complete old workspace is retained. Each of the two mass calls has its
own auxiliary bank; they share only the original frequency and alias inputs.
The original entry precision is p+1 and both actual mass precisions are p+6.
These are frequency-family ports, with no literal fine-label packing claim.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram

def q1MassFreshGeneralWidth (N p : ℕ) : ℕ :=
  q1MassFreshWidth N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2

def q1MassFreshGeneralOldMap (N p : ℕ) :
    Fin (q1NodalDirectFrequencyWidth N (p+1)) ↪ Fin (q1MassFreshGeneralWidth N p) :=
  q1MassFreshOldMap N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2

def q1MassFreshGeneralMassMap (N p : ℕ) (bank : Fin 2) :
    Fin (q1MassAmplitudeAccessWidth N (p+6)) ↪ Fin (q1MassFreshGeneralWidth N p) :=
  q1MassFreshMassMap N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2
    (by
      dsimp only [q1NodalDirectFrequencyWidth,q1ComputedMeanWires,q1FrequencyRitzInputWidth]
      omega) bank

noncomputable def q1MassFreshGeneralMassSteps (N p : ℕ) (bank : Fin 2) :
    List (ReflectionGate (q1MassFreshGeneralWidth N p)) :=
  (q1MassAmplitudeAccessSteps N (p+6)).map
    (knownWireGateMap (q1MassFreshGeneralMassMap N p bank))

noncomputable def q1MassFreshGeneralSteps (N p : ℕ) :
    List (ReflectionGate (q1MassFreshGeneralWidth N p)) :=
  q1MassFreshGeneralMassSteps N p 0 ++
    (q1NodalDirectFrequencySteps N (p+1)).map
      (knownWireGateMap (q1MassFreshGeneralOldMap N p)) ++
        q1MassFreshGeneralMassSteps N p 1

noncomputable def q1MassFreshGeneralFrame (N p : ℕ) :
    Matrix (Reg (q1MassFreshGeneralWidth N p)) (Q1AliasCoords N) ℂ :=
  q1MassFreshFrame (q1MassFreshGeneralOldMap N p) (q1NodalDirectFrequencyFrame N (p+1))

noncomputable def q1MassFreshGeneralTarget (N : ℕ) [NeZero N] :
    Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  q1MassAmplitudeFamily N * q1NodalRationalRitzFamily N * q1MassAmplitudeFamily N

end QuantumAlgorithmResearch.RitzQuantumAccess
