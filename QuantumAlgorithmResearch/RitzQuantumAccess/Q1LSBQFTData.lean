import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShiftData
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
# Actual LSB-first local Fourier execution data

G102 uses the existing finite LocalQFT source. Each source wire address is
reversed statically, controlled phase expands to three dyadic one-qubit Rz
and two CNOTs, and every original swap expands to three CNOTs. The reverse
adjoint is a second actual word with its own charge. Correctness and resources
are separate obligations.

The model is exact derived-dyadic U(2)+CNOT. These definitions do not claim
fixed H/T/X/CX synthesis, numerical angle production or a full machine clock.
Logical LSB labels read designated physical wires rather than prepare data.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

/-- Static address renaming of one existing finite QFT source instruction.
The repeated-wire cases are total definitions; their legality and semantics
are requested only for members of the existing well-formed QFT source list. -/
noncomputable def q1LSBQFTGateSteps (n : ℕ) :
    LocalQFTGate n → List (ReflectionGate n)
  | .h a => [.inl (Fin.rev a, Hadamard)]
  | .cp a c k neg =>
      [.inl (Fin.rev a, Rz (dyadicPhaseAngle (k+1) neg)),
       .inl (Fin.rev c, Rz (dyadicPhaseAngle (k+1) neg)),
       .inr (Fin.rev a, Fin.rev c),
       .inl (Fin.rev c, Rz (dyadicPhaseAngle (k+1) (!neg))),
       .inr (Fin.rev a, Fin.rev c)]
  | .swap a c =>
      [.inr (Fin.rev a, Fin.rev c),
       .inr (Fin.rev c, Fin.rev a),
       .inr (Fin.rev a, Fin.rev c)]

/-- Actual forward instruction word; no ancilla or global-matrix gate is added. -/
noncomputable def q1LSBQFTSteps (n : ℕ) : List (ReflectionGate n) :=
  (localQFT n).flatMap (q1LSBQFTGateSteps n)

/-- Actual reverse-order adjoint instruction word, charged independently. -/
noncomputable def q1LSBQFTAdjointSteps (n : ℕ) : List (ReflectionGate n) :=
  reflectionAdjoint (q1LSBQFTSteps n)

/-- The exact number of one-qubit/CNOT primitive instructions in one direction. -/
def q1LSBQFTGateBudget (n : ℕ) : ℕ :=
  n + 5*(n*(n-1)/2) + 3*(n/2)

/-- Read the physical wires with the existing LSB-first numeric convention. -/
def q1LSBQFTIndex (n : ℕ) (x : Reg n) : Fin (2^n) :=
  bitVecEquiv n (fun i => x (Fin.rev i))

/-- The full positive-sign Fourier matrix in the actual LSB physical basis. -/
noncomputable def q1LSBQFTTarget (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  fun x y => QFTMatrix (2^n) (q1LSBQFTIndex n x) (q1LSBQFTIndex n y)

end QuantumAlgorithmResearch.RitzQuantumAccess
