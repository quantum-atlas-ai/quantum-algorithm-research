import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlConstants
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlRotation
import QuantumAlgorithmResearch.DenseHistory.TaylorKnownExtraction
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Phase-sensitive controls and a complete original-cut consumer of the
actually extracted known instruction word. New AND work is clean only in
the controlled-T theorem; the controlled-H spectator is arbitrary.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryFiniteKnownControlRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Matrix.Norms.L2Operator

-- The negative-identity phase is relative to the external control. Its
-- actual finite implementation is Z on that control, not global identity.
example {N : ℕ} (c t : Fin N) (hct : c≠t) (b : ℕ) :
    FiniteKnownControlRotation.wordMatrix
      (FiniteKnownControlRotation.word c t ((-1:ℚ),0) b)=wireGate N c PauliZ :=
  FiniteKnownControlRotation.minus_identity_matrix c t hct b

-- Both signs are negative: the same finite input, not an ancestral ideal
-- probability node, is the target of this complete physical operator bound.
example (b : ℕ) :
    ‖FiniteKnownControlRotation.wordMatrix
        (FiniteKnownControlRotation.word (0 : Fin 2) 1 ((-3/5:ℚ),(-4/5:ℚ)) b)-
      FiniteKnownControlRotation.controlledMatrix (0 : Fin 2) 1
        (TaylorTreeRotation.realRotation ((-3/5:ℚ),(-4/5:ℚ)))‖≤4/(2:ℝ)^b :=
  FiniteKnownControlRotation.word_error 0 1 (by decide) _ b (by norm_num)

-- CH retains an arbitrary third wire, including its entanglement.
example : relabelGate FiniteKnownControlConstants.readEquiv
      (FiniteKnownControlConstants.matrix FiniteKnownControlConstants.controlledH)=
    controlOracle (TensorGate Hadamard (1 : Matrix Bool Bool ℂ)) :=
  FiniteKnownControlConstants.controlledH_matrix

-- CT/Tadj restore the newly initialized AND wire for arbitrary old vectors.
example (adjoint : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool)) :
    Run 1 (reflectionCompile ((FiniteKnownControlConstants.controlledT adjoint).map
      TaylorFiniteInstructions.interpret)) (FiniteKnownControlConstants.cleanEmbed ψ)=
    FiniteKnownControlConstants.cleanEmbed
      (ApplyGate (controlOracle (if adjoint then tGateAdj else tGate)) ψ) :=
  FiniteKnownControlConstants.controlledT_clean_coherent adjoint ψ

-- Extraction produces an actual ordinary finite word on the same full
-- physical layout. No source, corner, scale or norm certificate is supplied.
example (n R : ℕ) (hRn : R≤n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (reflectionProgramMatrix ((TaylorKnownExtraction.pauliInstructions n R hRn T s h J).map
          TaylorFiniteInstructions.interpret) *ᵥ
        PauliFiniteInputEvolution.embedState n R hRn T s h J ψ-
        PauliFiniteInputEvolution.embedState n R hRn T s h J
          (hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T:ℝ) *ᵥ ψ))‖≤
      (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ :=
  TaylorKnownExtraction.pauli_original_hamiltonian_consumer n R hRn T s h J ψ

end QuantumAlgorithmResearchTests.DenseHistoryFiniteKnownControlRegression
