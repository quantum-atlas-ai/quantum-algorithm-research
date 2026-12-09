import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual paid control of the actual environment-prefix Pauli evolution word.
The data/environment branches may each be arbitrarily entangled. The true
initial frame is exactly Environment.environmentFrame, and only the new
controller AND scratch is additionally set to zero. No environment bit is
initialized and no approximation is asserted on arbitrary dirty old work.

The final comparison is to originalCut evolution tensor identity on the
environment, on the same Fenv in both branches. Both forward and literal
inverse errors are 2^-s + 4*rotationCount(actual prefix word)/2^b. The old
packet, kappa and base precision s (total-evolution precision s+1)
are unchanged in this API.
All generic combination/inverse lemmas are consumed from the public controlled
module, and their hypotheses are discharged by the actual environment word,
its proved frame isometry and its proved original-target output theorem.

Gate charges retain every original known instruction, the full paid control
expansion and its literal inverse. No density-state preparation, diamond norm,
signal circuit, AE or fixed-alphabet compiler is supplied.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEnvironment

open Matrix TaylorFiniteInstructions
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev oldWidth (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ) (h J : ℕ → ℚ) :=
  PauliFiniteEnvironmentEvolution.oldWidth n R hRn T s h J + e

/-- The actual emitted prefix word, not an abstract environment oracle. -/
def oldInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (oldWidth n R hRn T s e h J)) :=
  PauliFiniteEnvironmentEvolution.instructions n R hRn T s e h J

def instructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e b : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (oldWidth n R hRn T s e h J + 2)) :=
  FiniteKnownControlWord.controlWord (oldInstructions n R hRn T s e h J) b

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e b : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (oldWidth n R hRn T s e h J + 2)) :=
  wordAdjoint (instructions n R hRn T s e b h J)

noncomputable def target (n R : ℕ) (T : ℚ) (e : ℕ) (h J : ℕ → ℚ) :
    Matrix (Reg n × Reg e) (Reg n × Reg e) ℂ :=
  TensorGate (PauliFiniteEnvironmentEvolution.target n R T h J)
    (1 : Matrix (Reg e) (Reg e) ℂ)

theorem oldInstructions_legal (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) : reflectionLegal ((oldInstructions n R hRn T s e h J).map interpret) :=
  (PauliFiniteEnvironmentEvolution.resources n R hRn T s e h J).1

theorem oldInstructions_unitary (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) :
    FiniteKnownControlWord.matrix (oldInstructions n R hRn T s e h J) ∈
      Matrix.unitaryGroup (Reg (oldWidth n R hRn T s e h J)) ℂ :=
  reflectionProgramMatrix_unitary _ (oldInstructions_legal n R hRn T s e h J)

theorem target_unitary (n R : ℕ) (T : ℚ) (e : ℕ) (h J : ℕ → ℚ) :
    target n R T e h J ∈ Matrix.unitaryGroup (Reg n × Reg e) ℂ :=
  tensorGate_unitary
    (hamiltonianEvolution_unitary (PauliFiniteInputEvolution.originalCut_hermitian n R h J) (T : ℝ))
    (Submonoid.one_mem _)

/-- Every hypothesis comes from the same actual environment-prefix program. -/
theorem old_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (oldInstructions n R hRn T s e h J) *ᵥ
          (PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J *ᵥ Ψ) -
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J *ᵥ
          (target n R T e h J *ᵥ Ψ))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec Ψ‖ := by
  simpa only [FiniteKnownControlWord.matrix, oldInstructions, target] using
    PauliFiniteEnvironmentEvolution.original_output_error n R hRn T s e h J Ψ

theorem old_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    ‖toEuclidean_fromVec
      ((FiniteKnownControlWord.matrix (oldInstructions n R hRn T s e h J))ᴴ *ᵥ
          (PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J *ᵥ Ψ) -
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J *ᵥ
          ((target n R T e h J)ᴴ *ᵥ Ψ))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec Ψ‖ :=
  PauliFiniteControlledEvolution.inverse_old_error _ _ _
    (oldInstructions_unitary n R hRn T s e h J) (target_unitary n R T e h J) _
    (old_output_error n R hRn T s e h J) Ψ

/-- Real Fenv on both coherent branches, followed by the same actual J.
The environment inside either branch is arbitrary, with no product assumption. -/
noncomputable def inputState (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) (Ψ0 Ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth n R hRn T s e h J + 2)) :=
  FiniteKnownControlWord.cleanFrame (oldWidth n R hRn T s e h J) *ᵥ
    PauliFiniteControlledEvolution.outerPair (oldWidth n R hRn T s e h J)
      (PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J *ᵥ Ψ0)
      (PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J *ᵥ Ψ1)

set_option maxHeartbeats 800000 in
/-- Full physical output on any coherent outer/data/environment input in the
actual Fenv frame, with the original same-n cut and environment identity. -/
theorem original_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e b : ℕ)
    (h J : ℕ → ℚ) (Ψ0 Ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn T s e b h J) *ᵥ
          inputState n R hRn T s e h J Ψ0 Ψ1 -
        inputState n R hRn T s e h J Ψ0 (target n R T e h J *ᵥ Ψ1))‖ ≤
      (1 / (2 : ℝ) ^ s +
        4 * (FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s e h J) : ℝ) /
          (2 : ℝ) ^ b) * ‖toEuclidean_fromVec (PauliFiniteControlledEvolution.pairState Ψ0 Ψ1)‖ :=
  PauliFiniteControlledEvolution.controlled_error_of_old_error
    (oldInstructions n R hRn T s e h J) b (oldInstructions_legal n R hRn T s e h J)
    (PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J)
    (PauliFiniteEnvironmentEvolution.environmentFrame_isometry n R hRn T s e h J)
    (target n R T e h J) _ (by positivity) (old_output_error n R hRn T s e h J) Ψ0 Ψ1

set_option maxHeartbeats 800000 in
/-- Literal inverse of this same actual emitted controller, with no reset
of approximate old work and no new inverse-generation approximation. -/
theorem original_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e b : ℕ)
    (h J : ℕ → ℚ) (Ψ0 Ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn T s e b h J) *ᵥ
          inputState n R hRn T s e h J Ψ0 Ψ1 -
        inputState n R hRn T s e h J Ψ0 ((target n R T e h J)ᴴ *ᵥ Ψ1))‖ ≤
      (1 / (2 : ℝ) ^ s +
        4 * (FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s e h J) : ℝ) /
          (2 : ℝ) ^ b) * ‖toEuclidean_fromVec (PauliFiniteControlledEvolution.pairState Ψ0 Ψ1)‖ :=
  PauliFiniteControlledEvolution.inverse_controlled_error_of_old_error
    (oldInstructions n R hRn T s e h J) b (oldInstructions_legal n R hRn T s e h J)
    (PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J)
    (PauliFiniteEnvironmentEvolution.environmentFrame_isometry n R hRn T s e h J)
    (target n R T e h J)ᴴ _ (by positivity) (old_inverse_output_error n R hRn T s e h J) Ψ0 Ψ1

/-- Appending the environment does not multiply the original gate charge. -/
theorem oldInstructions_length (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) :
    (oldInstructions n R hRn T s e h J).length =
      adjointGateCount (TaylorQueryInstructions.compile
        (PauliFiniteInputEvolution.instructions n R hRn T s h J)) :=
  (PauliFiniteEnvironmentEvolution.resources n R hRn T s e h J).2.1.trans
    (TaylorKnownExtraction.pauli_length n R hRn T s h J)

theorem resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e b : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((instructions n R hRn T s e b h J).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn T s e b h J).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((instructions n R hRn T s e b h J).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  have hh := FiniteKnownControlWhole.physical_resources (oldInstructions n R hRn T s e h J) b
  simpa only [instructions, oldInstructions_length] using hh

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e b : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((inverseInstructions n R hRn T s e b h J).map interpret) ∧
      (inverseInstructions n R hRn T s e b h J).length = (instructions n R hRn T s e b h J).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn T s e b h J).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn T s e b h J).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  have hh := FiniteKnownControlWhole.physical_inverse_resources (oldInstructions n R hRn T s e h J) b
  simpa only [inverseInstructions, instructions, oldInstructions_length] using hh

theorem inverse_matrix (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e b : ℕ) (h J : ℕ → ℚ) :
    FiniteKnownControlWord.matrix (inverseInstructions n R hRn T s e b h J) =
      (FiniteKnownControlWord.matrix (instructions n R hRn T s e b h J))ᴴ :=
  FiniteKnownControlWord.matrix_wordAdjoint _ (resources n R hRn T s e b h J).1

end QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEnvironment
