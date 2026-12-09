import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassOriginalAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassOriginalComplexity
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram
  q1MassFreshDSteps q1MassFreshJSteps

private theorem check_q1_mass_original_access_ports :
∀ n p : ℕ,
  q1MassOriginalDFrame n p = q1MassFreshDFrame n p *
    (q1MassCoordinateAliasToFine (2^n))ᴴ ∧
  q1MassOriginalJLeftFrame n p = q1MassFreshJFamilyFrame n p *
    (q1MassCoordinateAliasToFine (2^n))ᴴ ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassOriginalDFrame n p) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassOriginalJLeftFrame n p) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJRightFrame n p) ∧
  (∀ x i, q1MassOriginalDFrame n p x i = Qatlib.Foundations.PureStateMath.Ket (q1MassOriginalDWord n p i) x) ∧
  (∀ x i, q1MassOriginalJLeftFrame n p x i = Qatlib.Foundations.PureStateMath.Ket (q1MassOriginalJLeftWord n p i) x) ∧
  (∀ x a, q1MassFreshJRightFrame n p x a = Qatlib.Foundations.PureStateMath.Ket (q1MassOriginalJRightWord n p a) x) :=
  q1_mass_original_access_ports

private theorem check_q1_mass_original_access_block_encodings :
∀ n p : ℕ,
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicRitz2D (2^n))
    (reflectionProgramMatrix (q1MassFreshDSteps n p))
    (q1MassOriginalDFrame n p) (q1MassOriginalDFrame n p)
    (128*q1RitzMeshScale (2^n)) (q1RitzMeshScale (2^n)/(2:ℝ)^p) ∧
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassNewNodeRitzLift (2^n))
    (reflectionProgramMatrix (q1MassFreshJSteps n p))
    (q1MassOriginalJLeftFrame n p) (q1MassFreshJRightFrame n p)
    (128*q1NodalNewNodeMesh (2^n)) (q1NodalNewNodeMesh (2^n)/(2:ℝ)^p) :=
  q1_mass_original_access_block_encodings

-- Actual physical data wires retain the integer frequency bits, even after
-- nesting into the larger old workspace and all fresh banks.
private theorem original_D_bit (n p : ℕ) (i : Fin (2*2^n) × Fin (2*2^n))
    (b : Fin (q1NodalQFTWidth n)) :
    q1MassOriginalDWord n p i
      (q1MassFreshDOldMap n p (q1NodalDirectAccessDataWires n (p+1) b))=
      q1NodalQFTNodeWord n i b := by
  rw [q1MassOriginalDWord,(wire_context_extend _ _ _ _).1,
    (wire_context_extend _ _ _ _).1]
private theorem original_J_bit (n p : ℕ) (i : Fin (2*2^n) × Fin (2*2^n))
    (b : Fin (q1NodalQFTWidth n)) :
    q1MassOriginalJLeftWord n p i
      (q1MassFreshJOldMap n p (q1NodalNewNodeAccessFineWires n (p+1) b))=
      q1NodalQFTNodeWord n i b := by
  rw [q1MassOriginalJLeftWord,(wire_context_extend _ _ _ _).1,
    (wire_context_extend _ _ _ _).1]

-- The smallest physical grid keeps different D and rectangular-J mesh scales.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicRitz2D 1)
    (reflectionProgramMatrix (q1MassFreshDSteps 0 0))
    (q1MassOriginalDFrame 0 0) (q1MassOriginalDFrame 0 0) 32 (1/4) := by
  convert (q1_mass_original_access_block_encodings 0 0).1 using 1 <;>
    norm_num [q1RitzMeshScale]
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassNewNodeRitzLift 1)
    (reflectionProgramMatrix (q1MassFreshJSteps 0 0))
    (q1MassOriginalJLeftFrame 0 0) (q1MassFreshJRightFrame 0 0) 64 (1/2) := by
  convert (q1_mass_original_access_block_encodings 0 0).2 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

#print axioms q1_mass_original_access_ports
#print axioms q1_mass_original_access_block_encodings
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
