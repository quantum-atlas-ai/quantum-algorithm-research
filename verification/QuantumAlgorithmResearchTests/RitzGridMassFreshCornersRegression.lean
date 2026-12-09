import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshCorners
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.Execution.WorkspaceCP
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram
  q1MassFreshDSteps q1MassFreshJSteps

private theorem check_q1_mass_fresh_exact_corners :
∀ n p : ℕ,
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshDFrame n p) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJFamilyFrame n p) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJRightFrame n p) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshDFrame n p)
    (reflectionProgramMatrix (q1MassFreshDSteps n p)) (q1MassFreshDFrame n p) =
      q1MassFreshMeanDiagonal (2^n) (p+6) *
        Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectAccessFamilyFrame n (p+1))
          (reflectionProgramMatrix (q1NodalDirectAccessFrequencySteps n (p+1)))
          (q1NodalDirectAccessFamilyFrame n (p+1)) *
        q1MassFreshMeanDiagonal (2^n) (p+6) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshJFamilyFrame n p)
    (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p) =
      q1MassFreshMeanDiagonal (2^n) (p+4) *
        Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n (p+1))
          (reflectionProgramMatrix (q1MassFreshJOldSteps n p))
          (q1NodalNewNodeAccessRightFrame n (p+1)) :=
  q1_mass_fresh_exact_corners

private def firstAux (N r : ℕ) : Fin (q1MassAmplitudeAccessWidth N r) :=
  ⟨2*N.size+2,by
    change 2*N.size+2 < (2*N.size+2)+(q1MassAmplitudeProgram N r).nodes+
      (4*q1MassAmplitudeThresholdBits r+1)
    omega⟩

-- The first auxiliary really starts in the chosen new physical bank.
private theorem first_aux_map (N r W0 banks : ℕ) (h0 : 2*N.size+4≤W0)
    (b : Fin banks) :
    (q1MassFreshMassMap N r W0 banks h0 b (firstAux N r)).val=
      W0+b.val*q1MassFreshAux N r := by
  dsimp only [q1MassFreshMassMap,Function.Embedding.coeFn_mk,firstAux]
  split_ifs <;> dsimp only <;> omega

example (N r W0 : ℕ) (h0 : 2*N.size+4≤W0) :
    (q1MassFreshMassMap N r W0 2 h0 0 (firstAux N r)).val=W0 ∧
    (q1MassFreshMassMap N r W0 2 h0 1 (firstAux N r)).val=W0+q1MassFreshAux N r := by
  constructor
  · simpa using first_aux_map N r W0 2 h0 0
  · simpa using first_aux_map N r W0 2 h0 1

-- Actual chronology pays two complete mass words for D and only one for J.
example (n p : ℕ) : (q1MassFreshDSteps n p).length=
    2*(q1MassAmplitudeAccessSteps (2^n) (p+6)).length+
      (q1NodalDirectAccessFrequencySteps n (p+1)).length := by
  simp only [q1MassFreshDSteps,q1MassFreshDMassSteps,List.length_append,List.length_map]
  omega
example (n p : ℕ) : (q1MassFreshJSteps n p).length=
    (q1MassFreshJOldSteps n p).length+(q1MassAmplitudeAccessSteps (2^n) (p+4)).length := by
  simp only [q1MassFreshJSteps,q1MassFreshJMassSteps,List.length_append,List.length_map]

-- All three literal ports stay isometric at the smallest grid and low precision.
example : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshDFrame 0 0) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJFamilyFrame 0 0) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJRightFrame 0 0) := by
  have h := q1_mass_fresh_exact_corners 0 0
  exact ⟨h.1,h.2.1,h.2.2.1⟩

#print axioms q1_mass_fresh_exact_corners
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
