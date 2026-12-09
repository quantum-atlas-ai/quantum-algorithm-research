import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeAccess
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1MassAmplitudeRootProgram
  q1MassAmplitudeNumeratorProgram q1NodalGreenEntryPrefix q1CosWordProgram

private theorem check_q1_mass_amplitude_access_ports :
∀ (N : ℕ) [NeZero N] (p : ℕ),
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassAmplitudeAccessFrame N p) ∧
  (q1MassAmplitudeAccessFrame N p)ᴴ *
    reflectionProgramMatrix (q1MassAmplitudeAccessSteps N p) *
      q1MassAmplitudeAccessFrame N p =
    Matrix.diagonal (fun a : Q1AliasCoords N =>
      (q1ComparisonValue (q1MassAmplitudeThresholdBits p)
        (q1MassAmplitudeResult N p (q1NodalGreenInput N a.2.1 a.2.2 a.1)) : ℂ)) :=
  q1_mass_amplitude_access_ports

private theorem check_q1_mass_amplitude_access_block_encoding :
∀ (N : ℕ) [NeZero N] (p : ℕ),
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily N)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps N p))
    (q1MassAmplitudeAccessFrame N p) (q1MassAmplitudeAccessFrame N p)
    1 (1/(2 : ℝ)^p) :=
  q1_mass_amplitude_access_block_encoding

private theorem check_q1_mass_amplitude_access_resources :
∀ (N p : ℕ),
  let C := q1MassAmplitudeNodeBound N p
  let m := q1MassAmplitudeThresholdBits p
  let gs := q1MassAmplitudeAccessSteps N p
  reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassAmplitudeAccessWidth N p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
    gs.length ≤ 60*C+16*m^2+30*m+1 ∧
    q1MassAmplitudeAccessWidth N p ≤ 2*N.size+2+C+(4*m+1) :=
  q1_mass_amplitude_access_resources

-- A computational-basis input port: no mass map or frequency rotation.
example (N p : ℕ) (a : Q1AliasCoords N) :
    q1MassAmplitudeAccessFrame N p
      (q1ComputedMeanInput (q1MassAmplitudeProgram N p)
        (q1NodalGreenInput N a.2.1 a.2.2 a.1)) a=1 := by
  simp only [q1MassAmplitudeAccessFrame,Matrix.submatrix_apply,q1ComputedMeanFrame,
    id_eq,ite_true]

-- The WHOLE actual compute/mean/uncompute word has no cross-frequency entry.
example (N : ℕ) [NeZero N] (p : ℕ) (a b : Q1AliasCoords N) (hab : a≠b) :
    ((q1MassAmplitudeAccessFrame N p)ᴴ*
      reflectionProgramMatrix (q1MassAmplitudeAccessSteps N p)*
        q1MassAmplitudeAccessFrame N p) a b=0 := by
  rw [(q1_mass_amplitude_access_ports N p).2]
  simp [hab]

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 1)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 1 0))
    (q1MassAmplitudeAccessFrame 1 0) (q1MassAmplitudeAccessFrame 1 0)
    1 (1/(2:ℝ)^0) := q1_mass_amplitude_access_block_encoding 1 0
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 1 0))=
    (q1MassAmplitudeAccessSteps 1 0).length ∧
    (q1MassAmplitudeAccessSteps 1 0).length ≤
      60*q1MassAmplitudeNodeBound 1 0+16*(q1MassAmplitudeThresholdBits 0)^2+
        30*q1MassAmplitudeThresholdBits 0+1 ∧
    q1MassAmplitudeAccessWidth 1 0≤
      2*Nat.size 1+2+q1MassAmplitudeNodeBound 1 0+
        (4*q1MassAmplitudeThresholdBits 0+1) := by
  have hs := q1_mass_amplitude_access_resources 1 0
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 1)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 1 8))
    (q1MassAmplitudeAccessFrame 1 8) (q1MassAmplitudeAccessFrame 1 8)
    1 (1/(2:ℝ)^8) := q1_mass_amplitude_access_block_encoding 1 8
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 1 8))=
    (q1MassAmplitudeAccessSteps 1 8).length ∧
    (q1MassAmplitudeAccessSteps 1 8).length ≤
      60*q1MassAmplitudeNodeBound 1 8+16*(q1MassAmplitudeThresholdBits 8)^2+
        30*q1MassAmplitudeThresholdBits 8+1 ∧
    q1MassAmplitudeAccessWidth 1 8≤
      2*Nat.size 1+2+q1MassAmplitudeNodeBound 1 8+
        (4*q1MassAmplitudeThresholdBits 8+1) := by
  have hs := q1_mass_amplitude_access_resources 1 8
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 1)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 1 12))
    (q1MassAmplitudeAccessFrame 1 12) (q1MassAmplitudeAccessFrame 1 12)
    1 (1/(2:ℝ)^12) := q1_mass_amplitude_access_block_encoding 1 12
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 1 12))=
    (q1MassAmplitudeAccessSteps 1 12).length ∧
    (q1MassAmplitudeAccessSteps 1 12).length ≤
      60*q1MassAmplitudeNodeBound 1 12+16*(q1MassAmplitudeThresholdBits 12)^2+
        30*q1MassAmplitudeThresholdBits 12+1 ∧
    q1MassAmplitudeAccessWidth 1 12≤
      2*Nat.size 1+2+q1MassAmplitudeNodeBound 1 12+
        (4*q1MassAmplitudeThresholdBits 12+1) := by
  have hs := q1_mass_amplitude_access_resources 1 12
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 3)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 3 0))
    (q1MassAmplitudeAccessFrame 3 0) (q1MassAmplitudeAccessFrame 3 0)
    1 (1/(2:ℝ)^0) := q1_mass_amplitude_access_block_encoding 3 0
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 3 0))=
    (q1MassAmplitudeAccessSteps 3 0).length ∧
    (q1MassAmplitudeAccessSteps 3 0).length ≤
      60*q1MassAmplitudeNodeBound 3 0+16*(q1MassAmplitudeThresholdBits 0)^2+
        30*q1MassAmplitudeThresholdBits 0+1 ∧
    q1MassAmplitudeAccessWidth 3 0≤
      2*Nat.size 3+2+q1MassAmplitudeNodeBound 3 0+
        (4*q1MassAmplitudeThresholdBits 0+1) := by
  have hs := q1_mass_amplitude_access_resources 3 0
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 3)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 3 8))
    (q1MassAmplitudeAccessFrame 3 8) (q1MassAmplitudeAccessFrame 3 8)
    1 (1/(2:ℝ)^8) := q1_mass_amplitude_access_block_encoding 3 8
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 3 8))=
    (q1MassAmplitudeAccessSteps 3 8).length ∧
    (q1MassAmplitudeAccessSteps 3 8).length ≤
      60*q1MassAmplitudeNodeBound 3 8+16*(q1MassAmplitudeThresholdBits 8)^2+
        30*q1MassAmplitudeThresholdBits 8+1 ∧
    q1MassAmplitudeAccessWidth 3 8≤
      2*Nat.size 3+2+q1MassAmplitudeNodeBound 3 8+
        (4*q1MassAmplitudeThresholdBits 8+1) := by
  have hs := q1_mass_amplitude_access_resources 3 8
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 3)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 3 12))
    (q1MassAmplitudeAccessFrame 3 12) (q1MassAmplitudeAccessFrame 3 12)
    1 (1/(2:ℝ)^12) := q1_mass_amplitude_access_block_encoding 3 12
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 3 12))=
    (q1MassAmplitudeAccessSteps 3 12).length ∧
    (q1MassAmplitudeAccessSteps 3 12).length ≤
      60*q1MassAmplitudeNodeBound 3 12+16*(q1MassAmplitudeThresholdBits 12)^2+
        30*q1MassAmplitudeThresholdBits 12+1 ∧
    q1MassAmplitudeAccessWidth 3 12≤
      2*Nat.size 3+2+q1MassAmplitudeNodeBound 3 12+
        (4*q1MassAmplitudeThresholdBits 12+1) := by
  have hs := q1_mass_amplitude_access_resources 3 12
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 4)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 4 0))
    (q1MassAmplitudeAccessFrame 4 0) (q1MassAmplitudeAccessFrame 4 0)
    1 (1/(2:ℝ)^0) := q1_mass_amplitude_access_block_encoding 4 0
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 4 0))=
    (q1MassAmplitudeAccessSteps 4 0).length ∧
    (q1MassAmplitudeAccessSteps 4 0).length ≤
      60*q1MassAmplitudeNodeBound 4 0+16*(q1MassAmplitudeThresholdBits 0)^2+
        30*q1MassAmplitudeThresholdBits 0+1 ∧
    q1MassAmplitudeAccessWidth 4 0≤
      2*Nat.size 4+2+q1MassAmplitudeNodeBound 4 0+
        (4*q1MassAmplitudeThresholdBits 0+1) := by
  have hs := q1_mass_amplitude_access_resources 4 0
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 4)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 4 8))
    (q1MassAmplitudeAccessFrame 4 8) (q1MassAmplitudeAccessFrame 4 8)
    1 (1/(2:ℝ)^8) := q1_mass_amplitude_access_block_encoding 4 8
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 4 8))=
    (q1MassAmplitudeAccessSteps 4 8).length ∧
    (q1MassAmplitudeAccessSteps 4 8).length ≤
      60*q1MassAmplitudeNodeBound 4 8+16*(q1MassAmplitudeThresholdBits 8)^2+
        30*q1MassAmplitudeThresholdBits 8+1 ∧
    q1MassAmplitudeAccessWidth 4 8≤
      2*Nat.size 4+2+q1MassAmplitudeNodeBound 4 8+
        (4*q1MassAmplitudeThresholdBits 8+1) := by
  have hs := q1_mass_amplitude_access_resources 4 8
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 4)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 4 12))
    (q1MassAmplitudeAccessFrame 4 12) (q1MassAmplitudeAccessFrame 4 12)
    1 (1/(2:ℝ)^12) := q1_mass_amplitude_access_block_encoding 4 12
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 4 12))=
    (q1MassAmplitudeAccessSteps 4 12).length ∧
    (q1MassAmplitudeAccessSteps 4 12).length ≤
      60*q1MassAmplitudeNodeBound 4 12+16*(q1MassAmplitudeThresholdBits 12)^2+
        30*q1MassAmplitudeThresholdBits 12+1 ∧
    q1MassAmplitudeAccessWidth 4 12≤
      2*Nat.size 4+2+q1MassAmplitudeNodeBound 4 12+
        (4*q1MassAmplitudeThresholdBits 12+1) := by
  have hs := q1_mass_amplitude_access_resources 4 12
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 8)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 8 0))
    (q1MassAmplitudeAccessFrame 8 0) (q1MassAmplitudeAccessFrame 8 0)
    1 (1/(2:ℝ)^0) := q1_mass_amplitude_access_block_encoding 8 0
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 8 0))=
    (q1MassAmplitudeAccessSteps 8 0).length ∧
    (q1MassAmplitudeAccessSteps 8 0).length ≤
      60*q1MassAmplitudeNodeBound 8 0+16*(q1MassAmplitudeThresholdBits 0)^2+
        30*q1MassAmplitudeThresholdBits 0+1 ∧
    q1MassAmplitudeAccessWidth 8 0≤
      2*Nat.size 8+2+q1MassAmplitudeNodeBound 8 0+
        (4*q1MassAmplitudeThresholdBits 0+1) := by
  have hs := q1_mass_amplitude_access_resources 8 0
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 8)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 8 8))
    (q1MassAmplitudeAccessFrame 8 8) (q1MassAmplitudeAccessFrame 8 8)
    1 (1/(2:ℝ)^8) := q1_mass_amplitude_access_block_encoding 8 8
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 8 8))=
    (q1MassAmplitudeAccessSteps 8 8).length ∧
    (q1MassAmplitudeAccessSteps 8 8).length ≤
      60*q1MassAmplitudeNodeBound 8 8+16*(q1MassAmplitudeThresholdBits 8)^2+
        30*q1MassAmplitudeThresholdBits 8+1 ∧
    q1MassAmplitudeAccessWidth 8 8≤
      2*Nat.size 8+2+q1MassAmplitudeNodeBound 8 8+
        (4*q1MassAmplitudeThresholdBits 8+1) := by
  have hs := q1_mass_amplitude_access_resources 8 8
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily 8)
    (reflectionProgramMatrix (q1MassAmplitudeAccessSteps 8 12))
    (q1MassAmplitudeAccessFrame 8 12) (q1MassAmplitudeAccessFrame 8 12)
    1 (1/(2:ℝ)^12) := q1_mass_amplitude_access_block_encoding 8 12
example : GateCount (reflectionCompile (q1MassAmplitudeAccessSteps 8 12))=
    (q1MassAmplitudeAccessSteps 8 12).length ∧
    (q1MassAmplitudeAccessSteps 8 12).length ≤
      60*q1MassAmplitudeNodeBound 8 12+16*(q1MassAmplitudeThresholdBits 12)^2+
        30*q1MassAmplitudeThresholdBits 12+1 ∧
    q1MassAmplitudeAccessWidth 8 12≤
      2*Nat.size 8+2+q1MassAmplitudeNodeBound 8 12+
        (4*q1MassAmplitudeThresholdBits 12+1) := by
  have hs := q1_mass_amplitude_access_resources 8 12
  exact ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

#print axioms q1_mass_amplitude_access_ports
#print axioms q1_mass_amplitude_access_block_encoding
#print axioms q1_mass_amplitude_access_resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
