import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenAccess
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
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
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_nodal_green_access_ports :
  ∀ n p : ℕ,
  q1NodalGreenAccessFamilyFrame n p =
    q1NodalQFTLiftAliasFrame n (q1NodalGreenAccessDataWires n p) (fun _ => false) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalGreenAccessNodeFrame n p) :=
  q1_nodal_green_access_ports

private theorem check_q1_nodal_green_frequency_block_encoding :
  ∀ n p : ℕ,
  Qatlib.Concepts.BlockEncoding.BlockEncoding
    (Matrix.diagonal (fun a : Q1AliasCoords (2^n) =>
      (q1NodalGreenScalar (2^n) a.2.1 a.2.2 a.1 : ℂ)))
    (reflectionProgramMatrix (q1NodalGreenAccessFrequencySteps n p))
    (q1NodalGreenAccessFamilyFrame n p) (q1NodalGreenAccessFamilyFrame n p)
    1 (1/(2 : ℝ)^p) :=
  q1_nodal_green_frequency_block_encoding

private theorem check_q1_nodal_green_access_block_encoding :
  ∀ n p : ℕ,
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^n))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps n p))
    (q1NodalGreenAccessNodeFrame n p) (q1NodalGreenAccessNodeFrame n p)
    1 (1/(2 : ℝ)^p) :=
  q1_nodal_green_access_block_encoding

private theorem check_q1_nodal_green_access_resources :
  ∀ n p : ℕ,
  let C := q1NodalGreenEntryNodeBound (2^n) p
  let m := q1NodalGreenEntryThresholdBits p
  let gs := q1NodalGreenAccessSteps n p
  reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalGreenAccessWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧
    GateCount (reflectionCompile gs)=gs.length ∧
    gs.length ≤ 60*C+16*m^2+30*m+1+10*(n+1)^2 ∧
    q1NodalGreenAccessWidth n p ≤ 2*(2^n).size+2+C+(4*m+1) :=
  q1_nodal_green_access_resources

-- Logical high Fourier bits use the two actual alias input wires.
example : (q1NodalGreenAccessDataWires 0 0 ⟨0,by decide⟩).val=2 := rfl
example : (q1NodalGreenAccessDataWires 0 0 ⟨1,by decide⟩).val=3 := rfl
example : (q1NodalGreenAccessDataWires 1 0 ⟨0,by decide⟩).val=0 := rfl
example : (q1NodalGreenAccessDataWires 1 0 ⟨1,by decide⟩).val=4 := rfl
example : (q1NodalGreenAccessDataWires 1 0 ⟨2,by decide⟩).val=2 := rfl
example : (q1NodalGreenAccessDataWires 1 0 ⟨3,by decide⟩).val=5 := rfl
example : (q1NodalGreenAccessDataWires 2 0 ⟨2,by decide⟩).val=6 := rfl
example : (q1NodalGreenAccessDataWires 2 0 ⟨5,by decide⟩).val=7 := rfl
-- The two raw frequency high bits are padding even at n=0.
example : q1NodalGreenInput 1 0 0 (1,1) ⟨0,by decide⟩=false := rfl
example : q1NodalGreenInput 1 0 0 (1,1) ⟨1,by decide⟩=false := rfl

-- Complete sameword circuit against the original assembled reduced Green.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^0))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps 0 3))
    (q1NodalGreenAccessNodeFrame 0 3) (q1NodalGreenAccessNodeFrame 0 3)
    1 (1/8:ℝ) := by
  convert q1_nodal_green_access_block_encoding 0 3 using 1
  norm_num

-- Complete sameword circuit against the original assembled reduced Green.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^1))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps 1 0))
    (q1NodalGreenAccessNodeFrame 1 0) (q1NodalGreenAccessNodeFrame 1 0)
    1 (1:ℝ) := by
  convert q1_nodal_green_access_block_encoding 1 0 using 1
  norm_num

-- Complete sameword circuit against the original assembled reduced Green.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^1))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps 1 8))
    (q1NodalGreenAccessNodeFrame 1 8) (q1NodalGreenAccessNodeFrame 1 8)
    1 (1/256:ℝ) := by
  convert q1_nodal_green_access_block_encoding 1 8 using 1
  norm_num

-- Complete sameword circuit against the original assembled reduced Green.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^2))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps 2 12))
    (q1NodalGreenAccessNodeFrame 2 12) (q1NodalGreenAccessNodeFrame 2 12)
    1 (1/4096:ℝ) := by
  convert q1_nodal_green_access_block_encoding 2 12 using 1
  norm_num

#print axioms q1_nodal_green_access_ports
#print axioms q1_nodal_green_frequency_block_encoding
#print axioms q1_nodal_green_access_block_encoding
#print axioms q1_nodal_green_access_resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
