import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccess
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
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_nodal_direct_access_ports :
  ∀ n p : ℕ,
  q1NodalDirectAccessFamilyFrame n p =
    q1NodalQFTLiftAliasFrame n (q1NodalDirectAccessDataWires n p) (fun _ => false) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalDirectAccessNodeFrame n p) :=
  q1_nodal_direct_access_ports

private theorem check_q1_nodal_direct_frequency_block_encoding :
  ∀ n p : ℕ,
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily (2^n))
    (reflectionProgramMatrix (q1NodalDirectAccessFrequencySteps n p))
    (q1NodalDirectAccessFamilyFrame n p) (q1NodalDirectAccessFamilyFrame n p)
    128 (1/(2 : ℝ)^p) :=
  q1_nodal_direct_frequency_block_encoding

private theorem check_q1_nodal_direct_access_block_encoding :
  ∀ n p : ℕ,
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^n))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps n p))
    (q1NodalDirectAccessNodeFrame n p) (q1NodalDirectAccessNodeFrame n p)
    (128*q1RitzMeshScale (2^n)) (q1RitzMeshScale (2^n)/(2 : ℝ)^p) :=
  q1_nodal_direct_access_block_encoding

private theorem check_q1_nodal_direct_access_resources :
  ∀ n p : ℕ,
  let C := q1NodalDirectEntryNodeBound (2^n) p
  let m := q1NodalDirectEntryThresholdBits p
  let gs := q1NodalDirectAccessSteps n p
  reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalDirectAccessWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧
    GateCount (reflectionCompile gs)=gs.length ∧
    gs.length ≤ 60*C+16*m^2+30*m+11+10*(n+1)^2 ∧
    q1NodalDirectAccessWidth n p ≤ 2*(2^n).size+4+C+(4*m+1) :=
  q1_nodal_direct_access_resources


-- The actual transform addresses the tail's column labels. The two extra
-- frequency high bits remain separate zero spectators, including n=0.
example : (q1NodalDirectAccessDataWires 0 0 ⟨0,by decide⟩).val=4 := rfl
example : (q1NodalDirectAccessDataWires 0 0 ⟨1,by decide⟩).val=5 := rfl
example : (q1NodalDirectAccessDataWires 1 0 ⟨0,by decide⟩).val=0 := rfl
example : (q1NodalDirectAccessDataWires 1 0 ⟨1,by decide⟩).val=6 := rfl
example : (q1NodalDirectAccessDataWires 1 0 ⟨2,by decide⟩).val=2 := rfl
example : (q1NodalDirectAccessDataWires 1 0 ⟨3,by decide⟩).val=7 := rfl
example : (q1NodalDirectAccessDataWires 2 0 ⟨2,by decide⟩).val=8 := rfl
example : (q1NodalDirectAccessDataWires 2 0 ⟨5,by decide⟩).val=9 := rfl

-- This consumes the complete actual word against the original assembled D.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^0))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps 0 8))
    (q1NodalDirectAccessNodeFrame 0 8) (q1NodalDirectAccessNodeFrame 0 8)
    32 (1/1024 : ℝ) := by
  convert q1_nodal_direct_access_block_encoding 0 8 using 1 <;>
    norm_num [q1RitzMeshScale]

-- This consumes the complete actual word against the original assembled D.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^1))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps 1 8))
    (q1NodalDirectAccessNodeFrame 1 8) (q1NodalDirectAccessNodeFrame 1 8)
    8 (1/4096 : ℝ) := by
  convert q1_nodal_direct_access_block_encoding 1 8 using 1 <;>
    norm_num [q1RitzMeshScale]

-- This consumes the complete actual word against the original assembled D.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^2))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps 2 12))
    (q1NodalDirectAccessNodeFrame 2 12) (q1NodalDirectAccessNodeFrame 2 12)
    2 (1/262144 : ℝ) := by
  convert q1_nodal_direct_access_block_encoding 2 12 using 1 <;>
    norm_num [q1RitzMeshScale]

-- Precision zero also uses the same complete word, without a positivity premise on p.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^1))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps 1 0))
    (q1NodalDirectAccessNodeFrame 1 0) (q1NodalDirectAccessNodeFrame 1 0)
    8 (1/16 : ℝ) := by
  convert q1_nodal_direct_access_block_encoding 1 0 using 1 <;>
    norm_num [q1RitzMeshScale]


#print axioms q1_nodal_direct_access_ports
#print axioms q1_nodal_direct_frequency_block_encoding
#print axioms q1_nodal_direct_access_block_encoding
#print axioms q1_nodal_direct_access_resources

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
