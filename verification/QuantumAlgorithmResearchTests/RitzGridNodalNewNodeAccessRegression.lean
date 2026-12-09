import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeAccess
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

-- Consumers of the complete original J word and its unequal literal ports.
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalNewNodeEntryProgram q1NodalNewNodeEntryFullProgram
  q1NodalNewNodeAccessTupleWord q1NodalDirectEntryPrefix q1FrequencyRitzPrefix
  q1FrequencyRitzPrefix0 q1CosWordProgram

private theorem check_q1_nodal_new_node_access_ports :
  ∀ n p : ℕ,
    q1NodalNewNodeAccessFamilyFrame n p =
      q1NodalQFTLiftAliasFrame n (q1NodalNewNodeAccessFineWires n p) (fun _ => false) ∧
    q1NodalNewNodeAccessRightFrame n p =
      (q1NodalNewNodeAccessFamilyFrame n p).submatrix id
        (q1NodalNewNodeAccessDetailLabel n) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessLeftFrame n p) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessRightFrame n p) ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessCoarseAdjointSteps n p) *
      q1NodalNewNodeAccessRightFrame n p =
      q1NodalNewNodeAccessRightFrame n p * (q1NodalNewNodeCoarseFourier (2^n))ᴴ ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessPhaseSteps n p) *
      q1NodalNewNodeAccessRightFrame n p =
      q1NodalNewNodeAccessRightFrame n p * q1NodalNewNodeAccessInputPhase n ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n p) *
      q1NodalNewNodeAccessFamilyFrame n p =
      q1NodalNewNodeAccessLeftFrame n p * q1NodalAliasFourier2D (2^n) :=
  q1_nodal_new_node_access_ports

private theorem check_q1_nodal_new_node_frequency_block_encoding :
  ∀ n p : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeAccessPaddedRealFamily n)
      (reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p))
      (q1NodalNewNodeAccessFamilyFrame n p) (q1NodalNewNodeAccessFamilyFrame n p)
      128 (1/(2 : ℝ)^p) :=
  q1_nodal_new_node_frequency_block_encoding

private theorem check_q1_nodal_new_node_access_block_encoding :
  ∀ n p : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^n))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p))
      (q1NodalNewNodeAccessLeftFrame n p) (q1NodalNewNodeAccessRightFrame n p)
      (128*q1NodalNewNodeMesh (2^n)) (q1NodalNewNodeMesh (2^n)/(2 : ℝ)^p) :=
  q1_nodal_new_node_access_block_encoding

private theorem check_q1_nodal_new_node_access_resources :
  ∀ n p : ℕ,
  let C := q1NodalNewNodeEntryNodeBound (2^n) p
  let m := q1NodalNewNodeEntryThresholdBits p
  let gs := q1NodalNewNodeAccessSteps n p
  reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalNewNodeAccessWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧
    GateCount (reflectionCompile gs)=gs.length ∧
    gs.length = 2*q1LSBQFTGateBudget n+10*n+
      (q1NodalNewNodeAccessFrequencySteps n p).length+2*q1LSBQFTGateBudget (n+1) ∧
    gs.length ≤ 60*C+16*m^2+30*m+11+10*n+10*(n+1)^2 ∧
    q1NodalNewNodeAccessWidth n p ≤ 2*(2^n).size+4+C+(4*m+1) :=
  q1_nodal_new_node_access_resources

-- Complete actual word against the original assembled J, with h exactly once.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^0))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 0 0))
    (q1NodalNewNodeAccessLeftFrame 0 0) (q1NodalNewNodeAccessRightFrame 0 0)
    64 (1/2 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 0 0 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- Complete actual word against the original assembled J, with h exactly once.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^0))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 0 8))
    (q1NodalNewNodeAccessLeftFrame 0 8) (q1NodalNewNodeAccessRightFrame 0 8)
    64 (1/512 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 0 8 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- Complete actual word against the original assembled J, with h exactly once.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^1))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 1 8))
    (q1NodalNewNodeAccessLeftFrame 1 8) (q1NodalNewNodeAccessRightFrame 1 8)
    32 (1/1024 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 1 8 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- Complete actual word against the original assembled J, with h exactly once.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^2))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 2 12))
    (q1NodalNewNodeAccessLeftFrame 2 12) (q1NodalNewNodeAccessRightFrame 2 12)
    16 (1/32768 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 2 12 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- Complete actual word against the original assembled J, with h exactly once.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^2))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 2 0))
    (q1NodalNewNodeAccessLeftFrame 2 0) (q1NodalNewNodeAccessRightFrame 2 0)
    16 (1/8 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 2 0 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- Complete actual word against the original assembled J, with h exactly once.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^1))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 1 12))
    (q1NodalNewNodeAccessLeftFrame 1 12) (q1NodalNewNodeAccessRightFrame 1 12)
    32 (1/16384 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 1 12 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- Complete actual word against the original assembled J.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^0))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 0 12))
    (q1NodalNewNodeAccessLeftFrame 0 12) (q1NodalNewNodeAccessRightFrame 0 12)
    64 (1/8192 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 0 12 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- Complete actual word against the original assembled J.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^1))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 1 0))
    (q1NodalNewNodeAccessLeftFrame 1 0) (q1NodalNewNodeAccessRightFrame 1 0)
    32 (1/4 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 1 0 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- Complete actual word against the original assembled J.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^2))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 2 8))
    (q1NodalNewNodeAccessLeftFrame 2 8) (q1NodalNewNodeAccessRightFrame 2 8)
    16 (1/2048 : ℝ) := by
  convert q1_nodal_new_node_access_block_encoding 2 8 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

-- All three actual placements skip raw-frequency high padding bits.
example : (q1NodalNewNodeAccessCoarseFirstWires 1 0 0).val=0 := rfl
example : (q1NodalNewNodeAccessCoarseSecondWires 1 0 0).val=2 := rfl
example : (q1NodalNewNodeAccessPhaseWires 1 0 ⟨0,by decide⟩).val=0 := rfl
example : (q1NodalNewNodeAccessPhaseWires 1 0 ⟨1,by decide⟩).val=2 := rfl
example : (q1NodalNewNodeAccessPhaseWires 1 0 ⟨2,by decide⟩).val=6 := rfl
example : (q1NodalNewNodeAccessPhaseWires 1 0 ⟨3,by decide⟩).val=7 := rfl
example : (q1NodalNewNodeAccessFineWires 1 0 ⟨0,by decide⟩).val=0 := rfl
example : (q1NodalNewNodeAccessFineWires 1 0 ⟨1,by decide⟩).val=6 := rfl
example : (q1NodalNewNodeAccessFineWires 1 0 ⟨2,by decide⟩).val=2 := rfl
example : (q1NodalNewNodeAccessFineWires 1 0 ⟨3,by decide⟩).val=7 := rfl
example : (q1NodalNewNodeAccessCoarseSecondWires 2 0 0).val=3 := rfl
example : (q1NodalNewNodeAccessPhaseWires 2 0 ⟨4,by decide⟩).val=8 := rfl
example : (q1NodalNewNodeAccessPhaseWires 2 0 ⟨5,by decide⟩).val=9 := rfl
example : (q1NodalNewNodeAccessFineWires 2 0 ⟨2,by decide⟩).val=8 := rfl
example : (q1NodalNewNodeAccessFineWires 2 0 ⟨5,by decide⟩).val=9 := rfl

-- A generic literal bridge consumes the public ports theorem, without reducing
-- any concrete arithmetic Program or its graph nodes.
private theorem consumer_tuple_literal (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n)) :
    q1NodalNewNodeAccessTupleWord n p a =
      wireContextExtend (q1NodalNewNodeAccessFineWires n p) (fun _ => false)
        (q1NodalQFTAliasWord n (q1NodalNewNodeAccessDetailLabel n a)) := by
  have h := congrFun (congrFun (q1_nodal_new_node_access_ports n p).2.1
    (q1NodalNewNodeAccessTupleWord n p a)) a
  rw [(q1_nodal_new_node_access_ports n p).1] at h
  change Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodeAccessTupleWord n p a)
      (q1NodalNewNodeAccessTupleWord n p a) =
    Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (q1NodalNewNodeAccessFineWires n p) (fun _ => false)
      (q1NodalQFTAliasWord n (q1NodalNewNodeAccessDetailLabel n a)))
      (q1NodalNewNodeAccessTupleWord n p a) at h
  by_contra hn
  have hz : (1:ℂ)=0 := by simpa only [Qatlib.Foundations.PureStateMath.Ket,ite_true,ite_eq_right hn] using h
  exact one_ne_zero hz

private theorem consumer_tuple_selected (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n))
    (i : Fin (q1NodalQFTWidth n)) :
    q1NodalNewNodeAccessTupleWord n p a (q1NodalNewNodeAccessFineWires n p i)=
      q1NodalQFTAliasWord n (q1NodalNewNodeAccessDetailLabel n a) i := by
  rw [consumer_tuple_literal,(wire_context_extend _ _ _ _).1]

-- Actual tuple input is distinct from the fine-node LSB label 2j+parity.
-- Both statements consume the generic bridge before the small logical bit read.
example (p : ℕ) :
    q1NodalNewNodeAccessTupleWord 1 p (1,(0,0))
      (q1NodalNewNodeAccessFineWires 1 p ⟨0,by decide⟩)=false := by
  rw [consumer_tuple_selected]
  rfl
example (p : ℕ) :
    q1NodalNewNodeAccessTupleWord 1 p (1,(0,0))
      (q1NodalNewNodeAccessFineWires 1 p ⟨1,by decide⟩)=true := by
  rw [consumer_tuple_selected]
  rfl
example (p : ℕ) :
    q1NodalNewNodeAccessTupleWord 1 p (1,(0,0)) ≠
      wireContextExtend (q1NodalNewNodeAccessFineWires 1 p) (fun _ => false)
        (q1NodalQFTNodeWord 1 (q1NodalNewNodeIndex 2 (1,(0,0)))) := by
  intro h
  have hv := congrFun h (q1NodalNewNodeAccessFineWires 1 p ⟨0,by decide⟩)
  rw [consumer_tuple_selected,(wire_context_extend _ _ _ _).1] at hv
  change false=true at hv
  cases hv

-- Raw high frequency pads are zero spectators on the actual tuple input.
private theorem consumer_tuple_outside (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n))
    (j : Fin (q1NodalNewNodeAccessWidth n p))
    (hj : ¬∃i,q1NodalNewNodeAccessFineWires n p i=j) :
    q1NodalNewNodeAccessTupleWord n p a j=false := by
  rw [consumer_tuple_literal]
  exact (wire_context_extend _ _ _ _).2.1 _ j hj

example (p : ℕ) (a : Q1NodalNewNodeCoords (2^1)) :
    q1NodalNewNodeAccessTupleWord 1 p a
      ⟨1,by have hs : (2^1).size=2 := rfl; dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]; omega⟩=false := by
  apply consumer_tuple_outside
  rintro ⟨i,hi⟩
  have hv := congrArg Fin.val hi
  change (q1NodalNewNodeAccessFineWires 1 p i).val = 1 at hv
  have hval : ∀ j : Fin (q1NodalQFTWidth 1),
      (q1NodalNewNodeAccessFineWires 1 p j).val ≠ 1 := by
    intro j
    fin_cases j
    · change 0 ≠ 1; decide
    · change 6 ≠ 1; decide
    · change 2 ≠ 1; decide
    · change 7 ≠ 1; decide
  exact hval i hv

example (p : ℕ) (a : Q1NodalNewNodeCoords (2^1)) :
    q1NodalNewNodeAccessTupleWord 1 p a
      ⟨3,by have hs : (2^1).size=2 := rfl; dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]; omega⟩=false := by
  apply consumer_tuple_outside
  rintro ⟨i,hi⟩
  have hv := congrArg Fin.val hi
  change (q1NodalNewNodeAccessFineWires 1 p i).val = 3 at hv
  have hval : ∀ j : Fin (q1NodalQFTWidth 1),
      (q1NodalNewNodeAccessFineWires 1 p j).val ≠ 3 := by
    intro j
    fin_cases j
    · change 0 ≠ 3; decide
    · change 6 ≠ 3; decide
    · change 2 ≠ 3; decide
    · change 7 ≠ 3; decide
  exact hval i hv

example (p : ℕ) (a : Q1NodalNewNodeCoords (2^2)) :
    q1NodalNewNodeAccessTupleWord 2 p a
      ⟨2,by have hs : (2^2).size=3 := rfl; dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]; omega⟩=false := by
  apply consumer_tuple_outside
  rintro ⟨i,hi⟩
  have hv := congrArg Fin.val hi
  change (q1NodalNewNodeAccessFineWires 2 p i).val = 2 at hv
  have hval : ∀ j : Fin (q1NodalQFTWidth 2),
      (q1NodalNewNodeAccessFineWires 2 p j).val ≠ 2 := by
    intro j
    fin_cases j
    · change 0 ≠ 2; decide
    · change 1 ≠ 2; decide
    · change 8 ≠ 2; decide
    · change 3 ≠ 2; decide
    · change 4 ≠ 2; decide
    · change 9 ≠ 2; decide
  exact hval i hv

example (p : ℕ) (a : Q1NodalNewNodeCoords (2^2)) :
    q1NodalNewNodeAccessTupleWord 2 p a
      ⟨5,by have hs : (2^2).size=3 := rfl; dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]; omega⟩=false := by
  apply consumer_tuple_outside
  rintro ⟨i,hi⟩
  have hv := congrArg Fin.val hi
  change (q1NodalNewNodeAccessFineWires 2 p i).val = 5 at hv
  have hval : ∀ j : Fin (q1NodalQFTWidth 2),
      (q1NodalNewNodeAccessFineWires 2 p j).val ≠ 5 := by
    intro j
    fin_cases j
    · change 0 ≠ 5; decide
    · change 1 ≠ 5; decide
    · change 8 ≠ 5; decide
    · change 3 ≠ 5; decide
    · change 4 ≠ 5; decide
    · change 9 ≠ 5; decide
  exact hval i hv

-- Degenerate coarse level: both paid coarse transforms and the phase are empty.
example (p : ℕ) : q1NodalNewNodeAccessCoarseAdjointSteps 0 p=[] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [q1NodalNewNodeAccessCoarseAdjointSteps,List.length_append,List.length_map,
    (q1_lsb_qft_adjoint 0).2.2.2.1]
  norm_num [q1LSBQFTGateBudget]
example (p : ℕ) : q1NodalNewNodeAccessPhaseSteps 0 p=[] := by
  simp only [q1NodalNewNodeAccessPhaseSteps,(q1_nodal_new_node_phase_resources).2.1,
    List.map_nil]
example (p : ℕ) : (q1NodalNewNodeAccessSteps 0 p).length=
    (q1NodalNewNodeAccessFrequencySteps 0 p).length+2 := by
  have h := (q1_nodal_new_node_access_resources 0 p).2.2.2.2.1
  simpa [q1LSBQFTGateBudget] using h

#print axioms q1_nodal_new_node_access_ports
#print axioms q1_nodal_new_node_frequency_block_encoding
#print axioms q1_nodal_new_node_access_block_encoding
#print axioms q1_nodal_new_node_access_resources

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
