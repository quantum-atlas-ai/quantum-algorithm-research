import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhaseData
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! Complete resource conjunction for the same fixed internal phase
word. This includes every copy/XOR, old word adjoint and final i gate. It does
not claim or charge any external control transformation or native factory. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false

/-- Every gate of the actual phase word is legal, its full matrix is unitary,
and the same compiled local list has zero queries and exactly 12*n+3 gates.
The n-copy scratch bank is included in the full 2*n+2 physical width. -/
theorem q1_shifted_schur_phase_resources (n : ℕ) :
    let gs := q1ShiftedSchurPhaseSteps n
    reflectionLegal gs ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalNewNodePhaseWidth n)) ℂ ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=12*n+3 ∧
      q1NodalNewNodePhaseWidth n=2*n+2 := by
  have hc : reflectionLegal (q1ShiftedSchurPhaseCopySteps n) := by
    intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    change q1NodalNewNodePhaseFrequencyWire n 0 j ≠
      q1NodalNewNodePhaseFrequencyWire n 1 j
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1NodalNewNodePhaseFrequencyWire] at hv
    have := j.isLt
    omega
  have ht : reflectionLegal (q1ShiftedSchurPhaseTagSteps n) := by
    intro g hg
    have hg' := List.mem_singleton.mp hg
    subst g
    change q1NodalNewNodePhaseParityWire n 0 ≠ q1NodalNewNodePhaseParityWire n 1
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1NodalNewNodePhaseParityWire] at hv
    omega
  have hi : reflectionLegal
      [.inl (q1NodalNewNodePhaseParityWire n 1,Rz (Real.pi/2))] := by
    intro g hg
    have hg' := List.mem_singleton.mp hg
    subst g
    exact rz_unitary _
  have hp : reflectionLegal (reflectionAdjoint (q1NodalNewNodePhaseSteps n)) :=
    reflectionAdjoint_legal _ (q1_nodal_new_node_phase_resources.1 n).1
  have hci : reflectionLegal (reflectionAdjoint (q1ShiftedSchurPhaseCopySteps n)) :=
    reflectionAdjoint_legal _ hc
  have hl : reflectionLegal (q1ShiftedSchurPhaseSteps n) := by
    simp only [q1ShiftedSchurPhaseSteps,reflectionLegal_append]
    exact ⟨⟨⟨⟨⟨hc,ht⟩,hp⟩,ht⟩,hci⟩,hi⟩
  refine ⟨hl,reflectionProgramMatrix_unitary _ hl,queryCount_reflectionCompile _,?_,rfl⟩
  rw [gateCount_reflectionCompile,q1_shifted_schur_phase_length]

end QuantumAlgorithmResearch.RitzQuantumAccess
