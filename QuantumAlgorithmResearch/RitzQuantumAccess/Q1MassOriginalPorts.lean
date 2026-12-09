import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassOriginalAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshCorners
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateLiteral
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeAccess
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Literal full-frequency ports for the unchanged fresh-bank words.
The new frames only relabel original aliases; all work bits remain explicit. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalNewNodeAccessTupleWord q1NodalNewNodeEntryProgram
  q1NodalNewNodeEntryFullProgram q1NodalDirectEntryProgram q1MassAmplitudeProgram

private theorem op_relabel {I : Type*} (N : ℕ) (F : Matrix I (Q1AliasCoords N) ℂ) :
    F.submatrix id (q1NodalAliasIndex2D N).symm=
      F*(q1MassCoordinateAliasToFine N)ᴴ := by
  ext x i
  rw [Matrix.mul_apply,Finset.sum_eq_single ((q1NodalAliasIndex2D N).symm i)]
  · simp only [q1MassCoordinateAliasToFine,Matrix.conjTranspose_apply,
      Equiv.apply_symm_apply,ite_true,star_one,mul_one,Matrix.submatrix_apply,id_eq]
  · intro a _ ha
    have hn : i≠q1NodalAliasIndex2D N a := by
      intro h
      apply ha
      exact (q1NodalAliasIndex2D N).injective (h.symm.trans
        ((q1NodalAliasIndex2D N).apply_symm_apply i).symm)
    simp only [q1MassCoordinateAliasToFine,Matrix.conjTranspose_apply,if_neg hn,
      star_zero,mul_zero]
  · simp

private theorem op_relabel_isometry {I : Type*} [Fintype I] (N : ℕ)
    (F : Matrix I (Q1AliasCoords N) ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (F.submatrix id (q1NodalAliasIndex2D N).symm) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at hF ⊢
  rw [Matrix.conjTranspose_submatrix,
    ←Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,hF]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.one_apply,
    (q1NodalAliasIndex2D N).symm.injective.eq_iff]

private theorem op_alias_column (n L : ℕ) (e : Fin (q1NodalQFTWidth n) ↪ Fin L)
    (s : Reg L) (x : Reg L) (a : Q1AliasCoords (2^n)) :
    q1NodalQFTLiftAliasFrame n e s x a=
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s (q1NodalQFTNodeWord n (q1NodalAliasIndex2D (2^n) a))) x := by
  have h := congrFun (congrFun (q1_mass_coordinate_literal_alias_port n L e s) x) a
  simpa only [Matrix.mul_apply,q1MassCoordinateAliasToFine,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,q1NodalQFTLiftNodeFrame] using h.symm

private theorem op_d_word (n p : ℕ) (x : Reg (q1MassFreshDWidth n p))
    (i : Fin (2*2^n) × Fin (2*2^n)) :
    q1MassOriginalDFrame n p x i=Qatlib.Foundations.PureStateMath.Ket (q1MassOriginalDWord n p i) x := by
  change wireContextEmbed (q1MassFreshDOldMap n p) (fun _ => false)
    (fun z => q1NodalDirectAccessFamilyFrame n (p+1) z
      ((q1NodalAliasIndex2D (2^n)).symm i)) x=_
  rw [(q1_nodal_direct_access_ports n (p+1)).1]
  simp only [op_alias_column,Equiv.apply_symm_apply]
  rw [wire_context_ket]
  rfl

private theorem op_j_left_word (n p : ℕ) (x : Reg (q1MassFreshJWidth n p))
    (i : Fin (2*2^n) × Fin (2*2^n)) :
    q1MassOriginalJLeftFrame n p x i=Qatlib.Foundations.PureStateMath.Ket (q1MassOriginalJLeftWord n p i) x := by
  change wireContextEmbed (q1MassFreshJOldMap n p) (fun _ => false)
    (fun z => q1NodalNewNodeAccessFamilyFrame n (p+1) z
      ((q1NodalAliasIndex2D (2^n)).symm i)) x=_
  rw [(q1_nodal_new_node_access_ports n (p+1)).1]
  simp only [op_alias_column,Equiv.apply_symm_apply]
  rw [wire_context_ket]
  rfl

private theorem op_j_right_word (n p : ℕ) (x : Reg (q1MassFreshJWidth n p))
    (a : Q1NodalNewNodeCoords (2^n)) :
    q1MassFreshJRightFrame n p x a=Qatlib.Foundations.PureStateMath.Ket (q1MassOriginalJRightWord n p a) x := by
  change wireContextEmbed (q1MassFreshJOldMap n p) (fun _ => false)
    (Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodeAccessTupleWord n (p+1) a)) x=_
  rw [wire_context_ket]
  rfl

/-- The full-frequency frames are literal isometric relabels with all old and
fresh work bits fixed as specified; the right input keeps its original tuple. -/
theorem q1_mass_original_access_ports :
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
  (∀ x a, q1MassFreshJRightFrame n p x a = Qatlib.Foundations.PureStateMath.Ket (q1MassOriginalJRightWord n p a) x) := by
  intro n p
  have hf := q1_mass_fresh_exact_corners n p
  exact ⟨op_relabel (2^n) (q1MassFreshDFrame n p),
    op_relabel (2^n) (q1MassFreshJFamilyFrame n p),
    op_relabel_isometry (2^n) _ hf.1,op_relabel_isometry (2^n) _ hf.2.1,hf.2.2.1,
    op_d_word n p,op_j_left_word n p,op_j_right_word n p⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
