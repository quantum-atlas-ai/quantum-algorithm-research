import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMeanData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonEncoding
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP

/-!
# The actual computed-word mean circuit and its paid inverse

The physical delta frame contains only raw inputs. Its prepared image is proved
using the real arithmetic program, and arbitrary spectator transport supplies
the mean corner while retaining all input bits.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private theorem cm_input_at {M m : ℕ} (p : BooleanDAGWord M m) (x : Reg M) (i : Fin M) :
    q1ComputedMeanInput p x ⟨i.val,by dsimp [q1ComputedMeanWires]; omega⟩ = x i := by
  simp [q1ComputedMeanInput,i.isLt]
private theorem cm_input_inj {M m : ℕ} (p : BooleanDAGWord M m) :
    Function.Injective (q1ComputedMeanInput p) := by
  intro x y h
  funext i
  simpa only [cm_input_at] using congrFun h ⟨i.val,by dsimp [q1ComputedMeanWires]; omega⟩

theorem q1_computed_mean_frame_isometry (M m : ℕ) (p : BooleanDAGWord M m) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComputedMeanFrame p) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext x y
  by_cases h : x=y
  · subst y
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,q1ComputedMeanFrame]
  · have hn : q1ComputedMeanInput p x ≠ q1ComputedMeanInput p y := fun he => h (cm_input_inj p he)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,q1ComputedMeanFrame,Ne.symm hn,h]

private theorem cm_a_value {M m : ℕ} (p : BooleanDAGWord M m) (z : Reg (M+p.nodes+m))
    (i : Fin (q1ComputedMeanWires p)) :
    wireContextExtend (q1ComputedMeanArithInject p) (fun _ => false) z i =
      if hi : i.val < M+p.nodes+m then z ⟨i.val,hi⟩ else false := by
  by_cases hi : i.val < M+p.nodes+m
  · let j : Fin (M+p.nodes+m) := ⟨i.val,hi⟩
    have he : (q1ComputedMeanArithInject p) j = i := Fin.ext rfl
    rw [dif_pos hi]
    simpa only [he] using (wire_context_extend _ _ (q1ComputedMeanArithInject p) (fun _ => false)).1 z j
  · rw [(wire_context_extend _ _ _ _).2.1 z i (by
      rintro ⟨j,hj⟩
      have he := congrArg (fun z : Fin (q1ComputedMeanWires p) => z.val) hj
      change j.val=i.val at he
      have := j.isLt
      omega)]
    simp only [dif_neg hi]
private theorem cm_c_value {M m : ℕ} (p : BooleanDAGWord M m) (s : Reg (q1ComputedMeanWires p))
    (z : Reg (Q1ComparisonWires m)) (i : Fin (q1ComputedMeanWires p)) :
    wireContextExtend (q1ComputedMeanCompareInject p) s z i =
      if hi : i.val < M+p.nodes then s i else z ⟨i.val-(M+p.nodes),by
        have := i.isLt; dsimp only [q1ComputedMeanWires,Q1ComparisonWires] at *; omega⟩ := by
  by_cases hi : i.val < M+p.nodes
  · rw [(wire_context_extend _ _ _ _).2.1 z i (by
      rintro ⟨j,hj⟩
      have he := congrArg (fun z : Fin (q1ComputedMeanWires p) => z.val) hj
      change M+p.nodes+j.val=i.val at he
      omega)]
    simp only [dif_pos hi]
  · let j : Fin (Q1ComparisonWires m) := ⟨i.val-(M+p.nodes),by
        have := i.isLt; dsimp only [q1ComputedMeanWires,Q1ComparisonWires] at *; omega⟩
    have he : (q1ComputedMeanCompareInject p) j = i := by
      apply Fin.ext
      change M+p.nodes+(i.val-(M+p.nodes)) = i.val
      omega
    rw [dif_neg hi]
    simpa only [he] using (wire_context_extend _ _ (q1ComputedMeanCompareInject p) s).1 z j


private theorem cm_a_input {M m : ℕ} (p : BooleanDAGWord M m) (x : Reg M) :
    wireContextExtend (q1ComputedMeanArithInject p) (fun _ => false)
      (booleanDAGInput M p.nodes m x (ZeroStr m)) = q1ComputedMeanInput p x := by
  funext i
  rw [cm_a_value]
  simp only [booleanDAGInput,q1ComputedMeanInput,ZeroStr]
  split_ifs <;> first | rfl | omega
private theorem cm_prepared {M m : ℕ} (p : BooleanDAGWord M m) (x : Reg M) (t : Reg m) :
    wireContextExtend (q1ComputedMeanArithInject p) (fun _ => false)
      (booleanDAGInput M p.nodes m x t) =
      wireContextExtend (q1ComputedMeanCompareInject p) (q1ComputedMeanInput p x)
        (q1ComparisonInput m t (ZeroStr m) false) := by
  funext i
  rw [cm_a_value,cm_c_value]
  simp only [booleanDAGInput,q1ComputedMeanInput,q1ComparisonInput,ZeroStr]
  split_ifs <;> first | rfl | omega

private def cm_local {M m : ℕ} (p : BooleanDAGWord M m) (x : Reg M) : Reg (Q1ComparisonWires m) :=
  q1ComparisonInput m (q1ComputedMeanWord p x) (ZeroStr m) false
private noncomputable def cm_prepared_state {M m : ℕ} (p : BooleanDAGWord M m) (x : Reg M) :
    Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanWires p)) :=
  wireContextEmbed (q1ComputedMeanCompareInject p) (q1ComputedMeanInput p x) (Qatlib.Foundations.PureStateMath.Ket (cm_local p x))

private theorem cm_a_basis {M m : ℕ} (p : BooleanDAGWord M m) (x : Reg M) :
    Run 1 (reflectionCompile (q1ComputedMeanArithSteps p)) (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p x)) =
      cm_prepared_state p x := by
  rw [←cm_a_input p x,←wire_context_ket]
  rw [q1ComputedMeanArithSteps,wire_context_program _ _ _ _ _ (boolean_dag_resources p.graph p.output).1]
  rw [boolean_dag_basis]
  have hw : (fun j => ZeroStr m j ^^ booleanDAGValue p.graph x (p.output j)) = q1ComputedMeanWord p x := by
    funext j
    simp only [ZeroStr,Bool.false_xor,q1ComputedMeanWord]
  change wireContextEmbed (q1ComputedMeanArithInject p) (fun _ => false)
    (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes m x (fun j => ZeroStr m j ^^ booleanDAGValue p.graph x (p.output j)))) = _
  rw [hw,wire_context_ket,cm_prepared,←wire_context_ket]
  rfl

private theorem cm_prepared_corner {M m : ℕ} (p : BooleanDAGWord M m) (x y : Reg M) :
    Qatlib.Foundations.PureStateMath.Inner (cm_prepared_state p x)
      (Run 1 (reflectionCompile (q1ComputedMeanCompareSteps p)) (cm_prepared_state p y)) =
      if x=y then (q1ComparisonValue m (q1ComputedMeanWord p x) : ℂ) else 0 := by
  simp only [cm_prepared_state,q1ComputedMeanCompareSteps]
  rw [wire_context_program _ _ _ _ _ (q1_comparison_mean_resources m).1]
  by_cases h : x=y
  · subst y
    rw [wire_context_inner,run_reflectionCompile,if_pos rfl]
    have hc := congrFun (congrFun (q1_comparison_mean_corner m) (q1ComputedMeanWord p x))
      (q1ComputedMeanWord p x)
    change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (cm_local p x))
      (ApplyGate (reflectionProgramMatrix (q1ComparisonMeanSteps m)) (Qatlib.Foundations.PureStateMath.Ket (cm_local p x))) = _
    simpa [cm_local,Matrix.mul_apply,Matrix.conjTranspose_apply,q1ComparisonFrame,
      Qatlib.Foundations.PureStateMath.Inner,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hc

  · obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hn
      apply h
      funext j
      exact not_not.mp (fun hn' => hn ⟨j,hn'⟩)
    have hout : ¬ ∃ i, (q1ComputedMeanCompareInject p) i =
        (⟨j.val,by have := j.isLt; dsimp only [q1ComputedMeanWires]; omega⟩ : Fin (q1ComputedMeanWires p)) := by
      rintro ⟨i,hi⟩
      have he := congrArg (fun z : Fin (q1ComputedMeanWires p) => z.val) hi
      change M+p.nodes+i.val=j.val at he
      have := j.isLt
      omega
    have hst : q1ComputedMeanInput p x ⟨j.val,by have := j.isLt; dsimp only [q1ComputedMeanWires]; omega⟩ ≠
        q1ComputedMeanInput p y ⟨j.val,by have := j.isLt; dsimp only [q1ComputedMeanWires]; omega⟩ := by
      simpa only [cm_input_at] using hj
    rw [wire_context_orthogonal _ _ _ _ _ _ hout hst,if_neg h]

theorem q1_computed_mean_corner (M m : ℕ) (p : BooleanDAGWord M m) :
    (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p =
      Matrix.diagonal (fun x : Reg M => (q1ComparisonValue m (q1ComputedMeanWord p x) : ℂ)) := by
  have ha := (boolean_dag_resources p.graph p.output).1
  have hal : reflectionLegal (q1ComputedMeanArithSteps p) := knownWireMapList_legal (q1ComputedMeanArithInject p) _ ha
  have he : (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p =
      (reflectionProgramMatrix (q1ComputedMeanArithSteps p) * q1ComputedMeanFrame p)ᴴ *
        reflectionProgramMatrix (q1ComputedMeanCompareSteps p) *
        (reflectionProgramMatrix (q1ComputedMeanArithSteps p) * q1ComputedMeanFrame p) := by
    rw [q1ComputedMeanSteps,reflectionProgramMatrix_append,reflectionProgramMatrix_append,
      reflectionAdjoint_matrix _ hal,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he]
  have hf (x : Reg M) : (fun z => (reflectionProgramMatrix (q1ComputedMeanArithSteps p)*q1ComputedMeanFrame p) z x) =
      cm_prepared_state p x := by
    rw [←cm_a_basis,run_reflectionCompile]
    ext z
    simp [Matrix.mul_apply,q1ComputedMeanFrame,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  ext x y
  rw [Matrix.mul_assoc]
  change Qatlib.Foundations.PureStateMath.Inner
    (fun z => (reflectionProgramMatrix (q1ComputedMeanArithSteps p)*q1ComputedMeanFrame p) z x)
    (ApplyGate (reflectionProgramMatrix (q1ComputedMeanCompareSteps p))
      (fun z => (reflectionProgramMatrix (q1ComputedMeanArithSteps p)*q1ComputedMeanFrame p) z y)) = _
  rw [hf,hf,←run_reflectionCompile,cm_prepared_corner,Matrix.diagonal_apply]

theorem q1_computed_mean_resources (M m : ℕ) (p : BooleanDAGWord M m) :
    let gs := q1ComputedMeanSteps p
    reflectionLegal gs ∧
      gs.length = 2*(booleanDAGSteps p.graph p.output).length+16*m^2+28*m+1 ∧
      gs.length ≤ 60*p.nodes+16*m^2+30*m+1 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ := by
  have hd := boolean_dag_resources p.graph p.output
  have hm := q1_comparison_mean_resources m
  have ha : reflectionLegal (q1ComputedMeanArithSteps p) := knownWireMapList_legal _ _ hd.1
  have hc : reflectionLegal (q1ComputedMeanCompareSteps p) := knownWireMapList_legal _ _ hm.1
  have hl : reflectionLegal (q1ComputedMeanSteps p) := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact ha g hg
      · exact hc g hg
    · exact reflectionAdjoint_legal _ ha g hg
  have he : (q1ComputedMeanSteps p).length = 2*(booleanDAGSteps p.graph p.output).length+16*m^2+28*m+1 := by
    simp only [q1ComputedMeanSteps,List.length_append,reflectionAdjoint_length,
      q1ComputedMeanArithSteps,q1ComputedMeanCompareSteps,List.length_map,hm.2.1]
    omega
  refine ⟨hl,he,?_,queryCount_reflectionCompile _,gateCount_reflectionCompile _,reflectionProgramMatrix_unitary _ hl⟩
  rw [he]
  omega

end QuantumAlgorithmResearch.RitzQuantumAccess
