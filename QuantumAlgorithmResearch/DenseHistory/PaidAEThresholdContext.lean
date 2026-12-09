import QuantumAlgorithmResearch.DenseHistory.PaidAEThreshold
import QuantumAlgorithmResearch.DenseHistory.PaidAECommonFrame
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
The actual finite threshold word placed in the one PaidAECommonFrame
layout. Its already corrected QFT-order input counter is mapped directly
to the common counter wires; no second reversal is performed. Its nodes
use only the comparison bank and its output is the AE flag. No old A,
seed-ladder, phase, guard, or shared-AND wire is borrowed.

The context-point identity below reads every physical coordinate. Exact
local basis action is transported first, then extended linearly to all
joint counter/AE/D states. The frame is the existing common frame, with
all D old bits arbitrary. No approximate-column-to-operator argument,
comparison oracle, reset assumption, or new initialization frame occurs.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEThresholdContext

open Matrix TaylorFiniteInstructions TaylorInstructionEmbedding
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Pure finite gate addresses, not an executed routing table. -/
def placementAddress (h D i : ℕ) : ℕ :=
  if i<h then 2+i else if i<h+PaidAEThreshold.capacity h then
    3+h+D+PaidAECommonFrame.ladderWidth D+(i-h) else h+2

private theorem placement_bound (h D : ℕ) (i : Fin (PaidAEThreshold.wireCount h)) :
    placementAddress h D i.val<PaidAECommonFrame.physicalWidth h D := by
  have hi := i.isLt
  change i.val<h+(20*h+10)+1 at hi
  unfold placementAddress
  split_ifs <;>
    dsimp [PaidAECommonFrame.physicalWidth,PaidAECommonFrame.originalWidth,
      PaidAECommonFrame.comparisonWidth,PaidAECommonFrame.ladderWidth,
      PaidAEThreshold.capacity,PaidAEThreshold.wireCount] at * <;> omega

def placement (h D : ℕ) :
    Fin (PaidAEThreshold.wireCount h) ↪ Fin (PaidAECommonFrame.physicalWidth h D) where
  toFun i := ⟨placementAddress h D i.val,placement_bound h D i⟩
  inj' := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    change i.val<h+(20*h+10)+1 at hi
    change j.val<h+(20*h+10)+1 at hj
    have hv := congrArg Fin.val he
    change placementAddress h D i.val=placementAddress h D j.val at hv
    unfold placementAddress at hv
    split_ifs at hv <;> apply Fin.ext <;>
      dsimp [PaidAECommonFrame.ladderWidth,PaidAEThreshold.capacity,
        PaidAEThreshold.wireCount] at * <;> omega

theorem placement_counter (h D : ℕ) (i : Fin h) :
    placement h D (PaidAEThreshold.counterWire h i)=PaidAECommonFrame.counterEmbedding h D i := by
  apply Fin.ext
  change placementAddress h D i.val=2+i.val
  simp only [placementAddress,if_pos i.isLt]

theorem placement_node (h D : ℕ) (i : Fin (PaidAEThreshold.capacity h)) :
    placement h D (PaidAEThreshold.nodeWire h i)=PaidAECommonFrame.comparisonEmbedding h D i := by
  apply Fin.ext
  change placementAddress h D (h+i.val)=3+h+D+PaidAECommonFrame.ladderWidth D+i.val
  have hi := i.isLt
  simp only [placementAddress,if_neg (by omega : ¬h+i.val<h),
    if_pos (by omega : h+i.val<h+PaidAEThreshold.capacity h)]
  omega

theorem placement_flag (h D : ℕ) :
    placement h D (PaidAEThreshold.flagWire h)=PaidAECommonFrame.aeWire h D := by
  apply Fin.ext
  change placementAddress h D (h+PaidAEThreshold.capacity h)=h+2
  simp only [placementAddress,if_neg (by omega : ¬h+PaidAEThreshold.capacity h<h),
    if_neg (Nat.lt_irrefl _)]

def instructions (h D t : ℕ) : List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  renameWord (placement h D) (PaidAEThreshold.instructions h t)

def inverseInstructions (h D t : ℕ) : List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  wordAdjoint (instructions h D t)

private theorem placement_outside (h D : ℕ) (w : Fin (PaidAECommonFrame.physicalWidth h D))
    (hw : w.val<2 ∨
      (h+2<w.val ∧ w.val<3+h+D+PaidAECommonFrame.ladderWidth D) ∨
      w.val=PaidAECommonFrame.originalWidth h D+2) :
    ¬∃ i,placement h D i=w := by
  rintro ⟨i,he⟩
  have hi := i.isLt
  change i.val<h+(20*h+10)+1 at hi
  have hv := congrArg Fin.val he
  change placementAddress h D i.val=w.val at hv
  unfold placementAddress at hv
  split_ifs at hv <;>
    dsimp [PaidAECommonFrame.physicalWidth,PaidAECommonFrame.originalWidth,
      PaidAECommonFrame.comparisonWidth,PaidAECommonFrame.ladderWidth,
      PaidAEThreshold.capacity,PaidAEThreshold.wireCount] at * <;> omega

/-- Exhaustion of the actual common physical wires, including empty banks. -/
private theorem coordinates_ext (h D : ℕ)
    (a b : Reg (PaidAECommonFrame.physicalWidth h D))
    (hg : a (PaidAECommonFrame.guardWire h D)=b (PaidAECommonFrame.guardWire h D))
    (he : a (PaidAECommonFrame.eigenWire h D)=b (PaidAECommonFrame.eigenWire h D))
    (hc : ∀ i,a (PaidAECommonFrame.counterEmbedding h D i)=b (PaidAECommonFrame.counterEmbedding h D i))
    (hf : a (PaidAECommonFrame.aeWire h D)=b (PaidAECommonFrame.aeWire h D))
    (hd : ∀ i,a (PaidAECommonFrame.dataEmbedding h D i)=b (PaidAECommonFrame.dataEmbedding h D i))
    (hl : ∀ i,a (PaidAECommonFrame.ladderEmbedding h D i)=b (PaidAECommonFrame.ladderEmbedding h D i))
    (hn : ∀ i,a (PaidAECommonFrame.comparisonEmbedding h D i)=b (PaidAECommonFrame.comparisonEmbedding h D i))
    (ha : a (PaidAECommonFrame.andWire h D)=b (PaidAECommonFrame.andWire h D)) : a=b := by
  exact PaidAECommonFrame.physical_ext h D a b hg he hc hf hd hl hn ha

/-- Exact physical point transport. The background supplies every old A
coordinate, while the local comparator changes only the AE flag parameter. -/
theorem context_point (h D : ℕ) (u : PaidAECommonFrame.Logical h D) (b : Bool) :
    wireContextExtend (placement h D) (PaidAECommonFrame.point h D u)
      (PaidAEThreshold.point h u.1 b)=
      PaidAECommonFrame.point h D (u.1,(b,u.2.2)) := by
  apply coordinates_ext h D
  · have ho := placement_outside h D (PaidAECommonFrame.guardWire h D)
      (Or.inl (by change 0<2; omega))
    rw [(wire_context_extend _ _ (placement h D) (PaidAECommonFrame.point h D u)).2.1 _ _ ho]
    simp only [PaidAECommonFrame.point_guard]
  · have ho := placement_outside h D (PaidAECommonFrame.eigenWire h D)
      (Or.inl (by change 1<2; omega))
    rw [(wire_context_extend _ _ (placement h D) (PaidAECommonFrame.point h D u)).2.1 _ _ ho]
    simp only [PaidAECommonFrame.point_eigen]
  · intro i
    rw [PaidAECommonFrame.point_counter,← placement_counter,
      (wire_context_extend _ _ (placement h D) (PaidAECommonFrame.point h D u)).1,
      PaidAEThreshold.point_counter]
  · rw [PaidAECommonFrame.point_ae,← placement_flag,
      (wire_context_extend _ _ (placement h D) (PaidAECommonFrame.point h D u)).1,
      PaidAEThreshold.point_flag]
  · intro i
    have ho := placement_outside h D (PaidAECommonFrame.dataEmbedding h D i) (Or.inr (Or.inl (by
      have hi := i.isLt
      change h+2<3+h+i.val ∧ 3+h+i.val<3+h+D+PaidAECommonFrame.ladderWidth D
      omega)))
    rw [(wire_context_extend _ _ (placement h D) (PaidAECommonFrame.point h D u)).2.1 _ _ ho]
    simp only [PaidAECommonFrame.point_data]
  · intro i
    have ho := placement_outside h D (PaidAECommonFrame.ladderEmbedding h D i) (Or.inr (Or.inl (by
      have hi := i.isLt
      change h+2<3+h+D+i.val ∧ 3+h+D+i.val<3+h+D+PaidAECommonFrame.ladderWidth D
      omega)))
    rw [(wire_context_extend _ _ (placement h D) (PaidAECommonFrame.point h D u)).2.1 _ _ ho]
    simp only [PaidAECommonFrame.point_ladder]
  · intro i
    rw [PaidAECommonFrame.point_comparison,← placement_node,
      (wire_context_extend _ _ (placement h D) (PaidAECommonFrame.point h D u)).1,
      PaidAEThreshold.point_node]
  · have ho := placement_outside h D (PaidAECommonFrame.andWire h D) (Or.inr (Or.inr rfl))
    rw [(wire_context_extend _ _ (placement h D) (PaidAECommonFrame.point h D u)).2.1 _ _ ho]
    simp only [PaidAECommonFrame.point_and]

def flip (h D t : ℕ) (u : PaidAECommonFrame.Logical h D) : PaidAECommonFrame.Logical h D :=
  (u.1,(u.2.1 ^^ PaidAEThreshold.predicate h t u.1,u.2.2))

theorem flip_involutive (h D t : ℕ) : Function.Involutive (flip h D t) := by
  rintro ⟨x,b,d⟩
  simp [flip]

/-- Proof specification, identity on all D old A bits. No comparison oracle
is executed or assumed by the actual instruction constructor. -/
noncomputable def target (h D t : ℕ) :
    Matrix (PaidAECommonFrame.Logical h D) (PaidAECommonFrame.Logical h D) ℂ :=
  permMatrix (flip h D t)

theorem target_unitary (h D t : ℕ) :
    target h D t ∈ Matrix.unitaryGroup (PaidAECommonFrame.Logical h D) ℂ :=
  permMatrix_unitary (flip_involutive h D t)

theorem target_adjoint (h D t : ℕ) : (target h D t)ᴴ=target h D t :=
  permMatrix_conjTranspose (flip_involutive h D t)

theorem target_basis (h D t : ℕ) (u : PaidAECommonFrame.Logical h D) :
    target h D t*ᵥQatlib.Foundations.PureStateMath.Ket u=Qatlib.Foundations.PureStateMath.Ket (flip h D t u) :=
  applyGate_permMatrix_ket (flip_involutive h D t) u

/-- Actual exact basis transport; the unchanged D bits may be arbitrary. -/
theorem basis (h D t : ℕ) (u : PaidAECommonFrame.Logical h D) :
    matrix (instructions h D t)*ᵥQatlib.Foundations.PureStateMath.Ket (PaidAECommonFrame.point h D u)=
      Qatlib.Foundations.PureStateMath.Ket (PaidAECommonFrame.point h D (flip h D t u)) := by
  have hh := context_basis (placement h D) (PaidAECommonFrame.point h D u)
    (PaidAEThreshold.instructions h t) (PaidAEThreshold.resources h t).1
    (PaidAEThreshold.point h u.1 u.2.1)
    (PaidAEThreshold.point h u.1 (u.2.1 ^^ PaidAEThreshold.predicate h t u.1))
    (by simpa only [run_reflectionCompile,ApplyGate,matrix] using
      PaidAEThreshold.basis h t u.1 u.2.1)
  rw [context_point,context_point] at hh
  simpa only [instructions,run_reflectionCompile,ApplyGate,matrix,flip] using hh

/-- Strong matrix identity on the existing common frame, not a new frame. -/
theorem intertwining (h D t : ℕ) :
    matrix (instructions h D t)*PaidAECommonFrame.frame h D=
      PaidAECommonFrame.frame h D*target h D t := by
  ext z u
  have hh : (matrix (instructions h D t)*PaidAECommonFrame.frame h D)*ᵥQatlib.Foundations.PureStateMath.Ket u=
      (PaidAECommonFrame.frame h D*target h D t)*ᵥQatlib.Foundations.PureStateMath.Ket u := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,PaidAECommonFrame.frame_ket,
      target_basis,PaidAECommonFrame.frame_ket]
    exact basis h D t u
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun hh z

theorem coherent (h D t : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) :
    matrix (instructions h D t)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)=
      PaidAECommonFrame.frame h D*ᵥ(target h D t*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun A => A*ᵥψ) (intertwining h D t)

theorem instructions_length (h D t : ℕ) :
    (instructions h D t).length=(PaidAEThreshold.instructions h t).length :=
  renameWord_length _ _

theorem instructions_length_le (h D t : ℕ) : (instructions h D t).length≤600*h+301 := by
  rw [instructions_length]
  exact (PaidAEThreshold.resources h t).2.1

theorem resources (h D t : ℕ) :
    reflectionLegal ((instructions h D t).map interpret) ∧
      QueryCount (reflectionCompile ((instructions h D t).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions h D t).map interpret))≤600*h+301 := by
  refine ⟨renameWord_legal (placement h D) _ (PaidAEThreshold.resources h t).1,
    queryCount_reflectionCompile _,?_⟩
  simpa only [gateCount_reflectionCompile,List.length_map,instructions_length] using
    (PaidAEThreshold.resources h t).2.1

theorem instructions_unitary (h D t : ℕ) :
    matrix (instructions h D t) ∈ Matrix.unitaryGroup (Reg (PaidAECommonFrame.physicalWidth h D)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources h D t).1

theorem inverse_matrix (h D t : ℕ) : matrix (inverseInstructions h D t)=(matrix (instructions h D t))ᴴ :=
  matrix_wordAdjoint _ (resources h D t).1

theorem inverse_intertwining (h D t : ℕ) :
    matrix (inverseInstructions h D t)*PaidAECommonFrame.frame h D=
      PaidAECommonFrame.frame h D*target h D t := by
  rw [inverse_matrix]
  have hh := adjoint_intertwining _ _ _ (instructions_unitary h D t)
    (target_unitary h D t) (intertwining h D t)
  simpa only [target_adjoint] using hh

theorem inverse_coherent (h D t : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) :
    matrix (inverseInstructions h D t)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)=
      PaidAECommonFrame.frame h D*ᵥ(target h D t*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun A => A*ᵥψ) (inverse_intertwining h D t)

theorem inverse_resources (h D t : ℕ) :
    reflectionLegal ((inverseInstructions h D t).map interpret) ∧
      (inverseInstructions h D t).length=(instructions h D t).length ∧
      QueryCount (reflectionCompile ((inverseInstructions h D t).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions h D t).map interpret))≤600*h+301 := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources h D t).1
  · simpa only [inverseInstructions,gateCount_reflectionCompile,List.length_map,
      wordAdjoint_length,instructions_length] using (PaidAEThreshold.resources h t).2.1

theorem zero_counter_target (D t : ℕ) : target 0 D t=1 := by
  ext u v
  simp [target,permMatrix,flip,PaidAEThreshold.predicate_zero,Matrix.one_apply]

theorem zero_counter_coherent (D t : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical 0 D)) :
    matrix (instructions 0 D t)*ᵥ(PaidAECommonFrame.frame 0 D*ᵥψ)=
      PaidAECommonFrame.frame 0 D*ᵥψ := by
  rw [coherent,zero_counter_target,Matrix.one_mulVec]

end QuantumAlgorithmResearch.DenseHistory.PaidAEThresholdContext
