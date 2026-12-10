import QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Actual finite threshold XOR for the QFT counter convention. Frozen's
bitVecEquiv is MSB-first, whereas the existing constant comparator reads
booleanWordLSBValue. The emitted word therefore renames only its counter
gate addresses by Fin.rev. Nodes and the final output wire keep their
original physical addresses; no SWAP or routing oracle is executed.

The single rectangular frame is independent of the threshold. Its counter
and output flag may be arbitrarily entangled; all fixed-capacity nodes
start and finish zero. The full output action is exact XOR of t<label,
without reducing t modulo the counter size. The literal inverse has the
same frame and logical action, derived from actual unitarity. At h=0 the
logical label is zero and the predicate false, but the actual finite word
and its charged resources are retained. Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEThreshold

open Matrix TaylorFiniteInstructions TaylorInstructionEmbedding
open TaylorLengthFlags TaylorConstantCompare FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev capacity (h : ℕ) : ℕ := 20*h+10
abbrev wireCount (h : ℕ) : ℕ := h+capacity h+1

def counterWire (h : ℕ) (i : Fin h) : Fin (wireCount h) :=
  ⟨i.val,by dsimp [wireCount]; have := i.isLt; omega⟩

def nodeWire (h : ℕ) (i : Fin (capacity h)) : Fin (wireCount h) :=
  ⟨h+i.val,by dsimp [wireCount]; have := i.isLt; omega⟩

def flagWire (h : ℕ) : Fin (wireCount h) := Fin.last (h+capacity h)

/-- A computable address permutation, with no executed permutation word. -/
def reverseWire (h : ℕ) (i : Fin (wireCount h)) : Fin (wireCount h) :=
  if hi : i.val<h then counterWire h (Fin.rev ⟨i.val,hi⟩) else i

theorem reverseWire_counter (h : ℕ) (i : Fin h) :
    reverseWire h (counterWire h i)=counterWire h (Fin.rev i) := by
  simp only [reverseWire,counterWire,dif_pos i.isLt]

theorem reverseWire_tail (h : ℕ) (i : Fin (wireCount h)) (hi : h ≤ i.val) :
    reverseWire h i=i := by simp only [reverseWire,dif_neg (by omega : ¬i.val < h)]

theorem reverseWire_involutive (h : ℕ) : Function.Involutive (reverseWire h) := by
  intro i
  by_cases hi : i.val<h
  · have he : counterWire h ⟨i.val,hi⟩=i := Fin.ext rfl
    calc
      reverseWire h (reverseWire h i)=
          reverseWire h (reverseWire h (counterWire h ⟨i.val,hi⟩)) := by rw [he]
      _ = counterWire h ⟨i.val,hi⟩ := by
        rw [reverseWire_counter,reverseWire_counter,Fin.rev_rev]
      _ = i := he
  · rw [reverseWire_tail h i (by omega),reverseWire_tail h i (by omega)]

def reverseEmbedding (h : ℕ) : Fin (wireCount h) ↪ Fin (wireCount h) where
  toFun := reverseWire h
  inj' := (reverseWire_involutive h).injective

theorem reverseEmbedding_node (h : ℕ) (i : Fin (capacity h)) :
    reverseEmbedding h (nodeWire h i)=nodeWire h i := by
  change reverseWire h (nodeWire h i)=nodeWire h i
  apply reverseWire_tail
  change h ≤ h+i.val
  omega

theorem reverseEmbedding_flag (h : ℕ) : reverseEmbedding h (flagWire h)=flagWire h := by
  change reverseWire h (flagWire h)=flagWire h
  apply reverseWire_tail
  change h ≤ h+capacity h
  omega

def source (h t : ℕ) : List (Instruction (wireCount h)) :=
  fixedActiveInstructions h (2^h-1) (t+1)

def instructions (h t : ℕ) : List (Instruction (wireCount h)) :=
  renameWord (reverseEmbedding h) (source h t)

def inverseInstructions (h t : ℕ) : List (Instruction (wireCount h)) :=
  wordAdjoint (instructions h t)

/-- All added nodes are zero, while the actual output bit is unrestricted. -/
def point (h : ℕ) (x : Reg h) (b : Bool) : Reg (wireCount h) :=
  booleanDAGInput h (capacity h) 1 x (fun _ => b)

theorem point_counter (h : ℕ) (x : Reg h) (b : Bool) (i : Fin h) :
    point h x b (counterWire h i)=x i := by
  simp [point,counterWire,booleanDAGInput,i.isLt]

theorem point_node (h : ℕ) (x : Reg h) (b : Bool) (i : Fin (capacity h)) :
    point h x b (nodeWire h i)=false := by
  have hn : h+i.val<h+capacity h := Nat.add_lt_add_left i.isLt h
  simp [point,nodeWire,booleanDAGInput,show ¬h+i.val<h by omega,hn]

theorem point_flag (h : ℕ) (x : Reg h) (b : Bool) :
    point h x b (flagWire h)=b := by
  simp [point,flagWire,booleanDAGInput,show ¬h+capacity h<h by omega]

theorem point_injective (h : ℕ) :
    Function.Injective (fun p : Reg h × Bool => point h p.1 p.2) := by
  intro p r he
  apply Prod.ext
  · funext i
    simpa only [point_counter] using congrFun he (counterWire h i)
  · simpa only [point_flag] using congrFun he (flagWire h)

/-- The actual input frame is identical for every t, including t outside
the counter range. This matrix is a proof object, not a free preparation. -/
noncomputable def frame (h : ℕ) : Matrix (Reg (wireCount h)) (Reg h × Bool) ℂ :=
  fun z p => Qatlib.Foundations.PureStateMath.Ket (point h p.1 p.2) z

theorem frame_ket (h : ℕ) (p : Reg h × Bool) :
    frame h*ᵥQatlib.Foundations.PureStateMath.Ket p=Qatlib.Foundations.PureStateMath.Ket (point h p.1 p.2) := by
  funext z
  simp [frame,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem frame_isometry (h : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame h) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext p r
  by_cases hpr : p=r
  · subst r
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,frame,Qatlib.Foundations.PureStateMath.Ket]
  · have hn : point h p.1 p.2≠point h r.1 r.2 := fun he => hpr (point_injective h he)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,frame,Qatlib.Foundations.PureStateMath.Ket,Ne.symm hn,hpr]

/-- Pure QFT-counter label, with no arithmetic truth supplied by a caller. -/
def predicate (h t : ℕ) (x : Reg h) : Bool := decide (t<(bitVecEquiv h x).val)

def flip (h t : ℕ) (p : Reg h × Bool) : Reg h × Bool :=
  (p.1,p.2 ^^ predicate h t p.1)

theorem flip_involutive (h t : ℕ) : Function.Involutive (flip h t) := by
  rintro ⟨x,b⟩
  simp [flip]

noncomputable def target (h t : ℕ) : Matrix (Reg h × Bool) (Reg h × Bool) ℂ :=
  permMatrix (flip h t)

theorem target_unitary (h t : ℕ) : target h t ∈ Matrix.unitaryGroup (Reg h × Bool) ℂ :=
  permMatrix_unitary (flip_involutive h t)

theorem target_adjoint (h t : ℕ) : (target h t)ᴴ=target h t :=
  permMatrix_conjTranspose (flip_involutive h t)

theorem target_basis (h t : ℕ) (p : Reg h × Bool) :
    target h t*ᵥQatlib.Foundations.PureStateMath.Ket p=Qatlib.Foundations.PureStateMath.Ket (flip h t p) :=
  applyGate_permMatrix_ket (flip_involutive h t) p

/-- Only the established LSB/MSB reversal identity is used; binary arithmetic
is not reproved or assumed through a comparator correctness field. -/
theorem lsb_reverse (h : ℕ) (x : Reg h) :
    booleanWordLSBValue h (fun i => x (Fin.rev i))=(bitVecEquiv h x).val := by
  simp only [booleanWordLSBValue,Fin.rev_rev]

private theorem active_predicate (h t : ℕ) (x : Reg h) :
    decide (t+1≤booleanWordLSBValue h (fun i => x (Fin.rev i)) ∧
      booleanWordLSBValue h (fun i => x (Fin.rev i))≤2^h-1)=predicate h t x := by
  rw [lsb_reverse]
  have hv := (bitVecEquiv h x).isLt
  unfold predicate
  rw [decide_eq_decide]
  omega

/-- Filled-flag version of the real fixed-capacity BooleanDAG placement.
Used nodes and every unused node remain physical zero bits. -/
private theorem fixed_point (h nodes c : ℕ) (hn : nodes≤c) (x : Reg h) (b : Bool) :
    wireContextExtend (flagEmbedding h nodes c hn) (ZeroStr (h+c+1))
      (booleanDAGInput h nodes 1 x (fun _ => b))=
      booleanDAGInput h c 1 x (fun _ => b) := by
  funext w
  by_cases hw : ∃ i,flagEmbedding h nodes c hn i=w
  · obtain ⟨i,rfl⟩ := hw
    rw [(wire_context_extend (h+nodes+1) (h+c+1)
      (flagEmbedding h nodes c hn) (ZeroStr (h+c+1))).1]
    by_cases hi : i.val<h
    · have hb : i.val<h+nodes := by omega
      simp [booleanDAGInput,flagEmbedding,hi,hb]
    · by_cases hb : i.val<h+nodes
      · have hc : i.val<h+c := by omega
        simp [booleanDAGInput,flagEmbedding,hi,hb,hc]
      · simp [booleanDAGInput,flagEmbedding,hi,hb,show ¬h+c<h by omega]
  · rw [(wire_context_extend (h+nodes+1) (h+c+1)
      (flagEmbedding h nodes c hn) (ZeroStr (h+c+1))).2.1 _ w hw]
    have hi : ¬w.val<h := by
      intro hlt
      apply hw
      refine ⟨⟨w.val,by omega⟩,?_⟩
      apply Fin.ext
      simp only [flagEmbedding,Function.Embedding.coeFn_mk,dif_pos (show w.val<h+nodes by omega)]
    have hf : w.val≠h+c := by
      intro he
      apply hw
      refine ⟨Fin.last (h+nodes),?_⟩
      rw [flagEmbedding_flag]
      apply Fin.ext
      simpa only [Fin.val_last] using he.symm
    have hc : w.val<h+c := by have := w.isLt; omega
    simp [ZeroStr,booleanDAGInput,hi,hc]

private theorem source_basis (h t : ℕ) (x : Reg h) (b : Bool) :
    matrix (source h t)*ᵥQatlib.Foundations.PureStateMath.Ket (point h (fun i => x (Fin.rev i)) b)=
      Qatlib.Foundations.PureStateMath.Ket (point h (fun i => x (Fin.rev i)) (b ^^ predicate h t x)) := by
  let p := activeProgram h (2^h-1) (t+1)
  have hp := fixed_active_basis h (2^h-1) (t+1) (ZeroStr (wireCount h))
    (fun i => x (Fin.rev i)) (fun _ => b)
  simp only [activeEmbedding,active_predicate] at hp
  erw [fixed_point h p.nodes (capacity h) (activeProgram_nodes_le h (2^h-1) (t+1))
    (fun i => x (Fin.rev i)) b,
    fixed_point h p.nodes (capacity h) (activeProgram_nodes_le h (2^h-1) (t+1))
    (fun i => x (Fin.rev i)) (b ^^ predicate h t x)] at hp
  simpa only [source,point,run_reflectionCompile,ApplyGate,matrix] using hp

private theorem reverse_context (h : ℕ) (s z : Reg (wireCount h)) :
    wireContextExtend (reverseEmbedding h) s z=fun i => z (reverseWire h i) := by
  funext i
  have hh := (wire_context_extend (wireCount h) (wireCount h) (reverseEmbedding h) s).1
    z (reverseWire h i)
  change wireContextExtend (reverseEmbedding h) s z (reverseWire h (reverseWire h i))=
    z (reverseWire h i) at hh
  rw [reverseWire_involutive h i] at hh
  exact hh

private theorem reverse_point (h : ℕ) (s : Reg (wireCount h)) (x : Reg h) (b : Bool) :
    wireContextExtend (reverseEmbedding h) s (point h (fun i => x (Fin.rev i)) b)=point h x b := by
  rw [reverse_context]
  funext i
  by_cases hi : i.val<h
  · let j : Fin h := ⟨i.val,hi⟩
    have he : i=counterWire h j := Fin.ext rfl
    rw [he,reverseWire_counter,point_counter,point_counter]
    exact congrArg x (Fin.rev_rev j)
  · rw [reverseWire_tail h i (by omega)]
    simp only [point,booleanDAGInput,dif_neg hi]

theorem source_legal (h t : ℕ) : reflectionLegal ((source h t).map interpret) :=
  (fixed_active_resources h (2^h-1) (t+1)).1

/-- Actual renamed finite word, exact for an arbitrary filled flag. -/
theorem basis (h t : ℕ) (x : Reg h) (b : Bool) :
    matrix (instructions h t)*ᵥQatlib.Foundations.PureStateMath.Ket (point h x b)=
      Qatlib.Foundations.PureStateMath.Ket (point h x (b ^^ predicate h t x)) := by
  have hp := source_basis h t x b
  have hh := context_basis (reverseEmbedding h) (ZeroStr (wireCount h)) (source h t)
    (source_legal h t) (point h (fun i => x (Fin.rev i)) b)
    (point h (fun i => x (Fin.rev i)) (b ^^ predicate h t x))
    (by simpa only [run_reflectionCompile,ApplyGate,matrix] using hp)
  rw [reverse_point,reverse_point] at hh
  simpa only [instructions,run_reflectionCompile,ApplyGate,matrix] using hh

theorem intertwining (h t : ℕ) : matrix (instructions h t)*frame h=frame h*target h t := by
  ext z p
  have hh : (matrix (instructions h t)*frame h)*ᵥQatlib.Foundations.PureStateMath.Ket p=(frame h*target h t)*ᵥQatlib.Foundations.PureStateMath.Ket p := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,frame_ket,target_basis,frame_ket]
    exact basis h t p.1 p.2
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun hh z

/-- Arbitrary counter/flag entanglement and no node-postselection. -/
theorem coherent (h t : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg h × Bool)) :
    matrix (instructions h t)*ᵥ(frame h*ᵥψ)=frame h*ᵥ(target h t*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun A => A*ᵥψ) (intertwining h t)

theorem resources (h t : ℕ) :
    reflectionLegal ((instructions h t).map interpret) ∧
      (instructions h t).length≤600*h+301 ∧
      QueryCount (reflectionCompile ((instructions h t).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions h t).map interpret))=(instructions h t).length := by
  have hs := fixed_active_resources h (2^h-1) (t+1)
  refine ⟨renameWord_legal (reverseEmbedding h) _ (source_legal h t),?_,queryCount_reflectionCompile _,?_⟩
  · simpa only [instructions,renameWord_length,source] using hs.2.1
  · simp only [gateCount_reflectionCompile,List.length_map]

theorem instructions_unitary (h t : ℕ) :
    matrix (instructions h t) ∈ Matrix.unitaryGroup (Reg (wireCount h)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources h t).1

theorem inverse_matrix (h t : ℕ) : matrix (inverseInstructions h t)=(matrix (instructions h t))ᴴ :=
  matrix_wordAdjoint _ (resources h t).1

theorem inverse_intertwining (h t : ℕ) :
    matrix (inverseInstructions h t)*frame h=frame h*target h t := by
  rw [inverse_matrix]
  have hh := adjoint_intertwining _ _ _ (instructions_unitary h t) (target_unitary h t) (intertwining h t)
  simpa only [target_adjoint] using hh

theorem inverse_coherent (h t : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg h × Bool)) :
    matrix (inverseInstructions h t)*ᵥ(frame h*ᵥψ)=frame h*ᵥ(target h t*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun A => A*ᵥψ) (inverse_intertwining h t)

theorem inverse_resources (h t : ℕ) :
    reflectionLegal ((inverseInstructions h t).map interpret) ∧
      (inverseInstructions h t).length=(instructions h t).length ∧
      QueryCount (reflectionCompile ((inverseInstructions h t).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions h t).map interpret))≤600*h+301 := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources h t).1
  · simpa only [inverseInstructions,gateCount_reflectionCompile,List.length_map,wordAdjoint_length] using
      (resources h t).2.1

theorem predicate_out_of_range (h t : ℕ) (x : Reg h) (ht : 2^h≤t) : predicate h t x=false := by
  have hv := (bitVecEquiv h x).isLt
  simp [predicate,show ¬t<(bitVecEquiv h x).val by omega]

theorem predicate_zero (t : ℕ) (x : Reg 0) : predicate 0 t x=false := by
  simp [predicate]

theorem target_zero (t : ℕ) : target 0 t=1 := by
  ext p r
  simp [target,permMatrix,flip,predicate_zero,Matrix.one_apply]

/-- Width zero has the genuine emitted word on eleven physical wires. Only
its logical action is identity; neither the word nor its fee is erased. -/
theorem zero_basis (t : ℕ) (x : Reg 0) (b : Bool) :
    matrix (instructions 0 t)*ᵥQatlib.Foundations.PureStateMath.Ket (point 0 x b)=Qatlib.Foundations.PureStateMath.Ket (point 0 x b) := by
  rw [basis,predicate_zero,Bool.xor_false]

theorem zero_length_le (t : ℕ) : (instructions 0 t).length≤301 := by
  simpa only [Nat.mul_zero,Nat.zero_add] using (resources 0 t).2.1

end QuantumAlgorithmResearch.DenseHistory.PaidAEThreshold
