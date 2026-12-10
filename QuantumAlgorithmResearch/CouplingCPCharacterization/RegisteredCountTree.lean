import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredTreeLayer
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandPrecision
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual source count load, same-bank four-leaf TREE and paid count adjoint.
The count DAG itself supplies every leaf bit. Original primitive accuracy and
smallness derive positive total; zero-probability original seeds are retained.
All physical output rows and source/reference coherences remain in scope.
Four encoded slots are required; general depth and source Kraus cleanup remain open. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGBlock
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
private def join {n k : ℕ} (s : Reg n) (t : Reg k) : Reg (n+k) := (regAppendEquiv n k).symm (s,t)
private theorem join_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) : join s t (i.castAdd k)=s i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).1 i=_
  rw [Equiv.apply_symm_apply]
private theorem join_right {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin k) : join s t (Fin.natAdd n i)=t i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).2 i=_
  rw [Equiv.apply_symm_apply]
noncomputable def frontProduct (n k : ℕ) : Matrix (Reg (n+k)) (Reg n × Reg k) ℂ :=
  fun r v => if r=(regAppendEquiv n k).symm v then 1 else 0
private theorem frontProduct_ket (n k : ℕ) (v : Reg n × Reg k) :
    frontProduct n k *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv n k).symm v) := by
  funext r; simp [frontProduct,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem frontProduct_gram (n k : ℕ) : (frontProduct n k).conjTranspose*frontProduct n k=1 := by
  have hf:=(regAppendEquiv n k).symm.injective
  ext a d
  simp [frontProduct,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
private theorem front_extend (n k : ℕ) (s : Reg n) (t : Reg k) :
    wireContextExtend (RegisteredTree.frontWires n k) (join (fun _ => false) t) s=join s t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change wireContextExtend (RegisteredTree.frontWires n k) _ s ((RegisteredTree.frontWires n k) j)=_
    rw [(wire_context_extend _ _ _ _).1,join_left]
  · have hn : ¬∃ a, (RegisteredTree.frontWires n k) a=Fin.natAdd n j := by
      rintro ⟨a,ha⟩; have hv:=congrArg Fin.val ha; have hi:=a.isLt
      change a.val=n+j.val at hv; omega
    rw [(wire_context_extend _ _ _ _).2.1 s _ hn,join_right,join_right]
private theorem front_embed (n k : ℕ) (t : Reg k) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) (r : Reg (n+k)) :
    wireContextEmbed (RegisteredTree.frontWires n k) (join (fun _ => false) t) ψ r=
      ψ ((regAppendEquiv n k) r).1*Qatlib.Foundations.PureStateMath.Ket t ((regAppendEquiv n k) r).2 := by
  have he (s : Reg n) : r=join s t ↔ ((regAppendEquiv n k) r).1=s ∧ ((regAppendEquiv n k) r).2=t := by
    rw [join,Equiv.eq_symm_apply]; exact Prod.ext_iff
  simp only [wireContextEmbed,front_extend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,he]
  by_cases ht : ((regAppendEquiv n k) r).2=t <;> simp [ht]
theorem word_front_operator (n k : ℕ) (gs : List FiniteGateCode) (hg : finiteWordLegal n gs=true) :
    finiteCodeWordMatrix (n+k) gs=
      (finiteCodeWordMatrix n gs ⊗ₖ (1 : Matrix (Reg k) (Reg k) ℂ)).submatrix (regAppendEquiv n k) (regAppendEquiv n k) := by
  ext s t
  have h:=RegisteredTree.word_context n k gs hg (join (fun _ => false) ((regAppendEquiv n k) t).2)
    (Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv n k) t).1)
  rw [wire_context_ket,front_extend] at h
  have he : join ((regAppendEquiv n k) t).1 ((regAppendEquiv n k) t).2=t := (regAppendEquiv n k).symm_apply_apply t
  rw [he] at h
  have hs:=congrFun h s
  simpa only [front_embed,ApplyGate,mulVec_ket_apply,Matrix.submatrix_apply,Matrix.kronecker_apply,
    Matrix.kroneckerMap,Matrix.of_apply,Matrix.one_apply,Qatlib.Foundations.PureStateMath.Ket] using hs

theorem word_front_product (n k : ℕ) (gs : List FiniteGateCode) (hg : finiteWordLegal n gs=true) :
    finiteCodeWordMatrix (n+k) gs*frontProduct n k=
      frontProduct n k*(finiteCodeWordMatrix n gs ⊗ₖ (1 : Matrix (Reg k) (Reg k) ℂ)) := by
  rw [word_front_operator n k gs hg]
  ext r v
  trans (finiteCodeWordMatrix n gs ⊗ₖ (1 : Matrix (Reg k) (Reg k) ℂ)) ((regAppendEquiv n k) r) v
  · simp only [frontProduct,Matrix.mul_apply,Matrix.submatrix_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Equiv.apply_symm_apply,Finset.mem_univ,if_true]
  · symm; simp [frontProduct,Matrix.mul_apply,Equiv.eq_symm_apply]

-- The actual count program's outputs occupy exactly the Tree's four count
-- words; source inputs and count nodes are external to the entire Tree word.
abbrev treeSize (c b : ℕ) (hb : 0 < b) := RegisteredTree.width c b hb+b
def countWire (c b : ℕ) (hb : 0 < b) (i : Fin (4*c)) : Fin (treeSize c b hb) :=
  (Fin.natAdd (RegisteredTree.coreWidth c b hb)
    ((i.castAdd 1).castAdd (RegisteredTree.choose c).nodes)).castAdd b
private theorem dag_no_output (m n : ℕ) (s : Reg m) :
    booleanDAGInput m n 0 s (fun _ => false)=join s (fun _ : Fin n => false) := by
  funext i
  refine Fin.addCases (m:=m) (n:=n) (fun a => ?_) (fun a => ?_) i
  · have ha:=a.isLt
    simp [booleanDAGInput,ha,join_left]
  · have ha : ¬ m+a.val < m := by omega
    simp [booleanDAGInput,ha,join_right]
private theorem leafOutput_expand (c b : ℕ) (hb : 0<b) (x : Reg (4*c)) (p q : Bool) :
    RegisteredTree.leafOutput c b hb x p q=
      join (join (RegisteredFrame.pack (RegisteredTree.massWidth c) b hb (fun _ => false) (fun _ => false) (fun _ => false) q)
        (join (join x (fun _ : Fin 1 => p)) (fun _ : Fin (RegisteredTree.choose c).nodes => false)))
        (fun _ => false) := by
  change join (join _ (booleanDAGInput _ _ 0 (join x (fun _ : Fin 1 => p)) (fun _ => false))) (fun _ => false)=_
  rw [dag_no_output]
private theorem leafOutput_count (c b : ℕ) (hb : 0<b) (x : Reg (4*c)) (p q : Bool) (i : Fin (4*c)) :
    RegisteredTree.leafOutput c b hb x p q (countWire c b hb i)=x i := by
  let r : Reg (RegisteredTree.coreWidth c b hb) := RegisteredFrame.pack (RegisteredTree.massWidth c) b hb (fun _ => false) (fun _ => false) (fun _ => false) q
  let z : Reg (RegisteredTree.bankWidth c) := join x (fun _ : Fin 1 => p)
  let t : Reg (RegisteredTree.tailWidth c) := join z (fun _ : Fin (RegisteredTree.choose c).nodes => false)
  let f : Reg (RegisteredTree.width c b hb) := join r t
  let j0 : Fin (RegisteredTree.width c b hb) :=
    Fin.natAdd (RegisteredTree.coreWidth c b hb) ((i.castAdd 1).castAdd (RegisteredTree.choose c).nodes)
  have h1:=join_left f (fun _ : Fin b => false) j0
  have h2:=join_right r t ((i.castAdd 1).castAdd (RegisteredTree.choose c).nodes)
  have h3:=join_left z (fun _ : Fin (RegisteredTree.choose c).nodes => false) (i.castAdd 1)
  have h4:=join_left x (fun _ : Fin 1 => p) i
  rw [leafOutput_expand]
  exact h1.trans (h2.trans (h3.trans h4))

private theorem leafOutput_outside (c b : ℕ) (hb : 0<b) (x y : Reg (4*c)) (p q : Bool)
    (i : Fin (treeSize c b hb)) (hi : ¬∃ j, countWire c b hb j=i) :
    RegisteredTree.leafOutput c b hb x p q i=RegisteredTree.leafOutput c b hb y p q i := by
  let r : Reg (RegisteredTree.coreWidth c b hb) := RegisteredFrame.pack (RegisteredTree.massWidth c) b hb (fun _ => false) (fun _ => false) (fun _ => false) q
  let zx : Reg (RegisteredTree.bankWidth c) := join x (fun _ : Fin 1 => p)
  let zy : Reg (RegisteredTree.bankWidth c) := join y (fun _ : Fin 1 => p)
  let tx : Reg (RegisteredTree.tailWidth c) := join zx (fun _ : Fin (RegisteredTree.choose c).nodes => false)
  let ty : Reg (RegisteredTree.tailWidth c) := join zy (fun _ : Fin (RegisteredTree.choose c).nodes => false)
  let fx : Reg (RegisteredTree.width c b hb) := join r tx
  let fy : Reg (RegisteredTree.width c b hb) := join r ty
  rw [leafOutput_expand,leafOutput_expand]
  change join fx (fun _ : Fin b => false) i=join fy (fun _ : Fin b => false) i
  revert hi
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · intro hi
    rw [join_left,join_left]
    change join r tx a=join r ty a
    revert hi
    refine Fin.addCases (m:=RegisteredTree.coreWidth c b hb) (n:=RegisteredTree.tailWidth c) (fun a => ?_) (fun a => ?_) a
    · intro _; rw [join_left,join_left]
    · intro hi
      rw [join_right,join_right]
      change join zx (fun _ : Fin (RegisteredTree.choose c).nodes => false) a=join zy (fun _ : Fin (RegisteredTree.choose c).nodes => false) a
      revert hi
      refine Fin.addCases (m:=RegisteredTree.bankWidth c) (n:=(RegisteredTree.choose c).nodes) (fun a => ?_) (fun a => ?_) a
      · intro hi
        rw [join_left,join_left]
        change join x (fun _ : Fin 1 => p) a=join y (fun _ : Fin 1 => p) a
        revert hi
        refine Fin.addCases (m:=4*c) (n:=1) (fun a => ?_) (fun a => ?_) a
        · intro hi; exact (hi ⟨a,rfl⟩).elim
        · intro _; rw [join_right,join_right]
      · intro _; rw [join_right,join_right]
  · intro _; rw [join_right,join_right]

variable {m c : ℕ}
abbrev width (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) := treeSize c b hb+(m+g.nodes)
def pack (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (x : Reg (4*c)) (p q : Bool) : Reg (width g b hb) :=
  join (RegisteredTree.leafOutput c b hb x p q) (booleanDAGInput m g.nodes 0 s (fun _ => false))
private def countIndex (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b)
    (i : Fin (m+g.nodes+4*c)) : ℕ :=
  if h : i.val < m+g.nodes then treeSize c b hb+i.val else
    (countWire c b hb ⟨i.val-(m+g.nodes),by have hi:=i.isLt; omega⟩).val

def countEmbedding (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :
    Fin (m+g.nodes+4*c) ↪ Fin (width g b hb) :=
  ⟨fun i => ⟨countIndex g b hb i,by
    have hi:=i.isLt
    unfold countIndex width
    split_ifs with h
    · omega
    · have hslot:=(countWire c b hb ⟨i.val-(m+g.nodes),by omega⟩).isLt
      omega⟩,by
    intro i j he
    have hv:=congrArg Fin.val he
    change countIndex g b hb i=countIndex g b hb j at hv
    have hi:=i.isLt; have hj:=j.isLt
    unfold countIndex at hv
    split_ifs at hv
    · apply Fin.ext; omega
    · have hs:=(countWire c b hb ⟨j.val-(m+g.nodes),by omega⟩).isLt; omega
    · have hs:=(countWire c b hb ⟨i.val-(m+g.nodes),by omega⟩).isLt; omega
    · apply Fin.ext
      dsimp only [countWire,Fin.val_castAdd,Fin.val_natAdd] at hv
      omega⟩

private theorem dag_output (m n o : ℕ) (s : Reg m) (x : Reg o) (i : Fin o) :
    booleanDAGInput m n o s x (Fin.natAdd (m+n) i)=x i := by
  have hi : ¬ m+n+i.val < m := by omega
  simp [booleanDAGInput,hi]
private theorem dag_prefix (m n o : ℕ) (s : Reg m) (x : Reg o) (i : Fin (m+n)) :
    booleanDAGInput m n o s x (i.castAdd o)=booleanDAGInput m n 0 s (fun _ => false) i := by
  simp only [booleanDAGInput,Fin.val_castAdd]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hi:=i.isLt; omega
private theorem embedding_output (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) (j : Fin (4*c)) :
    countEmbedding g b hb (Fin.natAdd (m+g.nodes) j)=(countWire c b hb j).castAdd (m+g.nodes) := by
  apply Fin.ext
  have hn : ¬ m+g.nodes+j.val < m+g.nodes := by omega
  simp [countEmbedding,countIndex,hn]
private theorem embedding_prefix (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) (j : Fin (m+g.nodes)) :
    countEmbedding g b hb (j.castAdd (4*c))=Fin.natAdd (treeSize c b hb) j := by
  apply Fin.ext
  simp [countEmbedding,countIndex,j.isLt]

theorem count_extend (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (x y : Reg (4*c)) (p q : Bool) :
    wireContextExtend (countEmbedding g b hb) (pack g b hb s x p q)
      (booleanDAGInput m g.nodes (4*c) s y)=pack g b hb s y p q := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · by_cases ha : ∃ j, countWire c b hb j=a
    · obtain ⟨j,rfl⟩ := ha
      rw [← embedding_output g b hb j,(wire_context_extend _ _ _ _).1,dag_output,
        embedding_output g b hb j]
      exact ((join_left _ _ _).trans (leafOutput_count c b hb y p q j)).symm
    · have hn : ¬∃ j, countEmbedding g b hb j=a.castAdd (m+g.nodes) := by
        rintro ⟨j,hj⟩
        have hv:=congrArg Fin.val hj
        change countIndex g b hb j=a.val at hv
        unfold countIndex at hv
        split_ifs at hv with h
        · have hi:=a.isLt; omega
        · apply ha
          refine ⟨⟨j.val-(m+g.nodes),by have hi:=j.isLt; omega⟩,?_⟩
          exact Fin.ext hv
      rw [(wire_context_extend _ _ _ _).2.1 _ _ hn]
      exact (join_left _ _ a).trans ((leafOutput_outside c b hb x y p q a ha).trans (join_left _ _ a).symm)
  · rw [← embedding_prefix g b hb a,(wire_context_extend _ _ _ _).1,embedding_prefix g b hb a]
    exact (dag_prefix m g.nodes (4*c) s y a).trans (join_right _ _ a).symm

def countLoad (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :=
  grandBooleanCode g.graph g.out (countEmbedding g b hb)
theorem countLoad_basis (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (x : Reg (4*c)) (p q : Bool) :
    ApplyGate (finiteCodeWordMatrix (width g b hb) (countLoad g b hb)) (Qatlib.Foundations.PureStateMath.Ket (pack g b hb s x p q))=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun j => x j ^^ g.value s j) p q) := by
  have h:=grandBooleanCode_basis g.graph g.out (countEmbedding g b hb) (pack g b hb s x p q) s x
  have hi:=congrArg (fun z => ApplyGate (finiteCodeWordMatrix (width g b hb) (countLoad g b hb)) (Qatlib.Foundations.PureStateMath.Ket z))
    (count_extend g b hb s x x p q)
  have he:=congrArg Qatlib.Foundations.PureStateMath.Ket (count_extend g b hb s x (booleanDAGOutput g.graph g.out s x) p q)
  exact hi.symm.trans (h.trans he)
theorem countLoad_resources (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :
    finiteWordLegal (width g b hb) (countLoad g b hb)=true ∧
    QueryCount (finiteCodeCircuit (width g b hb) (countLoad g b hb))=0 ∧
    GateCount (finiteCodeCircuit (width g b hb) (countLoad g b hb))=(countLoad g b hb).length ∧
    (countLoad g b hb).length ≤ 30*g.nodes+4*c :=
  grandBooleanCode_resources g.graph g.out (countEmbedding g b hb)
theorem countUnload_basis (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (p q : Bool) :
    ApplyGate (finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb)))
      (Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (g.value s) p q))=Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) p q) := by
  have hl:=(countLoad_resources g b hb).1
  have hu : (finiteCodeWordMatrix (width g b hb) (countLoad g b hb)).conjTranspose*
      finiteCodeWordMatrix (width g b hb) (countLoad g b hb)=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant _ _ hl).1
  have h:=countLoad_basis g b hb s (fun _ => false) p q
  simp only [Bool.false_xor] at h
  have hh:=congrArg (ApplyGate (finiteCodeWordMatrix (width g b hb) (countLoad g b hb)).conjTranspose) h
  change ApplyGate _ (ApplyGate _ _)=_ at hh
  rw [← applyGate_mul,hu,applyGate_one] at hh
  rw [finiteWordMatrix_adjoint _ _ hl]
  exact hh.symm

private theorem frontProduct_apply (n k : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k)) (r : Reg (n+k)) :
    (frontProduct n k *ᵥ ψ) r=ψ ((regAppendEquiv n k) r) := by
  simp [frontProduct,Matrix.mulVec,dotProduct,Equiv.eq_symm_apply]
private theorem rect_ket {I O : Type} [Fintype I] [DecidableEq I]
    (A : Matrix O I ℂ) (v : I) (r : O) : (A *ᵥ Qatlib.Foundations.PureStateMath.Ket v) r=A r v := by
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem tensor_ket {I O T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (A : Matrix O I ℂ) (v : I) (t : T) :
    (A ⊗ₖ (1 : Matrix T T ℂ)) *ᵥ Qatlib.Foundations.PureStateMath.Ket (v,t)=TensorState (A *ᵥ Qatlib.Foundations.PureStateMath.Ket v) (Qatlib.Foundations.PureStateMath.Ket t) := by
  funext r
  rcases r with ⟨a,b⟩
  simp only [rect_ket,Matrix.kronecker_apply,Matrix.one_apply,TensorState,Qatlib.Foundations.PureStateMath.Ket]
private theorem tensor_sum_left {I T K : Type} [Fintype K] (ψ : K → Qatlib.Foundations.PureStateMath.QState I) (φ : Qatlib.Foundations.PureStateMath.QState T) :
    TensorState (∑ k,ψ k) φ=∑ k,TensorState (ψ k) φ := by
  funext r; simp only [TensorState,Finset.sum_apply,Finset.sum_mul]
private theorem tensor_smul_left {I T : Type} (ψ : Qatlib.Foundations.PureStateMath.QState I) (φ : Qatlib.Foundations.PureStateMath.QState T) (a : ℂ) :
    TensorState (a • ψ) φ=a • TensorState ψ φ := by
  funext r; simp [TensorState,mul_assoc]

private theorem treeInputs_ket (c b : ℕ) (hb : 0 < b) (t : Bool) (x : Reg (4*c)) :
    RegisteredTree.twoInputs c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (t,x)=Qatlib.Foundations.PureStateMath.Ket (RegisteredTree.leafOutput c b hb x false t) := by
  have hbefore : RegisteredTree.beforeRoot c *ᵥ Qatlib.Foundations.PureStateMath.Ket (t,x)=Qatlib.Foundations.PureStateMath.Ket (t,RegisteredTree.leafBank c x false) := by
    funext r; simp [RegisteredTree.beforeRoot,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  have hin : RegisteredTree.allInputs c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (t,RegisteredTree.leafBank c x false)=
      Qatlib.Foundations.PureStateMath.Ket (RegisteredTree.frame c b hb (RegisteredTree.leafBank c x false) (fun _ => false) (fun _ => false) t) := by
    funext r; simp [RegisteredTree.allInputs,RegisteredTree.inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  have he (s : Reg (RegisteredTree.width c b hb)) :
      RegisteredTree.zeroExtension (RegisteredTree.width c b hb) b *ᵥ Qatlib.Foundations.PureStateMath.Ket s=Qatlib.Foundations.PureStateMath.Ket (join s (fun _ => false)) := by
    funext r; simp [RegisteredTree.zeroExtension,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]; rfl
  rw [RegisteredTree.twoInputs,← Matrix.mulVec_mulVec,hbefore,← Matrix.mulVec_mulVec,hin,he]
  rfl

variable {m c : ℕ}
noncomputable def inputColumns (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) : Matrix (Reg (width g b hb)) (Reg m) ℂ :=
  fun r s => if r=pack g b hb s (fun _ => false) false false then 1 else 0
private theorem inputColumns_ket (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) (s : Reg m) :
    inputColumns g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) false false) := by
  funext r; simp [inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
noncomputable def pullback (g : GrandDAGBlock m (Fin (4*c))) :
    Matrix ((Bool × Reg (4*c)) × Reg (m+g.nodes)) (Reg m) ℂ :=
  fun r s => if r=((false,g.value s),booleanDAGInput m g.nodes 0 s (fun _ => false)) then 1 else 0
private theorem pullback_ket (g : GrandDAGBlock m (Fin (4*c))) (s : Reg m) :
    pullback g *ᵥ Qatlib.Foundations.PureStateMath.Ket s=Qatlib.Foundations.PureStateMath.Ket ((false,g.value s),booleanDAGInput m g.nodes 0 s (fun _ => false)) := by
  funext r; simp [pullback,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem pullback_gram (g : GrandDAGBlock m (Fin (4*c))) : (pullback g).conjTranspose*pullback g=1 := by
  have hf : Function.Injective (fun s : Reg m => ((false,g.value s),booleanDAGInput m g.nodes 0 s (fun _ => false))) := by
    intro s t h
    have he:=congrArg Prod.snd h
    funext i
    have hi:=congrFun he (i.castAdd g.nodes)
    simpa only [booleanDAGInput,Fin.val_castAdd,dif_pos i.isLt] using hi
  ext a d
  simp [pullback,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
noncomputable def loadedInputs (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :=
  frontProduct (treeSize c b hb) (m+g.nodes)*
    (RegisteredTree.twoInputs c b hb ⊗ₖ (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*pullback g
noncomputable def loadedIdeal (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :=
  frontProduct (treeSize c b hb) (m+g.nodes)*
    (RegisteredTree.twoIdeal c b hb ⊗ₖ (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*pullback g
private theorem loadedInputs_ket (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) (s : Reg m) :
    loadedInputs g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (g.value s) false false) := by
  rw [loadedInputs,← Matrix.mulVec_mulVec,pullback_ket,← Matrix.mulVec_mulVec,tensor_ket,treeInputs_ket,
    tensorState_ket_ket,frontProduct_ket]
  rfl
private theorem loadedIdeal_ket (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) (s : Reg m) :
    loadedIdeal g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
      ∑ p : Bool, ∑ q : Bool, RegisteredTree.leafAmplitude c (g.value s) p q •
        Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (g.value s) p q) := by
  rw [loadedIdeal,← Matrix.mulVec_mulVec,pullback_ket,← Matrix.mulVec_mulVec,tensor_ket,RegisteredTree.twoIdeal_preparation,
    tensor_sum_left]
  simp only [tensor_sum_left,tensor_smul_left,Matrix.mulVec_sum,Matrix.mulVec_smul,tensorState_ket_ket,frontProduct_ket]
  rfl

theorem countLoad_columns (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :
    finiteCodeWordMatrix (width g b hb) (countLoad g b hb)*inputColumns g b hb=loadedInputs g b hb := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro s
  rw [← Matrix.mulVec_mulVec,inputColumns_ket,loadedInputs_ket]
  simpa only [Bool.false_xor, ApplyGate] using countLoad_basis g b hb s (fun _ => false) false false
noncomputable def idealOutput (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) : Matrix (Reg (width g b hb)) (Reg m) ℂ :=
  fun r s => (∑ p : Bool, ∑ q : Bool, RegisteredTree.leafAmplitude c (g.value s) p q •
    Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) p q)) r
private theorem idealOutput_ket (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) (s : Reg m) :
    idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
      ∑ p : Bool, ∑ q : Bool, RegisteredTree.leafAmplitude c (g.value s) p q •
        Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) p q) := by
  funext r; simp [idealOutput,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
theorem countUnload_ideal (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :
    finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb))*loadedIdeal g b hb=idealOutput g b hb := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro s
  rw [← Matrix.mulVec_mulVec,loadedIdeal_ket,idealOutput_ket]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun z => RegisteredTree.leafAmplitude c (g.value s) p q • z) (countUnload_basis g b hb s p q)

def word (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :=
  countLoad g b hb++RegisteredTree.twoDepthWord c b hb++finiteWordAdjoint (countLoad g b hb)

theorem word_resources (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :
    finiteWordLegal (width g b hb) (word g b hb)=true ∧
    QueryCount (finiteCodeCircuit (width g b hb) (word g b hb))=0 ∧
    GateCount (finiteCodeCircuit (width g b hb) (word g b hb))=(word g b hb).length ∧
    (word g b hb).length=2*(countLoad g b hb).length+(RegisteredTree.twoDepthWord c b hb).length := by
  have ha:=countLoad_resources g b hb
  have ht:=RegisteredTree.twoDepth_resources c b hb
  have he:=RegisteredTree.word_legal (n:=treeSize c b hb) (k:=m+g.nodes) _ ht.1
  have hi:=finite_gate_word_paid_adjoint_semantics (width g b hb) (countLoad g b hb) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) ha.1
  have hl : finiteWordLegal (width g b hb) (word g b hb)=true := by
    simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨ha.1,he⟩,hi.1⟩
  refine ⟨hl,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,?_⟩
  simp only [word,List.length_append,hi.2.1]; omega

private theorem kron_sub_left {I O T : Type} (A B : Matrix O I ℂ) (C : Matrix T T ℂ) :
    (A-B) ⊗ₖ C=A ⊗ₖ C-B ⊗ₖ C := by
  ext r v
  rcases r with ⟨o,t⟩
  rcases v with ⟨i,u⟩
  simp only [Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]

theorem wholeError_factor (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) :
    finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb=
      finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb))*
        frontProduct (treeSize c b hb) (m+g.nodes)*
        ((finiteCodeWordMatrix (treeSize c b hb) (RegisteredTree.twoDepthWord c b hb)*RegisteredTree.twoInputs c b hb-
          RegisteredTree.twoIdeal c b hb) ⊗ₖ (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*pullback g := by
  have ht:=RegisteredTree.twoDepth_resources c b hb
  have hf:=word_front_product (treeSize c b hb) (m+g.nodes) (RegisteredTree.twoDepthWord c b hb) ht.1
  have hm : finiteCodeWordMatrix (width g b hb) (RegisteredTree.twoDepthWord c b hb)*loadedInputs g b hb=
      frontProduct (treeSize c b hb) (m+g.nodes)*
        ((finiteCodeWordMatrix (treeSize c b hb) (RegisteredTree.twoDepthWord c b hb)*RegisteredTree.twoInputs c b hb) ⊗ₖ
          (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*pullback g := by
    have hk : (finiteCodeWordMatrix (treeSize c b hb) (RegisteredTree.twoDepthWord c b hb) ⊗ₖ
        (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*
        (RegisteredTree.twoInputs c b hb ⊗ₖ (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))=
        ((finiteCodeWordMatrix (treeSize c b hb) (RegisteredTree.twoDepthWord c b hb)*RegisteredTree.twoInputs c b hb) ⊗ₖ
          (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rw [loadedInputs,← Matrix.mul_assoc,← Matrix.mul_assoc,hf,
      Matrix.mul_assoc (frontProduct (treeSize c b hb) (m+g.nodes)) _ _,hk]

  rw [word,finiteWordMatrix_append,finiteWordMatrix_append,Matrix.mul_assoc,Matrix.mul_assoc,countLoad_columns,hm,
    ← countUnload_ideal g b hb]
  simp only [loadedIdeal,kron_sub_left,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

/-- Actual count load, whole two-depth TREE and actual paid count adjoint.
All source rows, count values, failures and dirty approximate residuals are
kept; only the ideal output's exact cleanup is used in the hybrid. -/
theorem whole_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) :
    ‖((finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb) ⊗ₖ
      (1 : Matrix R R ℂ))‖ ≤ 24/((2^b : ℕ) : ℝ) := by
  have hP:=isometry_norm_le (frontProduct_gram (treeSize c b hb) (m+g.nodes))
  have hQ:=isometry_norm_le (pullback_gram g)
  have hl:=(countLoad_resources g b hb).1
  have ha:=finite_gate_word_paid_adjoint_semantics (width g b hb) (countLoad g b hb) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) hl
  have hU:=isometry_norm_le (Matrix.mem_unitaryGroup_iff'.mp
    (finite_code_word_determinant_invariant (width g b hb) (finiteWordAdjoint (countLoad g b hb)) ha.1).1)
  have hUP : ‖finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb))*frontProduct (treeSize c b hb) (m+g.nodes)‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hU hP (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hbase : ‖finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb‖ ≤ 24/((2^b : ℕ) : ℝ) := by
    rw [wholeError_factor]
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hQ).trans
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hUP).trans
    exact RegisteredTree.twoDepth_reference_error (R:=Reg (m+g.nodes)) c b hb hb2
  have hI : ‖(1 : Matrix R R ℂ)‖ ≤ 1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  exact (l2_norm_kronecker_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hI).trans hbase)

-- The original source's finite state index is encoded injectively; this is
-- independent of whether its computed count banks happen to coincide.
noncomputable def stateColumns (m n : ℕ) : Matrix (Reg m) (Fin n) ℂ :=
  fun s a => if s=GrandDAGScan.bits m a.val then 1 else 0
private theorem stateColumns_gram (m n : ℕ) (hN : n ≤ 2^m) : (stateColumns m n).conjTranspose*stateColumns m n=1 := by
  have hf : Function.Injective (fun a : Fin n => GrandDAGScan.bits m a.val) := by
    intro a b h
    have he : grandEncode m a=grandEncode m b := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simpa only [grandEncode,GrandDAGScan.bits,BitVec.getLsbD_ofNat,hi,decide_true,Bool.true_and] using congrFun h ⟨i,hi⟩
    have hd:=congrArg (grandDecode n) he
    simpa only [grandDecode_encode m hN,Option.some.injEq] using hd
  ext a d
  simp [stateColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

theorem encoded_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (g : GrandDAGBlock m (Fin (4*c))) (n b : ℕ) (hN : n ≤ 2^m) (hb : 0 < b) (hb2 : 2 ≤ b) :
    ‖((finiteCodeWordMatrix (width g b hb) (word g b hb)*(inputColumns g b hb*stateColumns m n)-
      idealOutput g b hb*stateColumns m n) ⊗ₖ (1 : Matrix R R ℂ))‖ ≤ 24/((2^b : ℕ) : ℝ) := by
  have hI : ‖(1 : Matrix R R ℂ)‖ ≤ 1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  have hS:=isometry_norm_le (stateColumns_gram m n hN)
  have hSr : ‖stateColumns m n ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 :=
    (l2_norm_kronecker_le _ _).trans ((mul_le_mul hS hI (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hf : finiteCodeWordMatrix (width g b hb) (word g b hb)*(inputColumns g b hb*stateColumns m n)-
      idealOutput g b hb*stateColumns m n=
      (finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb)*stateColumns m n := by
    rw [Matrix.sub_mul,Matrix.mul_assoc]
  rw [hf]
  have hK : ((finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb)*stateColumns m n) ⊗ₖ
      (1 : Matrix R R ℂ)=
      ((finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb) ⊗ₖ (1 : Matrix R R ℂ))*
        (stateColumns m n ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hK]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hSr).trans (whole_reference_error g b hb hb2))

namespace Source
variable {m B R J k n κ : ℕ} {S : CouplingSource (Fin n)}
private theorem output_four (hcap : 2^R*2^J=4) : GrandDAGCounts.OutputWidth R J k=4*(k+1) := by
  unfold GrandDAGCounts.OutputWidth
  rw [← Nat.mul_assoc,hcap]
def fourArray (κ : ℕ) (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*m) (Fin (2*B))) (k : ℕ) (hB : 0 < B) (hcap : 2^R*2^J=4) :
    GrandDAGBlock m (Fin (4*(k+1))) :=
  (GrandDAGCounts.array κ pre prob ratio k hB).select (Fin.cast (output_four hcap).symm)
def leafIndex (hcap : 2^R*2^J=4) : GrandDAGCounts.Position R J ≃ Fin 4 :=
  finProdFinEquiv.trans (finCongr hcap)
private def flatIndex (c : ℕ) (r : Fin 4) (j : Fin c) : Fin (4*c) :=
  ⟨r.val*c+j.val,by have hr:=r.isLt; have hj:=j.isLt; have hrc : r.val*c   ≤   3*c := Nat.mul_le_mul_right c (by omega); omega⟩
private theorem index_four (hcap : 2^R*2^J=4) (p : GrandDAGCounts.Position R J) (j : Fin (k+1)) :
    Fin.cast (output_four hcap).symm (flatIndex (k+1) (leafIndex hcap p) j)=GrandDAGCounts.index p j := by
  apply Fin.ext
  change (p.2.val+2^J*p.1.val)*(k+1)+j.val=
    (j.val+(k+1)*p.2.val)+(2^J*(k+1))*p.1.val
  ring

private theorem leafMass_decode (c : ℕ) (x : Reg (4*c)) (r : Fin 4) :
    RegisteredTree.leafMass c x r=booleanWordLSBValue c (fun j => x (flatIndex c r j)) := by
  rw [RegisteredTree.leafMass,RegisteredTree.leaf_value]
  congr 1
  funext j
  have he : RegisteredTree.leafSlot c r j=(flatIndex c r j).castAdd 1 := Fin.ext rfl
  change join x (fun _ : Fin 1 => false) (RegisteredTree.leafSlot c r j)=_
  rw [he,join_left]

theorem value_four_count (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
    (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=(P.lookup a r j).isSome)
    (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
      pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
    (k : ℕ) (hB : 0 < B) (hcap : 2^R*2^J=4) (a : Fin n) (p : GrandDAGCounts.Position R J) :
    RegisteredTree.leafMass (k+1) ((fourArray κ pre prob ratio k hB hcap).value (GrandDAGScan.bits m a.val)) (leafIndex hcap p)=
      GrandDAGCounts.sourceCount κ prob ratio k G P a p := by
  rw [leafMass_decode]
  have hv:=GrandDAGCounts.value_array_count G P pre prob ratio hflag hraw k hB a p
  change booleanWordLSBValue (k+1) _=GrandDAGCounts.sourceCount κ prob ratio k G P a p at hv
  rw [← hv]
  congr 1
  funext j
  change (GrandDAGCounts.array κ pre prob ratio k hB).value (GrandDAGScan.bits m a.val)
    (Fin.cast (output_four hcap).symm (flatIndex (k+1) (leafIndex hcap p) j))=_
  rw [index_four]

private theorem totalMass_sum (c : ℕ) (x : Reg (4*c)) :
    RegisteredTree.totalMass c x=∑ r : Fin 4, RegisteredTree.leafMass c x r := by
  simp [RegisteredTree.totalMass,RegisteredTree.leftMass,RegisteredTree.rightMass,Fin.sum_univ_succ,add_assoc]
private theorem sum_padded (N κ s : ℕ) (hκ : κ   ≤   N) (f : Fin κ × Fin s → ℕ) :
    (∑ p : Fin N × Fin s, if hr : p.1.val<κ then f (⟨p.1.val,hr⟩,p.2) else 0)=∑ p : Fin κ × Fin s, f p := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hκ
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_add]
  have hpad (r : Fin d) : ¬κ+r.val<κ := by omega
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  simp [hpad]

theorem total_four_count (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
    (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=(P.lookup a r j).isSome)
    (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
      pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
    (hκ : κ   ≤   2^R) (k : ℕ) (hB : 0 < B) (hcap : 2^R*2^J=4) (a : Fin n) :
    RegisteredTree.totalMass (k+1) ((fourArray κ pre prob ratio k hB hcap).value (GrandDAGScan.bits m a.val))=
      ∑ i : Fin κ × Fin (2^J), GrandNumericalFields.slotCount G P (GrandDAGCounts.fields n κ prob ratio) (2^k) a i := by
  rw [totalMass_sum,← (leafIndex hcap).sum_comp]
  simp_rw [value_four_count G P pre prob ratio hflag hraw k hB hcap a]
  exact sum_padded _ _ _ hκ _

theorem total_positive_of_primitive (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G (2^J))
    (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=(P.lookup a r j).isSome)
    (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
      pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
    (hκ : κ  ≤  2^R) (k : ℕ) (hB : 0 < B) (hcap : 2^R*2^J=4)
    (hp : ∀ r, 0 < ((GrandDAGCounts.fields n κ prob ratio).probability r).2)
    (hd : ∀ x a, 0 < ((GrandDAGCounts.fields n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0  ≤  C) (hep : 0  ≤  ep) (her : 0  ≤  er)
    (hC : ∀ x a, π.prob x/π.prob a  ≤  C)
    (hpe : ∀ r, |(GrandDAGCounts.fields n κ prob ratio).probabilityValue r-G.probability r|  ≤  ep)
    (hre : ∀ x a, |(GrandDAGCounts.fields n κ prob ratio).ratioValue x a-π.prob x/π.prob a|  ≤  er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1) (a : Fin n) :
    0 < RegisteredTree.totalMass (k+1) ((fourArray κ pre prob ratio k hB hcap).value (GrandDAGScan.bits m a.val)) := by
  let D:=GrandDAGCounts.fields n κ prob ratio
  have hc:=grand_normalized_counts G π P D hp hd (2^k) (by positivity) (C*ep+er+ep*er)
    (slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her hC hpe hre) hsmall a
  have hz : 0<∑ i : Fin κ × Fin (2^J), (GrandNumericalFields.slotCount G P D (2^k) a i : ℝ)/((2^k : ℕ) : ℝ) := hc.1
  by_contra hn
  have hzero : RegisteredTree.totalMass (k+1) ((fourArray κ pre prob ratio k hB hcap).value (GrandDAGScan.bits m a.val))=0 := Nat.eq_zero_of_not_pos hn
  have hsum : (∑ i : Fin κ × Fin (2^J), GrandNumericalFields.slotCount G P D (2^k) a i)=0 :=
    (total_four_count G P pre prob ratio hflag hraw hκ k hB hcap a).symm.trans hzero
  have hreal : (∑ i : Fin κ × Fin (2^J), (GrandNumericalFields.slotCount G P D (2^k) a i : ℝ))=0 := by exact_mod_cast hsum
  rw [← Finset.sum_div,hreal,zero_div] at hz
  exact (lt_irrefl 0) hz

-- Ordinary primitive promises are shared by the terminal source consumers.
section Primitive
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G (2^J))
variable (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
variable (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=(P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
  pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
variable (hκ : κ ≤ 2^R) (k : ℕ) (hB : 0 < B) (hcap : 2^R*2^J=4)
variable (hp : ∀ r, 0 < ((GrandDAGCounts.fields n κ prob ratio).probability r).2)
variable (hd : ∀ x a, 0 < ((GrandDAGCounts.fields n κ prob ratio).ratio x a).2)
variable (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
variable (hC : ∀ x a, π.prob x/π.prob a ≤ C)
variable (hpe : ∀ r, |(GrandDAGCounts.fields n κ prob ratio).probabilityValue r-G.probability r| ≤ ep)
variable (hre : ∀ x a, |(GrandDAGCounts.fields n κ prob ratio).ratioValue x a-π.prob x/π.prob a| ≤ er)
variable (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
include hflag hraw hκ hp hd hC0 hep her hC hpe hre hsmall

theorem normalized_source_column (b : ℕ) (hb : 0 < b) (a : Fin n) :
    let g:=fourArray κ pre prob ratio k hB hcap
    let x:=g.value (GrandDAGScan.bits m a.val)
    0 < RegisteredTree.totalMass (k+1) x ∧
      idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (GrandDAGScan.bits m a.val)=
        ∑ p : Bool, ∑ q : Bool,
          (Real.sqrt ((GrandDAGCounts.sourceCount κ prob ratio k G P a
            ((leafIndex hcap).symm (if p then (if q then 3 else 2) else (if q then 1 else 0))) : ℝ)/
              RegisteredTree.totalMass (k+1) x) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (pack g b hb (GrandDAGScan.bits m a.val) (fun _ => false) p q) := by
  dsimp only
  have ht:=total_positive_of_primitive G π P pre prob ratio hflag hraw hκ k hB hcap hp hd
    C ep er hC0 hep her hC hpe hre hsmall a
  refine ⟨ht,?_⟩
  rw [idealOutput_ket]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [RegisteredTree.leafAmplitude_normalized _ _ p q ht]
  have hv:=value_four_count G P pre prob ratio hflag hraw k hB hcap a
    ((leafIndex hcap).symm (if p then (if q then 3 else 2) else (if q then 1 else 0)))
  rw [Equiv.apply_symm_apply] at hv
  rw [hv]

theorem source_coefficient_error (a : Fin n) :
    let g:=fourArray κ pre prob ratio k hB hcap
    let x:=g.value (GrandDAGScan.bits m a.val)
    (∑ i : Fin κ × Fin (2^J),
      (Real.sqrt ((RegisteredTree.leafMass (k+1) x (leafIndex hcap (Fin.castLE hκ i.1,i.2)) : ℝ)/RegisteredTree.totalMass (k+1) x)-
        Real.sqrt (originalSlotWeight G π P a i))^2) ≤
      2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) := by
  dsimp only
  let D:=GrandDAGCounts.fields n κ prob ratio
  have hc:=grand_normalized_counts G π P D hp hd (2^k) (by positivity) (C*ep+er+ep*er)
    (slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her hC hpe hre) hsmall a
  have ht:=total_positive_of_primitive G π P pre prob ratio hflag hraw hκ k hB hcap hp hd
    C ep er hC0 hep her hC hpe hre hsmall a
  have hscale : ((2^k : ℕ) : ℝ)≠0 := by positivity
  have hT : (RegisteredTree.totalMass (k+1)
      ((fourArray κ pre prob ratio k hB hcap).value (GrandDAGScan.bits m a.val)) : ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt ht)
  have hratio (i : Fin κ × Fin (2^J)) :
      (RegisteredTree.leafMass (k+1) ((fourArray κ pre prob ratio k hB hcap).value (GrandDAGScan.bits m a.val))
        (leafIndex hcap (Fin.castLE hκ i.1,i.2)) : ℝ)/
        RegisteredTree.totalMass (k+1) ((fourArray κ pre prob ratio k hB hcap).value (GrandDAGScan.bits m a.val))=
      ((GrandNumericalFields.slotCount G P D (2^k) a i : ℝ)/((2^k : ℕ) : ℝ))/
        (∑ j : Fin κ × Fin (2^J), (GrandNumericalFields.slotCount G P D (2^k) a j : ℝ)/((2^k : ℕ) : ℝ)) := by
    rw [value_four_count G P pre prob ratio hflag hraw k hB hcap a]
    simp only [GrandDAGCounts.sourceCount,Fin.val_castLE,dif_pos i.1.isLt]
    rw [← Finset.sum_div,← Nat.cast_sum]
    change _=(_/((2^k : ℕ) : ℝ))/((∑ j, GrandNumericalFields.slotCount G P (GrandDAGCounts.fields n κ prob ratio) (2^k) a j : ℕ)/((2^k : ℕ) : ℝ))
    rw [← total_four_count G P pre prob ratio hflag hraw hκ k hB hcap a]
    field_simp
    rfl
  simp_rw [hratio]
  exact hc.2.2.2
end Primitive
end Source

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree
