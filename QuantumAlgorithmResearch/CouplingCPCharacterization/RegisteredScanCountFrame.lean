import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPreparedError
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredCountTree
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The original count graph loads directly into the ordered scan's leaf
bank. Source inputs and count nodes are appended beyond the complete scan
register. Prefix labels are excluded from the count embedding, so paid count
unloading applies to every ideal label and both target values. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCountFrame

set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass GrandDAGBlock
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical
attribute [local irreducible] RegisteredScanChooser.choose
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

private def join {n k : ℕ} (s : Reg n) (t : Reg k) : Reg (n+k) :=
  (regAppendEquiv n k).symm (s,t)
private theorem join_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) :
    join s t (i.castAdd k)=s i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).1 i=_
  rw [Equiv.apply_symm_apply]
private theorem join_right {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin k) :
    join s t (Fin.natAdd n i)=t i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).2 i=_
  rw [Equiv.apply_symm_apply]

def bank (c p : ℕ) (x : Reg (slots p*c)) (u : Reg p) : Reg (bankWidth c p) := join x u

theorem bank_leaf (c p : ℕ) (x : Reg (slots p*c)) (u : Reg p) (i : Fin (slots p*c)) :
    bank c p x u (i.castAdd p)=x i := join_left _ _ i

theorem bank_prefix (c p : ℕ) (x : Reg (slots p*c)) (u : Reg p) (k : Fin p) :
    bank c p x u (prefixSlot c p k)=u k := join_right _ _ k

def countWire (c p b : ℕ) (hb : 0 < b) (i : Fin (slots p*c)) :
    Fin (RegisteredScanLayer.width c p b hb) :=
  RegisteredScanLayer.bankWire c p b hb (i.castAdd p)

private theorem dag_no_output (m n : ℕ) (s : Reg m) :
    booleanDAGInput m n 0 s (fun _ => false)=join s (fun _ : Fin n => false) := by
  funext i
  refine Fin.addCases (m:=m) (n:=n) (fun a => ?_) (fun a => ?_) i
  · have ha:=a.isLt
    simp [booleanDAGInput,ha,join_left]
  · have ha : ¬m+a.val < m := by omega
    simp [booleanDAGInput,ha,join_right]

private theorem frame_expand (c p b : ℕ) (hb : 0 < b) (x : Reg (slots p*c)) (u : Reg p)
    (raw : Reg (2*massWidth c p)) (y : Reg b) (t : Bool) :
    RegisteredScanLayer.frame c p b hb (bank c p x u) raw y t=
      join (RegisteredFrame.pack (massWidth c p) b hb raw (fun _ => false) y t)
        (join (bank c p x u) (fun _ : Fin (RegisteredScanChooser.nodeCount c p) => false)) := by
  change join _ (booleanDAGInput _ _ 0 (bank c p x u) (fun _ => false))=_
  rw [dag_no_output]

private theorem frame_count (c p b : ℕ) (hb : 0 < b) (x : Reg (slots p*c)) (u : Reg p)
    (raw : Reg (2*massWidth c p)) (y : Reg b) (t : Bool) (i : Fin (slots p*c)) :
    RegisteredScanLayer.frame c p b hb (bank c p x u) raw y t (countWire c p b hb i)=x i :=
  (RegisteredScanLayer.frame_bank c p b hb _ raw y t (i.castAdd p)).trans (bank_leaf c p x u i)

private theorem frame_outside (c p b : ℕ) (hb : 0 < b) (x z : Reg (slots p*c)) (u : Reg p)
    (raw : Reg (2*massWidth c p)) (y : Reg b) (t : Bool)
    (i : Fin (RegisteredScanLayer.width c p b hb)) (hi : ¬∃ j, countWire c p b hb j=i) :
    RegisteredScanLayer.frame c p b hb (bank c p x u) raw y t i=
      RegisteredScanLayer.frame c p b hb (bank c p z u) raw y t i := by
  let core : Reg (RegisteredScanLayer.coreWidth c p b hb) :=
    RegisteredFrame.pack (massWidth c p) b hb raw (fun _ => false) y t
  let tx : Reg (RegisteredScanLayer.tailWidth c p) :=
    join (bank c p x u) (fun _ : Fin (RegisteredScanChooser.nodeCount c p) => false)
  let tz : Reg (RegisteredScanLayer.tailWidth c p) :=
    join (bank c p z u) (fun _ : Fin (RegisteredScanChooser.nodeCount c p) => false)
  rw [frame_expand,frame_expand]
  change join core tx i=join core tz i
  revert hi
  refine Fin.addCases (m:=RegisteredScanLayer.coreWidth c p b hb)
    (n:=RegisteredScanLayer.tailWidth c p) (fun a => ?_) (fun a => ?_) i
  · intro _
    rw [join_left,join_left]
  · intro hi
    rw [join_right,join_right]
    change join (bank c p x u) (fun _ : Fin (RegisteredScanChooser.nodeCount c p) => false) a=
      join (bank c p z u) (fun _ : Fin (RegisteredScanChooser.nodeCount c p) => false) a
    revert hi
    refine Fin.addCases (m:=bankWidth c p) (n:=RegisteredScanChooser.nodeCount c p)
      (fun a => ?_) (fun a => ?_) a
    · intro hi
      rw [join_left,join_left]
      change join x u a=join z u a
      revert hi
      refine Fin.addCases (m:=slots p*c) (n:=p) (fun a => ?_) (fun a => ?_) a
      · intro hi
        exact (hi ⟨a,rfl⟩).elim
      · intro _
        rw [join_right,join_right]
    · intro _
      rw [join_right,join_right]

variable {m c p : ℕ}

abbrev treeSize (c p b : ℕ) (hb : 0 < b) := RegisteredScanLayer.width c p b hb

abbrev width (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) :=
  RegisteredScanLayer.width c p b hb+(m+g.nodes)

def pack (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (x : Reg (slots p*c)) (u : Reg p) (raw : Reg (2*massWidth c p))
    (y : Reg b) (t : Bool) : Reg (width g b hb) :=
  join (RegisteredScanLayer.frame c p b hb (bank c p x u) raw y t)
    (booleanDAGInput m g.nodes 0 s (fun _ => false))

private def countIndex (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (i : Fin (m+g.nodes+slots p*c)) : ℕ :=
  if h : i.val < m+g.nodes then RegisteredScanLayer.width c p b hb+i.val
  else (countWire c p b hb ⟨i.val-(m+g.nodes),by have hi:=i.isLt; omega⟩).val

def countEmbedding (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) :
    Fin (m+g.nodes+slots p*c) ↪ Fin (width g b hb) :=
  ⟨fun i => ⟨countIndex g b hb i,by
    have hi:=i.isLt
    unfold countIndex width
    split_ifs with h
    · omega
    · have hslot:=(countWire c p b hb ⟨i.val-(m+g.nodes),by omega⟩).isLt
      omega⟩,by
    intro i j he
    have hv:=congrArg Fin.val he
    change countIndex g b hb i=countIndex g b hb j at hv
    have hi:=i.isLt
    have hj:=j.isLt
    unfold countIndex at hv
    split_ifs at hv
    · apply Fin.ext
      omega
    · have hs:=(countWire c p b hb ⟨j.val-(m+g.nodes),by omega⟩).isLt
      omega
    · have hs:=(countWire c p b hb ⟨i.val-(m+g.nodes),by omega⟩).isLt
      omega
    · apply Fin.ext
      dsimp only [countWire,RegisteredScanLayer.bankWire,Fin.val_castAdd,Fin.val_natAdd] at hv
      omega⟩

private theorem countIndex_cached_eq (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (i : Fin (m+g.nodes+slots p*c)) :
    (if i.val < m+g.nodes then RegisteredScanLayer.width c p b hb+i.val
      else RegisteredScanLayer.coreWidth c p b hb+(i.val-(m+g.nodes))) = countIndex g b hb i := by
  unfold countIndex
  split_ifs <;> rfl

/-- Cache both scan offsets and the source/node prefix size before making
the address closure. Both prefix addresses and output-copy addresses are
the original physical coordinates; only their host computation is shared. -/
def countEmbeddingFast (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) :
    Fin (m+g.nodes+slots p*c) ↪ Fin (width g b hb) :=
  let T := RegisteredScanLayer.width c p b hb
  let Q := RegisteredScanLayer.coreWidth c p b hb
  let A := m+g.nodes
  ⟨fun i => ⟨if i.val < A then T+i.val else Q+(i.val-A),by
    change (if i.val < m+g.nodes then RegisteredScanLayer.width c p b hb+i.val
      else RegisteredScanLayer.coreWidth c p b hb+(i.val-(m+g.nodes))) < width g b hb
    rw [countIndex_cached_eq]
    exact (countEmbedding g b hb i).isLt⟩,by
    intro i j hij
    apply (countEmbedding g b hb).injective
    apply Fin.ext
    have hv := congrArg Fin.val hij
    change (if i.val < m+g.nodes then RegisteredScanLayer.width c p b hb+i.val
      else RegisteredScanLayer.coreWidth c p b hb+(i.val-(m+g.nodes))) =
      (if j.val < m+g.nodes then RegisteredScanLayer.width c p b hb+j.val
      else RegisteredScanLayer.coreWidth c p b hb+(j.val-(m+g.nodes))) at hv
    rw [countIndex_cached_eq, countIndex_cached_eq] at hv
    exact hv⟩

theorem countEmbeddingFast_eq (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) :
    countEmbeddingFast g b hb = countEmbedding g b hb := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change (if i.val < m+g.nodes then RegisteredScanLayer.width c p b hb+i.val
    else RegisteredScanLayer.coreWidth c p b hb+(i.val-(m+g.nodes))) = countIndex g b hb i
  exact countIndex_cached_eq g b hb i

/-- Full function equality drives Lean's proof-backed compiler replacement.
The original definition and its equation declarations are preserved. -/
@[csimp] theorem countEmbedding_csimp : @countEmbedding = @countEmbeddingFast := by
  funext m c p g b hb
  exact (countEmbeddingFast_eq g b hb).symm

private theorem dag_output (m n o : ℕ) (s : Reg m) (x : Reg o) (i : Fin o) :
    booleanDAGInput m n o s x (Fin.natAdd (m+n) i)=x i := by
  have hi : ¬m+n+i.val < m := by omega
  simp [booleanDAGInput,hi]
private theorem dag_prefix (m n o : ℕ) (s : Reg m) (x : Reg o) (i : Fin (m+n)) :
    booleanDAGInput m n o s x (i.castAdd o)=booleanDAGInput m n 0 s (fun _ => false) i := by
  simp only [booleanDAGInput,Fin.val_castAdd]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hi:=i.isLt
    omega

theorem embedding_output (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (j : Fin (slots p*c)) :
    countEmbedding g b hb (Fin.natAdd (m+g.nodes) j)=
      (countWire c p b hb j).castAdd (m+g.nodes) := by
  apply Fin.ext
  have hn : ¬m+g.nodes+j.val < m+g.nodes := by omega
  simp [countEmbedding,countIndex,hn]

theorem embedding_prefix (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (j : Fin (m+g.nodes)) :
    countEmbedding g b hb (j.castAdd (slots p*c))=Fin.natAdd (RegisteredScanLayer.width c p b hb) j := by
  apply Fin.ext
  simp [countEmbedding,countIndex,j.isLt]

theorem count_extend (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (x z : Reg (slots p*c)) (u : Reg p) (raw : Reg (2*massWidth c p))
    (y : Reg b) (t : Bool) :
    wireContextExtend (countEmbedding g b hb) (pack g b hb s x u raw y t)
      (booleanDAGInput m g.nodes (slots p*c) s z)=pack g b hb s z u raw y t := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · by_cases ha : ∃ j, countWire c p b hb j=a
    · obtain ⟨j,rfl⟩ := ha
      rw [← embedding_output g b hb j,(wire_context_extend _ _ _ _).1,dag_output,
        embedding_output g b hb j]
      exact ((join_left _ _ _).trans (frame_count c p b hb z u raw y t j)).symm
    · have hn : ¬∃ j, countEmbedding g b hb j=a.castAdd (m+g.nodes) := by
        rintro ⟨j,hj⟩
        have hv:=congrArg Fin.val hj
        change countIndex g b hb j=a.val at hv
        unfold countIndex at hv
        split_ifs at hv with h
        · have hi:=a.isLt
          omega
        · apply ha
          refine ⟨⟨j.val-(m+g.nodes),by have hi:=j.isLt; omega⟩,?_⟩
          exact Fin.ext hv
      rw [(wire_context_extend _ _ _ _).2.1 _ _ hn]
      exact (join_left _ _ a).trans
        ((frame_outside c p b hb x z u raw y t a ha).trans (join_left _ _ a).symm)
  · rw [← embedding_prefix g b hb a,(wire_context_extend _ _ _ _).1,embedding_prefix g b hb a]
    exact (dag_prefix m g.nodes (slots p*c) s z a).trans (join_right _ _ a).symm

def countLoad (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  grandBooleanCode g.graph g.out (countEmbedding g b hb)

theorem countLoad_xor_basis (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (x : Reg (slots p*c)) (u : Reg p) (raw : Reg (2*massWidth c p))
    (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width g b hb) (countLoad g b hb))
      (Qatlib.Foundations.PureStateMath.Ket (pack g b hb s x u raw y t))=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun j => x j ^^ g.value s j) u raw y t) := by
  have h:=grandBooleanCode_basis g.graph g.out (countEmbedding g b hb)
    (pack g b hb s x u raw y t) s x
  have hi:=congrArg (fun z => ApplyGate (finiteCodeWordMatrix (width g b hb) (countLoad g b hb)) (Qatlib.Foundations.PureStateMath.Ket z))
    (count_extend g b hb s x x u raw y t)
  have he:=congrArg Qatlib.Foundations.PureStateMath.Ket
    (count_extend g b hb s x (booleanDAGOutput g.graph g.out s x) u raw y t)
  exact hi.symm.trans (h.trans he)

/-- The exact count graph is loaded without changing any saved prefix,
raw word, selector or target supplied in this ideal frame. -/
theorem countLoad_basis (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (u : Reg p) (raw : Reg (2*massWidth c p)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width g b hb) (countLoad g b hb))
      (Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) u raw y t))=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (g.value s) u raw y t) := by
  simpa only [Bool.false_xor] using countLoad_xor_basis g b hb s (fun _ => false) u raw y t

theorem countLoad_resources (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) :
    finiteWordLegal (width g b hb) (countLoad g b hb)=true ∧
      QueryCount (finiteCodeCircuit (width g b hb) (countLoad g b hb))=0 ∧
      GateCount (finiteCodeCircuit (width g b hb) (countLoad g b hb))=(countLoad g b hb).length ∧
      (countLoad g b hb).length ≤ 30*g.nodes+slots p*c :=
  grandBooleanCode_resources g.graph g.out (countEmbedding g b hb)

/-- Paid count unloading is valid for every ideal output label, including
nonzero stored prefixes and either final target value. -/
theorem countUnload_basis (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (u : Reg p) (raw : Reg (2*massWidth c p)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb)))
      (Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (g.value s) u raw y t))=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) u raw y t) := by
  have hl:=(countLoad_resources g b hb).1
  have hu : (finiteCodeWordMatrix (width g b hb) (countLoad g b hb)).conjTranspose*
      finiteCodeWordMatrix (width g b hb) (countLoad g b hb)=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant _ _ hl).1
  have h:=countLoad_basis g b hb s u raw y t
  have hh:=congrArg (ApplyGate (finiteCodeWordMatrix (width g b hb) (countLoad g b hb)).conjTranspose) h
  change ApplyGate _ (ApplyGate _ _)=_ at hh
  rw [← applyGate_mul,hu,applyGate_one] at hh
  rw [finiteWordMatrix_adjoint _ _ hl]
  exact hh.symm

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCountFrame
