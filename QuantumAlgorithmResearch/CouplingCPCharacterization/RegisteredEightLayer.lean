import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredEightChooser
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredTreeLayer
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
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
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Eight-leaf parameter loading into the actual RR core. Every layer reads the
same retained bank, computes its raw parameter, runs the full finite RR word,
and pays the actual inverse loader. This file proves the physical stage
connection; a three-stage transfer/error theorem is a separate obligation. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredEightLayer
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredEight
open RegisteredTree (frontWires word_legal word_context full_context)
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator

-- All three compiled graphs have this same paid workspace size.
def nodeCount (c : ℕ) := 75*massWidth c+13
private theorem graph_cast_value {m n n' : ℕ} (h : n=n') (g : BooleanDAG m n)
    (x : Reg m) (i : Fin (m+n)) :
    booleanDAGValue (h ▸ g) x (Fin.cast (congrArg (m+·) h) i)=booleanDAGValue g x i := by
  subst n'; rfl

private theorem nodes_equal (c : ℕ) (stage : Fin 3) : (choose c stage).nodes=nodeCount c :=
  choose_nodes c stage

def graph (c : ℕ) (stage : Fin 3) : BooleanDAG (bankWidth c) (nodeCount c) :=
  (nodes_equal c stage) ▸ (choose c stage).graph
def out (c : ℕ) (stage : Fin 3) (j : Fin (2*massWidth c)) : Fin (bankWidth c+nodeCount c) :=
  Fin.cast (congrArg (bankWidth c+·) (nodes_equal c stage)) ((choose c stage).out j)
theorem graph_value (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) (j : Fin (2*massWidth c)) :
    booleanDAGValue (graph c stage) x (out c stage j)=returnedRaw c stage x j := by
  rw [graph,out,graph_cast_value]
  change (choose c stage).value x j=_
  rw [choose_value]

attribute [local irreducible] choose RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

def coreWidth (c b : ℕ) (hb : 0<b) := RegisteredFrame.width (massWidth c) b hb
def tailWidth (c : ℕ) := bankWidth c+nodeCount c
def width (c b : ℕ) (hb : 0<b) := coreWidth c b hb+tailWidth c
private theorem raw_le (c b : ℕ) (hb : 0<b) : 2*massWidth c≤coreWidth c b hb := by
  unfold coreWidth RegisteredFrame.width RegisteredFrame.sourceSize
  omega
private def join {n k : ℕ} (s : Reg n) (t : Reg k) : Reg (n+k) := (regAppendEquiv n k).symm (s,t)
private theorem join_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) :
    join s t (i.castAdd k)=s i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).1 i=_
  rw [Equiv.apply_symm_apply]
private theorem join_right {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin k) :
    join s t (Fin.natAdd n i)=t i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).2 i=_
  rw [Equiv.apply_symm_apply]
private def tail (c : ℕ) (x : Reg (bankWidth c)) : Reg (tailWidth c) :=
  booleanDAGInput (bankWidth c) (nodeCount c) 0 x (fun _ => false)
def frame (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) : Reg (width c b hb) :=
  join (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t) (tail c x)
private theorem frame_left (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (i : Fin (coreWidth c b hb)) :
    frame c b hb x r y t (i.castAdd (tailWidth c))=RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t i :=
  join_left _ _ i
private theorem frame_right (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (i : Fin (tailWidth c)) :
    frame c b hb x r y t (Fin.natAdd (coreWidth c b hb) i)=tail c x i := join_right _ _ i

theorem front_extend (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (s : Reg (coreWidth c b hb)) :
    wireContextExtend (frontWires (coreWidth c b hb) (tailWidth c)) (frame c b hb x r y t) s=
      join s (tail c x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change wireContextExtend (frontWires (coreWidth c b hb) (tailWidth c)) _ s
      ((frontWires (coreWidth c b hb) (tailWidth c)) j)=_
    rw [(wire_context_extend _ _ _ _).1,join_left]
  · have hn : ¬∃ a, (frontWires (coreWidth c b hb) (tailWidth c)) a=Fin.natAdd (coreWidth c b hb) j := by
      rintro ⟨a,ha⟩
      have he:=congrArg Fin.val ha
      have hi:=a.isLt
      change a.val=coreWidth c b hb+j.val at he
      omega
    rw [(wire_context_extend _ _ _ _).2.1 s _ hn,frame_right,join_right]

private def chooseIndex (c b : ℕ) (hb : 0<b) (i : Fin (tailWidth c+2*massWidth c)) : ℕ :=
  if i.val<tailWidth c then coreWidth c b hb+i.val else i.val-tailWidth c

def chooseEmbedding (c b : ℕ) (hb : 0<b) :
    Fin (tailWidth c+2*massWidth c) ↪ Fin (width c b hb) :=
  ⟨fun i => ⟨chooseIndex c b hb i,by
    have hi:=i.isLt
    have hr:=raw_le c b hb
    unfold chooseIndex width
    split_ifs <;> omega⟩,by
    intro i j he
    have hv:=congrArg Fin.val he
    change chooseIndex c b hb i=chooseIndex c b hb j at hv
    have hi:=i.isLt
    have hj:=j.isLt
    have hr:=raw_le c b hb
    unfold chooseIndex at hv
    split_ifs at hv
    all_goals apply Fin.ext; omega⟩


private theorem pack_outside (w b : ℕ) (hb : 0<b) (r r' : Reg (2*w))
    (y : Reg b) (t : Bool) (i : Fin (RegisteredFrame.width w b hb)) (hi : 2*w ≤ i.val) :
    RegisteredFrame.pack w b hb r (fun _ => false) y t i=
      RegisteredFrame.pack w b hb r' (fun _ => false) y t i := by
  change (if h : i.val<RegisteredFrame.sourceSize w b hb then _ else _)=
    (if h : i.val<RegisteredFrame.sourceSize w b hb then _ else _)
  split_ifs with hs
  · change booleanDAGInput (2*w) (RegisteredFrame.scratch w b hb) (RegisteredArithmetic.outputWidth b)
      r (fun _ => false) ⟨i.val,hs⟩=booleanDAGInput _ _ _ r' _ ⟨i.val,hs⟩
    have hn : ¬i.val<2*w := by omega
    simp [booleanDAGInput,hn]
  · rfl

private theorem dag_output (m n o : ℕ) (x : Reg m) (y : Reg o) (j : Fin o) :
    booleanDAGInput m n o x y (Fin.natAdd (m+n) j)=y j := by
  have hn : ¬ (m+n+j.val < m) := by omega
  simp [booleanDAGInput,hn]

private theorem dag_prefix (m n o : ℕ) (x : Reg m) (y : Reg o) (i : Fin (m+n)) :
    booleanDAGInput m n o x y (i.castAdd o)=booleanDAGInput m n 0 x (fun _ => false) i := by
  simp only [booleanDAGInput,Fin.val_castAdd]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hi:=i.isLt; omega

-- The actual choose graph output bank is exactly the RR raw prefix.
theorem choose_extend (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r r' : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) :
    wireContextExtend (chooseEmbedding c b hb) (frame c b hb x r y t)
      (booleanDAGInput (bankWidth c) (nodeCount c) (2*massWidth c) x r')=
      frame c b hb x r' y t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases hj : j.val<2*massWidth c
    · let a : Fin (2*massWidth c) := ⟨j.val,hj⟩
      have he : (chooseEmbedding c b hb) (Fin.natAdd (tailWidth c) a)=j.castAdd (tailWidth c) := by
        apply Fin.ext
        have hn : ¬tailWidth c+a.val<tailWidth c := by omega
        simp [chooseEmbedding,chooseIndex,hn,a]
      rw [← he,(wire_context_extend _ _ _ _).1]
      change booleanDAGInput (bankWidth c) (nodeCount c) (2*massWidth c) x r'
        (Fin.natAdd (bankWidth c+nodeCount c) a)=_
      rw [dag_output,he,frame_left]
      have hr : RegisteredFrame.rawSlot (massWidth c) b hb a=j := by apply Fin.ext; rfl
      rw [← hr,RegisteredFrame.pack_raw]
    · have hn : ¬∃ a, (chooseEmbedding c b hb) a=j.castAdd (tailWidth c) := by
        rintro ⟨a,ha⟩
        have he:=congrArg Fin.val ha
        have hi:=a.isLt
        have hj':=j.isLt
        change chooseIndex c b hb a=j.val at he
        unfold chooseIndex at he
        split_ifs at he <;> omega
      rw [(wire_context_extend _ _ _ _).2.1 _ _ hn,frame_left,frame_left]
      exact pack_outside _ _ hb r r' y t j (by omega)
  · have he : (chooseEmbedding c b hb) (j.castAdd (2*massWidth c))=Fin.natAdd (coreWidth c b hb) j := by
      apply Fin.ext
      simp [chooseEmbedding,chooseIndex,j.isLt]
    rw [← he,(wire_context_extend _ _ _ _).1]
    change booleanDAGInput (bankWidth c) (nodeCount c) (2*massWidth c) x r'
      (j.castAdd (2*massWidth c))=_
    calc
      _=booleanDAGInput (bankWidth c) (nodeCount c) 0 x (fun _ => false) j :=
        dag_prefix (bankWidth c) (nodeCount c) (2*massWidth c) x r' j
      _=_ := by rw [he,frame_right]; rfl



def load (c b : ℕ) (hb : 0<b) (stage : Fin 3) : List FiniteGateCode :=
  grandBooleanCode (graph c stage) (out c stage) (chooseEmbedding c b hb)

theorem load_resources (c b : ℕ) (hb : 0<b) (stage : Fin 3) :
    finiteWordLegal (width c b hb) (load c b hb stage)=true ∧
      QueryCount (finiteCodeCircuit (width c b hb) (load c b hb stage))=0 ∧
      GateCount (finiteCodeCircuit (width c b hb) (load c b hb stage))=(load c b hb stage).length ∧
      (load c b hb stage).length≤30*nodeCount c+2*massWidth c := by
  have h := grandBooleanCode_resources (graph c stage) (out c stage) (chooseEmbedding c b hb)
  exact h

theorem choose_basis (c b : ℕ) (hb : 0<b) (stage : Fin 3) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb stage)) (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x r y t))=
      Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun j => r j ^^ returnedRaw c stage x j) y t) := by
  have h := grandBooleanCode_basis (graph c stage) (out c stage) (chooseEmbedding c b hb)
    (frame c b hb x r y t) x r
  have ho : booleanDAGOutput (graph c stage) (out c stage) x r=(fun j => r j ^^ returnedRaw c stage x j) := by
    funext j
    change (r j ^^ booleanDAGValue (graph c stage) x (out c stage j))=_
    rw [graph_value]
  have hi := congrArg (fun z => ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb stage)) (Qatlib.Foundations.PureStateMath.Ket z))
    (choose_extend c b hb x r r y t)
  have he := congrArg Qatlib.Foundations.PureStateMath.Ket (choose_extend c b hb x r (booleanDAGOutput (graph c stage) (out c stage) x r) y t)
  exact hi.symm.trans (h.trans (he.trans (congrArg (fun z => Qatlib.Foundations.PureStateMath.Ket (frame c b hb x z y t)) ho)))

theorem source_load (c b : ℕ) (hb : 0<b) (stage : Fin 3) (x : Reg (bankWidth c)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb stage))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) y t))=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (returnedRaw c stage x) y t) := by
  simpa only [Bool.false_xor] using choose_basis c b hb stage x (fun _ => false) y t

theorem source_unload (c b : ℕ) (hb : 0<b) (stage : Fin 3) (x : Reg (bankWidth c)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (finiteWordAdjoint (load c b hb stage)))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (returnedRaw c stage x) y t))=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) y t) := by
  have hl:=(load_resources c b hb stage).1
  have hu : (finiteCodeWordMatrix (width c b hb) (load c b hb stage)).conjTranspose*
      finiteCodeWordMatrix (width c b hb) (load c b hb stage)=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant _ _ hl).1
  have h := congrArg (ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb stage)).conjTranspose)
    (source_load c b hb stage x y t)
  change ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb stage)).conjTranspose
    (ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb stage))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) y t)))=_ at h
  rw [← applyGate_mul,hu,applyGate_one] at h
  rw [finiteWordMatrix_adjoint (width c b hb) (load c b hb stage) hl]
  exact h.symm

noncomputable def columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c)) :
    Matrix (Reg (width c b hb)) (Reg b × Bool) ℂ :=
  fun s v => if s=frame c b hb x r v.1 v.2 then 1 else 0

theorem columns_ket (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c)) (v : Reg b × Bool) :
    columns c b hb x r *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x r v.1 v.2) := by
  funext s
  simp [columns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

private theorem context_sum {n k : ℕ} {I : Type} [Fintype I] (bg : Reg (n+k)) (ψ : I → Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (frontWires n k) bg (∑ i, ψ i)=∑ i, wireContextEmbed (frontWires n k) bg (ψ i) := by
  simp only [wireContextEmbed,Finset.sum_apply,Finset.sum_smul]
  exact Finset.sum_comm
private theorem context_smul {n k : ℕ} (bg : Reg (n+k)) (a : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (frontWires n k) bg (a • ψ)=a • wireContextEmbed (frontWires n k) bg ψ := by
  simp [wireContextEmbed,Finset.smul_sum,smul_smul]

private theorem context_column (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (v : Reg b × Bool) :
    wireContextEmbed (frontWires (coreWidth c b hb) (tailWidth c))
      (frame c b hb x (fun _ => false) (fun _ => false) false)
      (RegisteredFrame.columns (massWidth c) b hb r (fun _ => false) *ᵥ Qatlib.Foundations.PureStateMath.Ket v)=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x r v.1 v.2) := by
  calc
    _=wireContextEmbed (frontWires (coreWidth c b hb) (tailWidth c))
        (frame c b hb x (fun _ => false) (fun _ => false) false)
        (Qatlib.Foundations.PureStateMath.Ket (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) v.1 v.2)) :=
      congrArg _ (RegisteredFrame.columns_ket (massWidth c) b hb r (fun _ => false) v)
    _=_ := by rw [wire_context_ket,front_extend]; rfl

theorem context_columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg b × Bool)) :
    wireContextEmbed (frontWires (coreWidth c b hb) (tailWidth c))
      (frame c b hb x (fun _ => false) (fun _ => false) false)
      (RegisteredFrame.columns (massWidth c) b hb r (fun _ => false) *ᵥ ψ)=columns c b hb x r *ᵥ ψ := by
  conv_lhs => rw [state_ket_expansion ψ]
  conv_rhs => rw [state_ket_expansion ψ]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,columns_ket,context_sum,context_smul]
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (fun z => ψ v • z) (context_column c b hb x r v)

theorem load_columns (c b : ℕ) (hb : 0<b) (stage : Fin 3) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (load c b hb stage)*columns c b hb x (fun _ => false)=
      columns c b hb x (returnedRaw c stage x) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,columns_ket,columns_ket]
  exact source_load c b hb stage x v.1 v.2

theorem unload_columns (c b : ℕ) (hb : 0<b) (stage : Fin 3) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (finiteWordAdjoint (load c b hb stage))*columns c b hb x (returnedRaw c stage x)=
      columns c b hb x (fun _ => false) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,columns_ket,columns_ket]
  exact source_unload c b hb stage x v.1 v.2

theorem middle_action (c b : ℕ) (hb : 0<b) (stage : Fin 3) (x : Reg (bankWidth c)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg b × Bool)) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb))
      (columns c b hb x (returnedRaw c stage x) *ᵥ ψ)=columns c b hb x (returnedRaw c stage x) *ᵥ
        (RegisteredFrame.smallOAA b (RegisteredFrame.smallBlock b
          (RegisteredFrame.probability (massWidth c) (returnedRaw c stage x))) *ᵥ ψ) := by
  let E := RegisteredFrame.columns (massWidth c) b hb (returnedRaw c stage x) (fun _ => false)
  let V := RegisteredFrame.smallOAA b (RegisteredFrame.smallBlock b
    (RegisteredFrame.probability (massWidth c) (returnedRaw c stage x)))
  let bg := frame c b hb x (fun _ => false) (fun _ => false) false
  let e := frontWires (coreWidth c b hb) (tailWidth c)
  have hc : finiteCodeWordMatrix (coreWidth c b hb) (RegisteredFrame.full (massWidth c) b hb) *ᵥ (E *ᵥ ψ)=E *ᵥ (V *ᵥ ψ) := by
    have h := congrArg (fun A => A *ᵥ ψ) (RegisteredFrame.full_columns (massWidth c) b hb (returnedRaw c stage x)
      (returned_legal c stage x).1 (returned_legal c stage x).2)
    simpa only [← Matrix.mulVec_mulVec, E, V, coreWidth] using h
  have hw := word_context (coreWidth c b hb) (tailWidth c)
    (RegisteredFrame.full (massWidth c) b hb) (RegisteredFrame.full_resources (massWidth c) b hb).1 bg (E *ᵥ ψ)
  change ApplyGate (finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb))
    (wireContextEmbed e bg (E *ᵥ ψ))=wireContextEmbed e bg
      (finiteCodeWordMatrix (coreWidth c b hb) (RegisteredFrame.full (massWidth c) b hb) *ᵥ (E *ᵥ ψ)) at hw
  rw [hc] at hw
  exact (congrArg (ApplyGate (finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb)))
    (context_columns c b hb x (returnedRaw c stage x) ψ).symm).trans
      (hw.trans (context_columns c b hb x (returnedRaw c stage x) (V *ᵥ ψ)))

def word (c b : ℕ) (hb : 0<b) (stage : Fin 3) : List FiniteGateCode :=
  load c b hb stage++RegisteredFrame.full (massWidth c) b hb++finiteWordAdjoint (load c b hb stage)

theorem word_columns (c b : ℕ) (hb : 0<b) (stage : Fin 3) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (word c b hb stage)*columns c b hb x (fun _ => false)=
      columns c b hb x (fun _ => false)*RegisteredFrame.smallOAA b
        (RegisteredFrame.smallBlock b (RegisteredFrame.probability (massWidth c) (returnedRaw c stage x))) := by
  have hm : finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb)*
      columns c b hb x (returnedRaw c stage x)=columns c b hb x (returnedRaw c stage x)*RegisteredFrame.smallOAA b
        (RegisteredFrame.smallBlock b (RegisteredFrame.probability (massWidth c) (returnedRaw c stage x))) := by
    apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
    intro v
    simpa only [← Matrix.mulVec_mulVec, ApplyGate] using middle_action c b hb stage x (Qatlib.Foundations.PureStateMath.Ket v)
  rw [word,finiteWordMatrix_append,finiteWordMatrix_append,Matrix.mul_assoc,
    Matrix.mul_assoc,load_columns,hm,← Matrix.mul_assoc,unload_columns]



theorem word_resources (c b : ℕ) (hb : 0<b) (stage : Fin 3) :
    finiteWordLegal (width c b hb) (word c b hb stage)=true ∧
      QueryCount (finiteCodeCircuit (width c b hb) (word c b hb stage))=0 ∧
      GateCount (finiteCodeCircuit (width c b hb) (word c b hb stage))=(word c b hb stage).length ∧
      (word c b hb stage).length=2*(load c b hb stage).length+(RegisteredFrame.full (massWidth c) b hb).length ∧
      (word c b hb stage).length≤2*(30*nodeCount c+2*massWidth c)+
        2*(30*(256*b*(massWidth c+b+3)^2+10*massWidth c+65*b+65)+5*b+3)+
        3*(2400*(b+1)+736)+134*b+78 := by
  have ha:=load_resources c b hb stage
  have hr:=RegisteredFrame.full_resources (massWidth c) b hb
  have he : finiteWordLegal (width c b hb) (RegisteredFrame.full (massWidth c) b hb)=true :=
    by simpa only [width] using word_legal (n:=coreWidth c b hb) (k:=tailWidth c) _ hr.1
  have hi:=finite_gate_word_paid_adjoint_semantics (width c b hb) (load c b hb stage) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) ha.1
  have hl : finiteWordLegal (width c b hb) (word c b hb stage)=true := by
    simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨ha.1,he⟩,hi.1⟩
  have hn : (word c b hb stage).length=2*(load c b hb stage).length+(RegisteredFrame.full (massWidth c) b hb).length := by
    simp only [word,List.length_append,hi.2.1]
    omega
  refine ⟨hl,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,hn,?_⟩
  have hA:=ha.2.2.2
  have hR:=hr.2.2.2.2
  rw [hn]
  omega

private theorem frame_input (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (i : Fin (bankWidth c)) :
    frame c b hb x r y t (Fin.natAdd (coreWidth c b hb) (i.castAdd (nodeCount c)))=x i := by
  rw [frame_right]
  simp [tail,booleanDAGInput,i.isLt]

private theorem frame_injective (c b : ℕ) (hb : 0<b) :
    Function.Injective (fun v : (Reg b × Bool) × Reg (bankWidth c) => frame c b hb v.2 (fun _ => false) v.1.1 v.1.2) := by
  intro v u h
  dsimp only at h
  apply Prod.ext
  · apply RegisteredFrame.pack_injective (massWidth c) b hb (fun _ => false) (fun _ => false)
    funext i
    have hi:=congrArg (fun r => r (i.castAdd (tailWidth c))) h
    exact (frame_left c b hb v.2 (fun _ => false) v.1.1 v.1.2 i).symm.trans
      (hi.trans (frame_left c b hb u.2 (fun _ => false) u.1.1 u.1.2 i))
  · funext i
    simpa only [frame_input] using congrArg (fun r => r (Fin.natAdd (coreWidth c b hb) (i.castAdd (nodeCount c)))) h

noncomputable def jointColumns (c b : ℕ) (hb : 0<b) :
    Matrix (Reg (width c b hb)) ((Reg b × Bool) × Reg (bankWidth c)) ℂ :=
  fun r v => if r=frame c b hb v.2 (fun _ => false) v.1.1 v.1.2 then 1 else 0

theorem jointColumns_gram (c b : ℕ) (hb : 0<b) :
    (jointColumns c b hb).conjTranspose*jointColumns c b hb=1 := by
  have hf:=frame_injective c b hb
  ext a d
  simp [jointColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

noncomputable def inputColumns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) : Matrix (Reg (width c b hb)) Bool ℂ :=
  fun r t => if r=frame c b hb x (fun _ => false) (fun _ => false) t then 1 else 0

theorem inputColumns_ket (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (t : Bool) :
    inputColumns c b hb x *ᵥ Qatlib.Foundations.PureStateMath.Ket t=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) (fun _ => false) t) := by
  funext r
  simp [inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem input_factor (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    inputColumns c b hb x=columns c b hb x (fun _ => false)*RegisteredFrame.zeroColumns b := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro t
  rw [← Matrix.mulVec_mulVec,RegisteredFrame.zeroColumns_ket,columns_ket,inputColumns_ket]

noncomputable def allInputs (c b : ℕ) (hb : 0<b) : Matrix (Reg (width c b hb)) (Bool × Reg (bankWidth c)) ℂ :=
  fun r v => inputColumns c b hb v.2 r v.1
noncomputable def allIdeal (c b : ℕ) (hb : 0<b) (stage : Fin 3) : Matrix (Reg (width c b hb)) (Bool × Reg (bankWidth c)) ℂ :=
  fun r v => (columns c b hb v.2 (fun _ => false)*
    RegisteredFrame.targetModel b (RegisteredFrame.idealRotation (massWidth c) (returnedRaw c stage v.2))*RegisteredFrame.zeroColumns b) r v.1

theorem allInputs_gram (c b : ℕ) (hb : 0<b) :
    (allInputs c b hb).conjTranspose*allInputs c b hb=1 := by
  have hf : Function.Injective (fun v : Bool × Reg (bankWidth c) =>
      frame c b hb v.2 (fun _ => false) (fun _ => false) v.1) := by
    intro v u h
    have he : (((fun _ : Fin b => false),v.1),v.2)=(((fun _ : Fin b => false),u.1),u.2) :=
      frame_injective c b hb h
    exact Prod.ext (congrArg (fun z : (Reg b × Bool) × Reg (bankWidth c) => z.1.2) he)
      (congrArg (fun z : (Reg b × Bool) × Reg (bankWidth c) => z.2) he)
  ext a d
  simp [allInputs,inputColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

theorem allError_factor (c b : ℕ) (hb : 0<b) (stage : Fin 3) :
    finiteCodeWordMatrix (width c b hb) (word c b hb stage)*allInputs c b hb-allIdeal c b hb stage=
      jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c stage x)) := by
  have hf (x : Reg (bankWidth c)) :
      finiteCodeWordMatrix (width c b hb) (word c b hb stage)*inputColumns c b hb x-
        columns c b hb x (fun _ => false)*RegisteredFrame.targetModel b
          (RegisteredFrame.idealRotation (massWidth c) (returnedRaw c stage x))*RegisteredFrame.zeroColumns b=
      columns c b hb x (fun _ => false)*RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c stage x) := by
    rw [input_factor,← Matrix.mul_assoc,word_columns]
    simp only [RegisteredFrame.smallError,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  ext r v
  have h := congrFun (congrFun (hf v.2) r) v.1
  simpa [allInputs,allIdeal,jointColumns,columns,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply,mul_ite] using h

attribute [local irreducible] width word

private theorem contraction {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Matrix I J ℂ) (hF : F.conjTranspose*F=1) : ‖F‖≤1 := by
  have hp : IsStarProjection (1 : Matrix J J ℂ) := by rw [isStarProjection_iff']; simp
  have hn : ‖F‖*‖F‖≤1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hF]
    exact IsStarProjection.norm_le _ hp
  nlinarith [norm_nonneg F]


-- A concrete bank-indexed norm bound, derived from the actual small RR error.
private theorem stage_blocks_bound (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) (stage : Fin 3) :
    ‖Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
      RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c stage x))‖≤12/((2^b : ℕ) : ℝ) := by
  let D := fun x : Reg (bankWidth c) =>
    RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c stage x)
  let C : ℝ := 12/((2^b : ℕ) : ℝ)
  have hC : 0≤C := by dsimp [C]; positivity
  have hD (x : Reg (bankWidth c)) : ‖D x‖≤C :=
    RegisteredFrame.smallError_bound (massWidth c) b hb hb2 ⟨returnedRaw c stage x,returned_legal c stage x⟩
  have slice (v : Qatlib.Foundations.PureStateMath.QState (Bool × Reg (bankWidth c))) (o : Reg b × Bool) (x : Reg (bankWidth c)) :
      (Matrix.blockDiagonal D *ᵥ v) (o,x)=(D x *ᵥ (fun i => v (i,x))) o := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,ite_mul]
  apply l2_opNorm_le_of_mulVec_le hC
  intro v
  have hs : (∑ r, ‖(Matrix.blockDiagonal D *ᵥ v) r‖^2)≤C^2*∑ r, ‖v r‖^2 := by
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := (l2_norm_mulVec_fromVec_le (D x) (fun i => v (i,x))).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,norm_toEuclidean_fromVec_sq,norm_toEuclidean_fromVec_sq] at hsq
    simpa only [slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq,← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  nlinarith [hs]

theorem error_bound (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) (stage : Fin 3) :
    ‖finiteCodeWordMatrix (width c b hb) (word c b hb stage)*allInputs c b hb-
      allIdeal c b hb stage‖≤12/((2^b : ℕ) : ℝ) := by
  rw [allError_factor]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      (contraction (jointColumns c b hb) (jointColumns_gram c b hb)))).trans
        (stage_blocks_bound c b hb hb2 stage)

/-- The actual eight-leaf stage, every bank/target column and arbitrary reference.
No actual failure rows are removed; selectors/work are clean only on input. -/
theorem all_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) (stage : Fin 3) :
    ‖((finiteCodeWordMatrix (width c b hb) (word c b hb stage)*allInputs c b hb-allIdeal c b hb stage) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤12/((2^b : ℕ) : ℝ) := by
  have he := contraction (jointColumns c b hb) (jointColumns_gram c b hb)
  have hd := stage_blocks_bound c b hb hb2 stage
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  rw [allError_factor]
  calc
    _ ≤ ‖jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c stage x))‖*‖(1 : Matrix R R ℂ)‖ := l2_norm_kronecker_le _ _
    _ ≤ ‖jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c stage x))‖ := mul_le_of_le_one_right (norm_nonneg _) hI
    _ ≤ ‖Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c stage x))‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
    _ ≤ _ := hd

attribute [local semireducible] width

private theorem join_update_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) (v : Bool) :
    Function.update (join s t) (i.castAdd k) v=join (Function.update s i v) t := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · by_cases ha : a=i
    · subst a; simp only [Function.update_self,join_left]
    · have hn : a.castAdd k≠i.castAdd k := fun h => ha (Fin.castAdd_injective n k h)
      simp only [Function.update_of_ne hn,join_left,Function.update_of_ne ha]
  · have hn : Fin.natAdd n a≠i.castAdd k := by intro h; have hv:=congrArg Fin.val h; have hi:=i.isLt; dsimp at hv; omega
    simp only [Function.update_of_ne hn,join_right]
private theorem join_update_right {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin k) (v : Bool) :
    Function.update (join s t) (Fin.natAdd n i) v=join s (Function.update t i v) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · have hn : a.castAdd k≠Fin.natAdd n i := by intro h; have hv:=congrArg Fin.val h; have ha:=a.isLt; dsimp at hv; omega
    simp only [Function.update_of_ne hn,join_left]
  · by_cases ha : a=i
    · subst a; simp only [Function.update_self,join_right]
    · have hn : Fin.natAdd n a≠Fin.natAdd n i := by intro h; apply ha; apply Fin.ext; have hv:=congrArg Fin.val h; dsimp at hv; omega
      simp only [Function.update_of_ne hn,join_right,Function.update_of_ne ha]

def targetWire (c b : ℕ) (hb : 0<b) : Fin (width c b hb) :=
  (RegisteredFrame.target (massWidth c) b hb).castAdd (tailWidth c)
def bankWire (c b : ℕ) (hb : 0<b) (i : Fin (bankWidth c)) : Fin (width c b hb) :=
  Fin.natAdd (coreWidth c b hb) (i.castAdd (nodeCount c))
theorem targetWire_bank_ne (c b : ℕ) (hb : 0<b) (i : Fin (bankWidth c)) :
    targetWire c b hb≠bankWire c b hb i := by
  intro h
  have hv:=congrArg Fin.val h
  have ht:=(RegisteredFrame.target (massWidth c) b hb).isLt
  change (RegisteredFrame.target (massWidth c) b hb).val<coreWidth c b hb at ht
  change _=coreWidth c b hb+i.val at hv
  dsimp only [targetWire,Fin.val_castAdd] at hv
  omega
theorem frame_target (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) : frame c b hb x r y t (targetWire c b hb)=t :=
  (frame_left c b hb x r y t _).trans (RegisteredFrame.pack_target _ _ _ _ _ _ _)
theorem frame_selector (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (j : Fin b) :
    frame c b hb x r y t ((RegisteredFrame.selector (massWidth c) b hb j).castAdd (tailWidth c))=y j :=
  (frame_left c b hb x r y t _).trans (RegisteredFrame.pack_selector _ _ _ _ _ _ _ _)
theorem frame_bank (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (i : Fin (bankWidth c)) : frame c b hb x r y t (bankWire c b hb i)=x i :=
  frame_input c b hb x r y t i

theorem frame_update_target (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (r : Reg (2*massWidth c)) (y : Reg b) (t v : Bool) :
    Function.update (frame c b hb x r y t) (targetWire c b hb) v=frame c b hb x r y v := by
  exact (join_update_left (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t)
    (tail c x) (RegisteredFrame.target (massWidth c) b hb) v).trans
      (congrArg (fun z => join z (tail c x)) (RegisteredFrame.pack_update_target (massWidth c) b hb r (fun _ => false) y t v))
private theorem dag_update_input (m n : ℕ) (x : Reg m) (j : Fin m) (v : Bool) :
    Function.update (booleanDAGInput m n 0 x (fun _ => false)) (j.castAdd (n+0)) v=
      booleanDAGInput m n 0 (Function.update x j v) (fun _ => false) := by
  change Function.update (booleanDAGInput m n 0 x (fun _ => false)) (j.castAdd n) v=_
  funext i
  refine Fin.addCases (m:=m) (n:=n) (fun a => ?_) (fun a => ?_) i
  · by_cases ha : a=j
    · subst a; rw [Function.update_self]; simp [booleanDAGInput,j.isLt]
    · have hn : a.castAdd n≠j.castAdd n := fun h => ha (Fin.castAdd_injective m n h)
      rw [Function.update_of_ne hn]
      simp [booleanDAGInput,a.isLt,Function.update_of_ne ha]
  · have hn : Fin.natAdd m a≠j.castAdd n := by
      intro h; have hv:=congrArg Fin.val h; have hj:=j.isLt; dsimp at hv; omega
    rw [Function.update_of_ne hn]
    have hi : ¬ m+a.val < m := by omega
    simp [booleanDAGInput,hi]
theorem frame_update_bank (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (r : Reg (2*massWidth c)) (y : Reg b) (t v : Bool) (i : Fin (bankWidth c)) :
    Function.update (frame c b hb x r y t) (bankWire c b hb i) v=
      frame c b hb (Function.update x i v) r y t := by
  have h:=join_update_right (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t)
    (tail c x) (i.castAdd (nodeCount c)) v
  have h' : Function.update (tail c x) (i.castAdd (nodeCount c)) v=
      tail c (Function.update x i v) := dag_update_input (bankWidth c) (nodeCount c) x i v
  exact h.trans (congrArg (fun z => join (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t) z) h')

/-- The fraction is derived from actual choose-return bits, including its
executed zero-parent guard; no parent/output correctness certificate. -/
theorem chosen_probability (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) :
    RegisteredFrame.probability (massWidth c) ((choose c stage).value x)=
      if booleanWordLSBValue (massWidth c) (parent c stage x)=0 then 0 else
        (booleanWordLSBValue (massWidth c) (right c stage x) : ℚ)/
          (booleanWordLSBValue (massWidth c) (parent c stage x) : ℚ) := by
  have hl : booleanWordAdderLeft (massWidth c) (returnedRaw c stage x)=numerator c stage x := by
    funext j; simp [returnedRaw,booleanWordAdderLeft,booleanWordAdderInput,j.isLt]
  have hr : booleanWordAdderRight (massWidth c) (returnedRaw c stage x)=denominator c stage x := by
    funext j; simp [returnedRaw,booleanWordAdderRight,booleanWordAdderInput]
  rw [choose_value,RegisteredFrame.probability,hl,hr]
  by_cases h : booleanWordLSBValue (massWidth c) (parent c stage x)=0
  · simp [numerator,denominator,h,zero_value,one_value]
  · simp [numerator,denominator,h]


end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredEightLayer
