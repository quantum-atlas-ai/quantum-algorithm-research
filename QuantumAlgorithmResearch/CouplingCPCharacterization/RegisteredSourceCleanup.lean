import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredCountTree
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordTransport
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSource.DenseHistoryOracleWord
import Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatisticsDefs
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
/-! Actual primitive source count/TREE/paid inverse followed by the paid
copy/scanner word on the same physical labels. Ordinary classical Matches and
primitive accuracy imply a full physical Stinespring/reference error to the
original grand Kraus stack. Four encoded slots only; actual failure rows are
retained. No executed observed reset/discard or general-depth claim. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree.Cleanup
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
attribute [local irreducible] RegisteredTree.choose RegisteredArithmetic.arithmetic
private def join {n k : ℕ} (s : Reg n) (t : Reg k) : Reg (n+k) := (regAppendEquiv n k).symm (s,t)
private theorem join_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) : join s t (i.castAdd k)=s i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).1 i=_
  rw [Equiv.apply_symm_apply]
private theorem join_right {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin k) : join s t (Fin.natAdd n i)=t i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).2 i=_
  rw [Equiv.apply_symm_apply]
private theorem dag_zero (m n o : ℕ) : booleanDAGInput m n o (fun _ => false) (fun _ => false)=(fun _ => false) := by
  funext i
  simp [booleanDAGInput]
variable {m c R J Kp Ks : ℕ}
theorem capacity_two (hcap : 2^R*2^J=4) : J+R=2 := by
  apply (Nat.pow_right_injective (by decide : 1<2))
  change 2^(J+R)=2^2
  rw [pow_add,Nat.mul_comm]
  exact hcap

def labels (c b : ℕ) (hb : 0<b) : Fin 2 ↪ Fin (treeSize c b hb) where
  toFun := fun i => if i.val=0 then (RegisteredTree.treeTarget c b hb).castAdd b
    else (RegisteredTree.treePrefix c b hb).castAdd b
  inj' := by
    intro i j h
    have hn:=RegisteredTree.treeTarget_prefix_ne c b hb
    fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]

abbrev Fresh (m Kp Ks : ℕ) := m+(Kp+Ks)
abbrev Width (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) (Kp Ks : ℕ) :=
  CountTree.width g b hb+Fresh m Kp Ks

private def tags (hJR : J+R=2) : GrandDAGWord.Wires m J R Kp Ks ↪ (Fin 2 ⊕ Fin m) ⊕ Fin (Fresh m Kp Ks) where
  toFun := fun v => match v with
    | .inl (.inl (.inl a)) => .inl (.inr a)
    | .inl (.inl (.inr j)) => .inl (.inl (Fin.cast hJR (j.castAdd R)))
    | .inl (.inr (.inl r)) => .inl (.inl (Fin.cast hJR (Fin.natAdd J r)))
    | .inl (.inr (.inr x)) => .inr (x.castAdd (Kp+Ks))
    | .inr (.inl w) => .inr (Fin.natAdd m (w.castAdd Ks))
    | .inr (.inr w) => .inr (Fin.natAdd m (Fin.natAdd Kp w))
  inj' := by
    intro u v h
    rcases u with ((a|j)|(r|x))|(p|s) <;> rcases v with ((a'|j')|(r'|x'))|(p'|s') <;>
      simp_all [Fin.ext_iff] <;> omega

private def places (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) (Kp Ks : ℕ) :
    (Fin 2 ⊕ Fin m) ⊕ Fin (Fresh m Kp Ks) ↪ Fin (Width g b hb Kp Ks) :=
  (Function.Embedding.sumMap
    ((Function.Embedding.sumMap (labels c b hb) (Fin.castAddEmb g.nodes)).trans finSumFinEquiv.toEmbedding)
    (Function.Embedding.refl _)).trans finSumFinEquiv.toEmbedding

def wires (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b)
    (hcap : 2^R*2^J=4) (Kp Ks : ℕ) :
    GrandDAGWord.Wires m J R Kp Ks ↪ Fin (Width g b hb Kp Ks) :=
  (tags (capacity_two hcap)).trans (places g b hb Kp Ks)

def extendedPack (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b)
    (Kp Ks : ℕ) (s : Reg m) (p q : Bool) : Reg (Width g b hb Kp Ks) :=
  join (CountTree.pack g b hb s (fun _ => false) p q) (fun _ => false)

private def rawJoin {n k : ℕ} (s : Reg n) (t : Reg k) : Reg (n+k) := fun i =>
  if h : i.val<n then s ⟨i.val,h⟩ else t ⟨i.val-n,by have hi:=i.isLt;omega⟩
private theorem rawJoin_eq {n k : ℕ} (s : Reg n) (t : Reg k) : rawJoin s t=join s t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [rawJoin,join_left,join_right]

-- The exact ideal physical state has only source and two live label wires.
private theorem frame_only_target (w b : ℕ) (hb : 0<b) (q : Bool) (i : Fin (RegisteredFrame.width w b hb)) :
    RegisteredFrame.pack w b hb (fun _ => false) (fun _ => false) (fun _ => false) q i=
      if i=RegisteredFrame.target w b hb then q else false := by
  unfold RegisteredFrame.pack
  change rawJoin (n:=RegisteredFrame.sourceSize w b hb) (k:=RegisteredFrame.tailSize b)
    (booleanDAGInput (2*w) (RegisteredFrame.scratch w b hb) (RegisteredArithmetic.outputWidth b)
      (fun _ => false) (fun _ => false))
    (rawJoin (n:=(b+1)+RegisteredCompare.nodes (b+1)+1) (k:=1)
      (booleanDAGInput (b+1) (RegisteredCompare.nodes (b+1)) 1
        (rawJoin (n:=b) (k:=1) (fun _ => false) (fun _ => false)) (fun _ => false))
      (fun _ => q)) i=_
  simp only [rawJoin_eq]
  have hz : join (fun _ : Fin b => false) (fun _ : Fin 1 => false)=(fun _ => false) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [join_left,join_right]
  rw [hz,dag_zero,dag_zero]
  let z : Reg (RegisteredFrame.sourceSize w b hb) := fun _ => false
  let t : Reg (RegisteredFrame.tailSize b) :=
    join (n:=((b+1)+RegisteredCompare.nodes (b+1)+1)) (k:=1) (fun _ => false) (fun _ => q)
  change join z t i=_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [join_left]
    have hn : j.castAdd (RegisteredFrame.tailSize b)≠RegisteredFrame.target w b hb := by
      intro h
      have hv:=congrArg Fin.val h
      have hj:=j.isLt
      dsimp [RegisteredFrame.target,RegisteredFrame.width,RegisteredFrame.sourceSize,RegisteredFrame.tailSize] at hv
      omega
    change false=_
    exact (if_neg hn).symm
  · rw [join_right]
    change join (n:=((b+1)+RegisteredCompare.nodes (b+1)+1)) (k:=1) (fun _ => false) (fun _ => q) j=_
    refine Fin.addCases (m:=(b+1)+RegisteredCompare.nodes (b+1)+1) (n:=1) (fun a => ?_) (fun a => ?_) j
    · rw [join_left]
      have hn : Fin.natAdd (RegisteredFrame.sourceSize w b hb) (a.castAdd 1)≠RegisteredFrame.target w b hb := by
        intro h
        have hv:=congrArg Fin.val h
        have ha:=a.isLt
        dsimp [RegisteredFrame.target,RegisteredFrame.width,RegisteredFrame.sourceSize,RegisteredFrame.tailSize] at hv
        omega
      exact (if_neg hn).symm
    · rw [join_right]
      have he : Fin.natAdd (RegisteredFrame.sourceSize w b hb)
          (Fin.natAdd ((b+1)+RegisteredCompare.nodes (b+1)+1) a)=RegisteredFrame.target w b hb := by
        apply Fin.ext
        have ha:=a.isLt
        dsimp [RegisteredFrame.target,RegisteredFrame.width,RegisteredFrame.sourceSize,RegisteredFrame.tailSize]
        omega
      exact (if_pos he).symm

private theorem leaf_only_labels (c b : ℕ) (hb : 0<b) (p q : Bool) (i : Fin (treeSize c b hb)) :
    RegisteredTree.leafOutput c b hb (fun _ => false) p q i=
      if i=(RegisteredTree.treePrefix c b hb).castAdd b then p
      else if i=(RegisteredTree.treeTarget c b hb).castAdd b then q else false := by
  have htarget := (RegisteredFrame.target (RegisteredTree.massWidth c) b hb).isLt
  let core : Reg (RegisteredTree.coreWidth c b hb) := RegisteredFrame.pack (RegisteredTree.massWidth c) b hb
    (fun _ => false) (fun _ => false) (fun _ => false) q
  let bank : Reg (RegisteredTree.bankWidth c) := join (fun _ : Fin (4*c) => false) (fun _ : Fin 1 => p)
  let tail : Reg (RegisteredTree.tailWidth c) := booleanDAGInput (4*c+1) (RegisteredTree.choose c).nodes 0 bank (fun _ => false)
  let body : Reg (RegisteredTree.width c b hb) := join core tail
  change join body (fun _ : Fin b => false) i=_
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i
  · rw [join_left]
    change join core tail u=_
    refine Fin.addCases (fun v => ?_) (fun v => ?_) u
    · rw [join_left]
      change RegisteredFrame.pack (RegisteredTree.massWidth c) b hb (fun _ => false) (fun _ => false) (fun _ => false) q v=_
      rw [frame_only_target]
      split_ifs <;>
        simp only [Fin.ext_iff] at * <;>
        dsimp only [RegisteredTree.treePrefix,RegisteredTree.treeTarget,RegisteredTree.coreWidth,
          RegisteredTree.branchSlot,RegisteredTree.width,RegisteredTree.tailWidth,RegisteredTree.bankWidth,
          Fin.val_castAdd,Fin.val_natAdd,Fin.val_mk] at * <;> simp_all <;> omega
    · rw [join_right]
      change booleanDAGInput (4*c+1) (RegisteredTree.choose c).nodes 0 bank (fun _ => false) v=_
      refine Fin.addCases (fun v => ?_) (fun v => ?_) v
      · have hv : booleanDAGInput (4*c+1) (RegisteredTree.choose c).nodes 0
            (join (fun _ : Fin (4*c) => false) (fun _ : Fin 1 => p)) (fun _ => false)
            (v.castAdd (RegisteredTree.choose c).nodes)=join (fun _ : Fin (4*c) => false) (fun _ : Fin 1 => p) v := by
          have hi : v.val<4*c+1 := v.isLt
          simp only [booleanDAGInput,Fin.val_castAdd,dif_pos hi]
          rfl
        change booleanDAGInput (4*c+1) (RegisteredTree.choose c).nodes 0
          (join (fun _ : Fin (4*c) => false) (fun _ : Fin 1 => p)) (fun _ => false) _=_
        rw [hv]
        refine Fin.addCases (fun v => ?_) (fun v => ?_) v
        · rw [join_left]
          split_ifs <;>
        simp only [Fin.ext_iff] at * <;>
        dsimp only [RegisteredTree.treePrefix,RegisteredTree.treeTarget,RegisteredTree.coreWidth,
          RegisteredTree.branchSlot,RegisteredTree.width,RegisteredTree.tailWidth,RegisteredTree.bankWidth,
          Fin.val_castAdd,Fin.val_natAdd,Fin.val_mk] at * <;> simp_all <;> omega
        · rw [join_right]
          split_ifs <;>
        simp only [Fin.ext_iff] at * <;>
        dsimp only [RegisteredTree.treePrefix,RegisteredTree.treeTarget,RegisteredTree.coreWidth,
          RegisteredTree.branchSlot,RegisteredTree.width,RegisteredTree.tailWidth,RegisteredTree.bankWidth,
          Fin.val_castAdd,Fin.val_natAdd,Fin.val_mk] at * <;> simp_all
      · have hv : booleanDAGInput (4*c+1) (RegisteredTree.choose c).nodes 0
            (join (fun _ : Fin (4*c) => false) (fun _ : Fin 1 => p)) (fun _ => false)
            (Fin.natAdd (4*c+1) v)=false := by
          have hn : ¬(4*c+1)+v.val<4*c+1 := by omega
          simp only [booleanDAGInput,Fin.val_natAdd,dif_neg hn]
          split_ifs <;> rfl
        change booleanDAGInput (4*c+1) (RegisteredTree.choose c).nodes 0
          (join (fun _ : Fin (4*c) => false) (fun _ : Fin 1 => p)) (fun _ => false) (Fin.natAdd (4*c+1) v)=_
        rw [hv]
        split_ifs <;>
        simp only [Fin.ext_iff] at * <;>
        dsimp only [RegisteredTree.treePrefix,RegisteredTree.treeTarget,RegisteredTree.coreWidth,
          RegisteredTree.branchSlot,RegisteredTree.width,RegisteredTree.tailWidth,RegisteredTree.bankWidth,
          Fin.val_castAdd,Fin.val_natAdd,Fin.val_mk] at * <;> simp_all <;> omega
  · rw [join_right]
    split_ifs <;>
        simp only [Fin.ext_iff] at * <;>
        dsimp only [RegisteredTree.treePrefix,RegisteredTree.treeTarget,RegisteredTree.coreWidth,
          RegisteredTree.branchSlot,RegisteredTree.width,RegisteredTree.tailWidth,RegisteredTree.bankWidth,
          Fin.val_castAdd,Fin.val_natAdd,Fin.val_mk] at * <;> simp_all <;> omega


private theorem places_label (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) (Kp Ks : ℕ) (i : Fin 2) :
    places g b hb Kp Ks (.inl (.inl i))=((labels c b hb i).castAdd (m+g.nodes)).castAdd (Fresh m Kp Ks) := rfl
private theorem places_source (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) (Kp Ks : ℕ) (i : Fin m) :
    places g b hb Kp Ks (.inl (.inr i))=(Fin.natAdd (treeSize c b hb) (i.castAdd g.nodes)).castAdd (Fresh m Kp Ks) := rfl
private theorem places_fresh (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) (Kp Ks : ℕ) (i : Fin (Fresh m Kp Ks)) :
    places g b hb Kp Ks (.inr i)=Fin.natAdd (CountTree.width g b hb) i := rfl
private def liveValues (s : Reg m) (p q : Bool) : (Fin 2 ⊕ Fin m) ⊕ Fin (Fresh m Kp Ks) → Bool :=
  Sum.elim (Sum.elim (fun i => if i.val=0 then q else p) s) (fun _ => false)
private theorem pack_places (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) (Kp Ks : ℕ)
    (s : Reg m) (p q : Bool) (v : (Fin 2 ⊕ Fin m) ⊕ Fin (Fresh m Kp Ks)) :
    extendedPack g b hb Kp Ks s p q (places g b hb Kp Ks v)=liveValues s p q v := by
  rcases v with (i|a)|w
  · rw [places_label]
    change join (CountTree.pack g b hb s (fun _ => false) p q) (fun _ => false) _=_
    rw [join_left]
    let l : Reg (treeSize c b hb) := RegisteredTree.leafOutput c b hb (fun _ => false) p q
    let t : Reg (m+g.nodes) := booleanDAGInput m g.nodes 0 s (fun _ => false)
    change join l t _=_
    rw [join_left]
    change RegisteredTree.leafOutput c b hb (fun _ => false) p q (labels c b hb i)=_
    rw [leaf_only_labels]
    have hn : (RegisteredTree.treeTarget c b hb).castAdd b≠(RegisteredTree.treePrefix c b hb).castAdd b := by
      intro h
      exact RegisteredTree.treeTarget_prefix_ne c b hb ((Fin.castAdd_injective _ b) h)
    fin_cases i
    · change (if (RegisteredTree.treeTarget c b hb).castAdd b=(RegisteredTree.treePrefix c b hb).castAdd b then p
        else if (RegisteredTree.treeTarget c b hb).castAdd b=(RegisteredTree.treeTarget c b hb).castAdd b then q else false)=q
      rw [if_neg hn,if_pos rfl]
    · change (if (RegisteredTree.treePrefix c b hb).castAdd b=(RegisteredTree.treePrefix c b hb).castAdd b then p
        else if (RegisteredTree.treePrefix c b hb).castAdd b=(RegisteredTree.treeTarget c b hb).castAdd b then q else false)=p
      rw [if_pos rfl]
  · rw [places_source]
    change join (CountTree.pack g b hb s (fun _ => false) p q) (fun _ => false) _=_
    rw [join_left]
    change join (RegisteredTree.leafOutput c b hb (fun _ => false) p q)
      (booleanDAGInput m g.nodes 0 s (fun _ => false)) _=_
    rw [join_right]
    have ha:=a.isLt
    simp only [booleanDAGInput,Fin.val_castAdd,dif_pos ha,liveValues,Sum.elim_inl,Sum.elim_inr]
  · rw [places_fresh]
    exact join_right _ _ w

private theorem pack_outside (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) (Kp Ks : ℕ)
    (s : Reg m) (p q : Bool) (i : Fin (Width g b hb Kp Ks))
    (hi : ¬∃v, places g b hb Kp Ks v=i) : extendedPack g b hb Kp Ks s p q i=false := by
  change join (CountTree.pack g b hb s (fun _ => false) p q) (fun _ => false) i=_
  revert hi
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i
  · intro hi
    rw [join_left]
    let l : Reg (treeSize c b hb) := RegisteredTree.leafOutput c b hb (fun _ => false) p q
    let t : Reg (m+g.nodes) := booleanDAGInput m g.nodes 0 s (fun _ => false)
    change join l t u=_
    revert hi
    refine Fin.addCases (fun v => ?_) (fun v => ?_) u
    · intro hi
      rw [join_left]
      change RegisteredTree.leafOutput c b hb (fun _ => false) p q v=_
      rw [leaf_only_labels]
      have hp : v≠(RegisteredTree.treePrefix c b hb).castAdd b := by
        intro h; subst v
        exact hi ⟨.inl (.inl 1),rfl⟩
      have hq : v≠(RegisteredTree.treeTarget c b hb).castAdd b := by
        intro h; subst v
        exact hi ⟨.inl (.inl 0),rfl⟩
      simp only [if_neg hp,if_neg hq]
    · intro hi
      rw [join_right]
      change booleanDAGInput m g.nodes 0 s (fun _ => false) v=_
      revert hi
      refine Fin.addCases (m:=m) (n:=g.nodes) (fun a => ?_) (fun w => ?_) v
      · intro hi
        exact False.elim (hi ⟨.inl (.inr a),rfl⟩)
      · intro _
        have hn : ¬ m+w.val < m := by omega
        simp only [booleanDAGInput,Fin.val_natAdd,dif_neg hn]
        split_ifs <;> rfl
  · intro _
    exact join_right _ _ u

private theorem tags_surjective (hJR : J+R=2) : Function.Surjective (tags (m:=m) (Kp:=Kp) (Ks:=Ks) hJR) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr ?_ |>.2
  refine ⟨(tags hJR).injective,?_⟩
  simp only [GrandDAGWord.Wires,GrandDAGWord.Banks,Fresh,Fintype.card_sum,Fintype.card_fin]
  omega

private theorem tags_values (hJR : J+R=2) (s : Reg m) (r : Reg R) (j : Reg J) (p q : Bool)
    (hl : ∀ i : Fin 2, join j r (Fin.cast hJR.symm i)=if i.val=0 then q else p)
    (v : GrandDAGWord.Wires m J R Kp Ks) :
    liveValues s p q (tags hJR v)=GrandDAGWord.values s j r (fun _ => false) v := by
  rcases v with ((a|j')|(r'|x))|(w|w)
  · rfl
  · change (if (Fin.cast hJR (j'.castAdd R)).val=0 then q else p)=j j'
    have ht:=(hl (Fin.cast hJR (j'.castAdd R))).symm
    change (if (Fin.cast hJR (j'.castAdd R)).val=0 then q else p)=join j r (j'.castAdd R) at ht
    exact ht.trans (join_left j r j')
  · change (if (Fin.cast hJR (Fin.natAdd J r')).val=0 then q else p)=r r'
    have ht:=(hl (Fin.cast hJR (Fin.natAdd J r'))).symm
    change (if (Fin.cast hJR (Fin.natAdd J r')).val=0 then q else p)=join j r (Fin.natAdd J r') at ht
    exact ht.trans (join_right j r r')
  · rfl
  · rfl
  · rfl

theorem pack_state (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b)
    (hcap : 2^R*2^J=4) (Kp Ks : ℕ) (s : Reg m) (r : Reg R) (j : Reg J) (p q : Bool)
    (hl : ∀ i : Fin 2, join j r (Fin.cast (capacity_two hcap).symm i)=if i.val=0 then q else p) :
    GrandDAGWord.state (wires g b hb hcap Kp Ks) (fun _ => false) s j r (fun _ => false)=
      extendedPack g b hb Kp Ks s p q := by
  funext i
  by_cases hi : ∃v, places g b hb Kp Ks v=i
  · obtain ⟨v,rfl⟩:=hi
    obtain ⟨u,rfl⟩:=tags_surjective (m:=m) (Kp:=Kp) (Ks:=Ks) (capacity_two hcap) v
    change GrandDAGWord.state (wires g b hb hcap Kp Ks) (fun _ => false) s j r (fun _ => false)
      ((wires g b hb hcap Kp Ks) u)=_
    rw [GrandDAGWord.state_read]
    exact ((pack_places g b hb Kp Ks s p q (tags (capacity_two hcap) u)).trans
      (tags_values (capacity_two hcap) s r j p q hl u)).symm
  · have he : ¬∃u, (wires g b hb hcap Kp Ks) u=i := by
      rintro ⟨u,hu⟩
      exact hi ⟨tags (capacity_two hcap) u,hu⟩
    rw [GrandDAGWord.state,Function.extend_apply' _ _ _ he]
    exact (pack_outside g b hb Kp Ks s p q i hi).symm

def fourIndex : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr _root_.finTwoEquiv.symm _root_.finTwoEquiv.symm).trans finProdFinEquiv
private theorem index_labels (hcap : 2^R*2^J=4) (r : Fin (2^R)) (j : Fin (2^J)) (p q : Bool)
    (hidx : Source.leafIndex hcap (r,j)=fourIndex (p,q)) :
    ∀ i : Fin 2, join (bits J j.val) (bits R r.val) (Fin.cast (capacity_two hcap).symm i)=if i.val=0 then q else p := by
  have hJR:=capacity_two hcap
  have hJ : J≤2 := by omega
  interval_cases J
  · have hR : R=2 := by omega
    subst R
    intro i
    fin_cases r
    all_goals fin_cases j
    all_goals cases p <;> cases q <;> fin_cases i <;> decide +revert
  · have hR : R=1 := by omega
    subst R
    intro i
    fin_cases r
    all_goals fin_cases j
    all_goals cases p <;> cases q <;> fin_cases i <;> decide +revert
  · have hR : R=0 := by omega
    subst R
    intro i
    fin_cases r
    all_goals fin_cases j
    all_goals cases p <;> cases q <;> fin_cases i <;> decide +revert


noncomputable def appendZero (N K : ℕ) : Matrix (Reg (N+K)) (Reg N) ℂ :=
  fun z v => if z=join v (fun _ => false) then 1 else 0
private theorem appendZero_ket (N K : ℕ) (v : Reg N) :
    appendZero N K *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (join v (fun _ => false)) := by
  funext z
  simp [appendZero,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem rect_ket {A O : Type} [Fintype A] [DecidableEq A] (M : Matrix O A ℂ) (a : A) (o : O) :
    (M *ᵥ Qatlib.Foundations.PureStateMath.Ket a) o=M o a := by simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem stateColumns_ket (m n : ℕ) (a : Fin n) :
    stateColumns m n *ᵥ Qatlib.Foundations.PureStateMath.Ket a=Qatlib.Foundations.PureStateMath.Ket (bits m a.val) := by
  funext v
  rw [rect_ket]
  rfl
private theorem ideal_ket (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) (s : Reg m) :
    idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=∑ p : Bool, ∑ q : Bool,
      RegisteredTree.leafAmplitude c ((g).value s) p q • Qatlib.Foundations.PureStateMath.Ket (CountTree.pack g b hb s (fun _ => false) p q) := by
  funext v
  rw [rect_ket]
  rfl
private theorem fourIndex_value (p q : Bool) : fourIndex (p,q)=if p then (if q then 3 else 2) else (if q then 1 else 0) := by
  cases p <;> cases q <;> rfl
private theorem padded_sum {V : Type} [AddCommMonoid V] (N κ s : ℕ) (hκ : κ≤N) (f : Fin κ × Fin s → V) :
    (∑ t : Fin N × Fin s, if hr : t.1.val<κ then f (⟨t.1.val,hr⟩,t.2) else 0)=∑ t, f t := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hκ
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_add]
  have hpad (r : Fin d) : ¬κ+r.val<κ := by omega
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  simp [hpad]

private theorem appendZero_gram (N K : ℕ) : (appendZero N K).conjTranspose*appendZero N K=1 := by
  have hf : Function.Injective (fun v : Reg N => join v (fun _ : Fin K => false)) := by
    intro s t h
    funext i
    simpa only [join_left] using congrFun h (i.castAdd K)
  ext s t
  simp [appendZero,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
private theorem front_zero (N K : ℕ) (v : Reg N) :
    wireContextExtend (RegisteredTree.frontWires N K) (fun _ => false) v=join v (fun _ : Fin K => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change wireContextExtend (RegisteredTree.frontWires N K) (fun _ => false) v ((RegisteredTree.frontWires N K) j)=_
    rw [(wire_context_extend _ _ _ _).1,join_left]
  · have hn : ¬∃a, (RegisteredTree.frontWires N K) a=Fin.natAdd N j := by
      rintro ⟨a,ha⟩
      have hv:=congrArg Fin.val ha
      have hi:=a.isLt
      change a.val=N+j.val at hv
      omega
    rw [(wire_context_extend _ _ _ _).2.1 v _ hn,join_right]
private theorem appendZero_embed (N K : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    appendZero N K *ᵥ ψ=wireContextEmbed (RegisteredTree.frontWires N K) (fun _ => false) ψ := by
  funext z
  simp only [appendZero,Matrix.mulVec,dotProduct,wireContextEmbed,front_zero,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hz : z=join v (fun _ : Fin K => false) <;> simp [hz]
private theorem appendZero_word (N K : ℕ) (gs : List FiniteGateCode) (hg : finiteWordLegal N gs=true) :
    finiteCodeWordMatrix (N+K) gs*appendZero N K=appendZero N K*finiteCodeWordMatrix N gs := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,appendZero_ket,← Matrix.mulVec_mulVec,appendZero_embed]
  have h:=RegisteredTree.word_context N K gs hg (fun _ => false) (Qatlib.Foundations.PureStateMath.Ket v)
  rw [wire_context_ket,front_zero] at h
  exact h

def fullWord (g : GrandDAGBlock m (Fin (4*c))) (image : GrandDAGBlock (m+R) (Fin m))
    (pre : Preimage m R J) (b : ℕ) (hb : 0<b) (hcap : 2^R*2^J=4) : List FiniteGateCode :=
  CountTree.word g b hb++GrandDAGWord.code image pre (wires g b hb hcap pre.nodes (block image pre).nodes)
theorem full_resources (g : GrandDAGBlock m (Fin (4*c))) (image : GrandDAGBlock (m+R) (Fin m))
    (pre : Preimage m R J) (b : ℕ) (hb : 0<b) (hcap : 2^R*2^J=4) :
    let e:=wires g b hb hcap pre.nodes (block image pre).nodes
    finiteWordLegal (Width g b hb pre.nodes (block image pre).nodes) (fullWord g image pre b hb hcap)=true ∧
    QueryCount (finiteCodeCircuit (Width g b hb pre.nodes (block image pre).nodes) (fullWord g image pre b hb hcap))=0 ∧
    GateCount (finiteCodeCircuit (Width g b hb pre.nodes (block image pre).nodes) (fullWord g image pre b hb hcap))=(fullWord g image pre b hb hcap).length ∧
    (fullWord g image pre b hb hcap).length=2*(countLoad g b hb).length+
      (RegisteredTree.twoDepthWord c b hb).length+(GrandDAGWord.code image pre e).length ∧
    (GrandDAGWord.code image pre e).length≤30*(pre.nodes+(block image pre).nodes)+2*m+J := by
  dsimp only
  have ht:=CountTree.word_resources g b hb
  have he:=RegisteredTree.word_legal (k:=Fresh m pre.nodes (block image pre).nodes) (CountTree.word g b hb) ht.1
  have hc:=GrandDAGWord.resources image pre (wires g b hb hcap pre.nodes (block image pre).nodes)
  refine ⟨?_,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,?_,hc.2.2.2⟩
  · simpa only [fullWord,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨he,hc.1⟩
  · rw [fullWord,List.length_append,ht.2.2.2]

private theorem reference_isometry {A O : Type} [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O]
    (F : Matrix O A ℂ) (hF : F.conjTranspose*F=1) (q : ℕ) :
    ‖F ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)‖≤1 := by
  exact (l2_norm_kronecker_le _ _).trans
    ((mul_le_mul (isometry_norm_le hF) l2_norm_one_le (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1))

section Source
variable {n κ B k : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (hflag : ∀ a r j, pre.value (sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=(P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
  pre.value (sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=bits m x.val i)
variable (hκ : κ≤2^R) (k : ℕ) (hB : 0<B) (hcap : 2^R*2^J=4)
local notation "g" => Source.fourArray κ pre prob ratio k hB hcap
local notation "D" => GrandDAGCounts.fields n κ prob ratio
attribute [local irreducible] Source.fourArray

include hflag hraw in
private theorem count_fraction (a : Fin n) (i : Fin κ × Fin (2^J))
    (ht : 0<RegisteredTree.totalMass (k+1) ((g).value (bits m a.val))) :
    (GrandDAGCounts.sourceCount κ prob ratio k G P a (Fin.castLE hκ i.1,i.2) : ℝ)/
        RegisteredTree.totalMass (k+1) ((g).value (bits m a.val))=
      GrandNumericalFields.normalizedSlot G P D (2^k) a i := by
  have hscale : ((2^k : ℕ) : ℝ)≠0 := by positivity
  have hT : (RegisteredTree.totalMass (k+1) ((g).value (bits m a.val)) : ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt ht)
  unfold GrandNumericalFields.normalizedSlot
  simp only [GrandDAGCounts.sourceCount,Fin.val_castLE,dif_pos i.1.isLt]
  rw [← Finset.sum_div,← Nat.cast_sum]
  rw [← Source.total_four_count G P pre prob ratio hflag hraw hκ k hB hcap a]
  field_simp

include hflag hraw in
private theorem source_amplitude (a : Fin n) (p q : Bool)
    (ht : 0<RegisteredTree.totalMass (k+1) ((g).value (bits m a.val))) :
    RegisteredTree.leafAmplitude (k+1) ((g).value (bits m a.val)) p q=
      (Real.sqrt ((GrandDAGCounts.sourceCount κ prob ratio k G P a
        ((Source.leafIndex hcap).symm (fourIndex (p,q))) : ℝ)/
          RegisteredTree.totalMass (k+1) ((g).value (bits m a.val))) : ℂ) := by
  rw [RegisteredTree.leafAmplitude_normalized _ _ p q ht]
  have hv:=Source.value_four_count G P pre prob ratio hflag hraw k hB hcap a
    ((Source.leafIndex hcap).symm (fourIndex (p,q)))
  rw [Equiv.apply_symm_apply,fourIndex_value] at hv
  rw [hv,fourIndex_value]

private theorem before_coefficients (b : ℕ) (hb : 0<b) (a : Fin n) :
    (GrandDAGWord.before (n:=n) (κ:=κ) image pre (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false)*finiteGrandFrame G P D (2^k)) *ᵥ Qatlib.Foundations.PureStateMath.Ket a=
      ∑ i : Fin κ × Fin (2^J),
        (Real.sqrt (GrandNumericalFields.normalizedSlot G P D (2^k) a i) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.beforeBasis image pre (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false) a i) := by
  funext v
  rw [rect_ket]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]
  simp only [Matrix.mul_apply,GrandDAGWord.before,finiteGrandFrame,FiniteWeights.columnFrame,
    Fintype.sum_prod_type,mul_ite,mul_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro old _ hoa
    simp [hoa]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

include hflag hraw hκ in
private theorem ideal_frame (b : ℕ) (hb : 0<b)
    (ht : ∀ a : Fin n, 0<RegisteredTree.totalMass (k+1) ((g).value (bits m a.val))) :
    appendZero (CountTree.width g b hb) (Fresh m pre.nodes (block image pre).nodes)*
        idealOutput g b hb*stateColumns m n=
      GrandDAGWord.before (n:=n) (κ:=κ) image pre (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false)*finiteGrandFrame G P D (2^k) := by
  let F:=appendZero (CountTree.width g b hb) (Fresh m pre.nodes (block image pre).nodes)
  have hcolumn (a : Fin n) :
      (F*idealOutput g b hb*stateColumns m n) *ᵥ Qatlib.Foundations.PureStateMath.Ket a=
        ∑ i : Fin κ × Fin (2^J),
          (Real.sqrt (GrandNumericalFields.normalizedSlot G P D (2^k) a i) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.beforeBasis image pre (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false) a i) := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,stateColumns_ket,ideal_ket]
    simp only [Matrix.mulVec_sum,Matrix.mulVec_smul]
    simp_rw [show ∀ s : Reg (CountTree.width g b hb), F *ᵥ Qatlib.Foundations.PureStateMath.Ket s=Qatlib.Foundations.PureStateMath.Ket (join s (fun _ => false)) from
      fun s => appendZero_ket _ _ s]
    change (∑ p : Bool, ∑ q : Bool,
      RegisteredTree.leafAmplitude (k+1) ((g).value (bits m a.val)) p q •
        Qatlib.Foundations.PureStateMath.Ket (extendedPack g b hb pre.nodes (block image pre).nodes (bits m a.val) p q))=_
    let f : Bool × Bool → Qatlib.Foundations.PureStateMath.QState (Reg (Width g b hb pre.nodes (block image pre).nodes)) := fun t =>
      RegisteredTree.leafAmplitude (k+1) ((g).value (bits m a.val)) t.1 t.2 •
        Qatlib.Foundations.PureStateMath.Ket (extendedPack g b hb pre.nodes (block image pre).nodes (bits m a.val) t.1 t.2)
    change (∑ p : Bool, ∑ q : Bool, f (p,q))=_
    rw [← Fintype.sum_prod_type f]
    rw [← ((Source.leafIndex hcap).trans fourIndex.symm).sum_comp f]
    trans ∑ t : GrandDAGCounts.Position R J,
      if hr : t.1.val<κ then
        (Real.sqrt (GrandNumericalFields.normalizedSlot G P D (2^k) a (⟨t.1.val,hr⟩,t.2)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.beforeBasis image pre (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false) a (⟨t.1.val,hr⟩,t.2)) else 0
    · apply Finset.sum_congr rfl
      intro t _
      let pq:=fourIndex.symm (Source.leafIndex hcap t)
      have hx : Source.leafIndex hcap t=fourIndex pq := (fourIndex.apply_symm_apply _).symm
      change f pq=_
      dsimp only [f]
      rw [source_amplitude G P pre prob ratio hflag hraw k hB hcap a pq.1 pq.2 (ht a)]
      have hx' : (Source.leafIndex hcap).symm (fourIndex (pq.1,pq.2))=t := by
        rw [← hx,Equiv.symm_apply_apply]
      rw [hx']
      split_ifs with hr
      · let i : Fin κ × Fin (2^J):=(⟨t.1.val,hr⟩,t.2)
        have hc:=count_fraction G P pre prob ratio hflag hraw hκ k hB hcap a i (ht a)
        change (GrandDAGCounts.sourceCount κ prob ratio k G P a t : ℝ)/
          RegisteredTree.totalMass (k+1) ((g).value (bits m a.val))=_ at hc
        rw [hc]
        have hl:=index_labels hcap t.1 t.2 pq.1 pq.2 hx
        have heq:=pack_state g b hb hcap pre.nodes (block image pre).nodes (bits m a.val)
          (bits R t.1.val) (bits J t.2.val) pq.1 pq.2 hl
        exact congrArg (fun z => (Real.sqrt (GrandNumericalFields.normalizedSlot G P D (2^k) a i) : ℂ) • Qatlib.Foundations.PureStateMath.Ket z) heq.symm
      · simp only [GrandDAGCounts.sourceCount,dif_neg hr, Nat.cast_zero,zero_div,Real.sqrt_zero,Complex.ofReal_zero,zero_smul]
    · exact padded_sum (V:=Qatlib.Foundations.PureStateMath.QState (Reg (Width g b hb pre.nodes (block image pre).nodes))) (2^R) κ (2^J) hκ
        (fun i => (Real.sqrt (GrandNumericalFields.normalizedSlot G P D (2^k) a i) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.beforeBasis image pre (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false) a i))
  ext v a
  have h:=(hcolumn a).trans (before_coefficients G P image pre prob ratio k hB hcap b hb a).symm
  simpa only [rect_ket] using congrFun h v

/-- Same executed count/TREE/inverse/cleanup word, original source Kraus target,
all physical output rows and raw source/reference columns. -/
theorem original_reference (π : StationaryLaw S) (hMatch : Matches G P image pre)
    (hp : ∀ r, 0<((D).probability r).2) (hd : ∀ x a, 0<((D).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0≤C) (hep : 0≤ep) (her : 0≤er)
    (hC : ∀ x a, π.prob x/π.prob a≤C)
    (hpe : ∀ r, |(D).probabilityValue r-G.probability r|≤ep)
    (hre : ∀ x a, |(D).ratioValue x a-π.prob x/π.prob a|≤er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))<1)
    (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (q : ℕ) :
    let e:=wires g b hb hcap pre.nodes (block image pre).nodes
    let H:=appendZero (CountTree.width g b hb) (Fresh m pre.nodes (block image pre).nodes)
    let A:=inputColumns g b hb*stateColumns m n
    ‖((finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes) (fullWord g image pre b hb hcap)*(H*A)-
      GrandDAGWord.after (n:=n) (κ:=κ) image pre e (fun _ => false)*grandKrausStack G π) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ))‖≤
        24/((2^b : ℕ) : ℝ)+Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))) := by
  dsimp only
  let e:=wires g b hb hcap pre.nodes (block image pre).nodes
  let H:=appendZero (CountTree.width g b hb) (Fresh m pre.nodes (block image pre).nodes)
  let A:=inputColumns g b hb*stateColumns m n
  let U:=finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes) (GrandDAGWord.code image pre e)
  let M:=finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes) (fullWord g image pre b hb hcap)
  let M0:=finiteCodeWordMatrix (CountTree.width g b hb) (CountTree.word g b hb)
  let B0:=GrandDAGWord.before (n:=n) (κ:=κ) image pre e (fun _ => false)
  let F0:=finiteGrandFrame G P D (2^k)
  let V0:=originalGrandFrame G π P
  let T:=GrandDAGWord.after (n:=n) (κ:=κ) image pre e (fun _ => false)*grandKrausStack G π
  have hT (a : Fin n) : 0<RegisteredTree.totalMass (k+1) ((g).value (bits m a.val)) :=
    Source.total_positive_of_primitive G π P pre prob ratio hMatch.pre_flag hMatch.pre_raw
      hMatch.seed_capacity k hB hcap hp hd C ep er hC0 hep her hC hpe hre hsmall a
  have hFrame : H*idealOutput g b hb*stateColumns m n=B0*F0 :=
    ideal_frame (G:=G) (P:=P) (image:=image) (pre:=pre) (prob:=prob) (ratio:=ratio)
      (hflag:=hMatch.pre_flag) (hraw:=hMatch.pre_raw) (hκ:=hMatch.seed_capacity)
      (k:=k) (hB:=hB) (hcap:=hcap) b hb hT
  have hOrig : U*B0*V0=T := GrandDAGWord.original_frame image pre G P hMatch π e (fun _ => false)
  have hM : M*H=(U*H)*M0 := by
    change (finiteCodeWordMatrix _ (CountTree.word g b hb++GrandDAGWord.code image pre e))*H=(U*H)*M0
    rw [finiteWordMatrix_append]
    change (U*finiteCodeWordMatrix _ (CountTree.word g b hb))*H=_
    rw [Matrix.mul_assoc]
    rw [appendZero_word _ _ _ (CountTree.word_resources g b hb).1]
    exact (Matrix.mul_assoc U H M0).symm
  have hPrep : (U*H)*(idealOutput g b hb*stateColumns m n)=(U*B0)*F0 := by
    simpa only [Matrix.mul_assoc] using congrArg (fun Z => U*Z) hFrame
  have hInput : M*(H*A)=(U*H)*(M0*A) := by
    rw [← Matrix.mul_assoc,hM,Matrix.mul_assoc]
  have hFactor : M*(H*A)-T=
      (U*H)*(M0*A-idealOutput g b hb*stateColumns m n)+(U*B0)*(F0-V0) := by
    rw [Matrix.mul_sub,Matrix.mul_sub,hPrep,hInput,← hOrig]
    abel
  have hU : U.conjTranspose*U=1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (GrandDAGWord.unitary image pre e)
  have hUH : (U*H).conjTranspose*(U*H)=1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.conjTranspose,hU,Matrix.one_mul]
    exact appendZero_gram _ _
  have hUB : (U*B0).conjTranspose*(U*B0)=1 := by
    exact GrandDAGWord.inputImage_gram image pre e (fun _ => false) hMatch.state_capacity hMatch.seed_capacity
  have h1:=reference_isometry (U*H) hUH q
  have h2:=reference_isometry (U*B0) hUB q
  have he1:=encoded_reference_error (R:=Fin q) g n b hMatch.state_capacity hb hb2
  have he2:=(grand_coefficient_frame_endpoint G π P D hp hd (2^k) (by positivity)
    (C*ep+er+ep*er) (by positivity)
    (slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her hC hpe hre) hsmall).2.2.2 q
  change ‖(M*(H*A)-T) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)‖≤_
  rw [hFactor]
  have hK : ((U*H)*(M0*A-idealOutput g b hb*stateColumns m n)+(U*B0)*(F0-V0)) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ)=
      ((U*H) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))*
        ((M0*A-idealOutput g b hb*stateColumns m n) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))+
      ((U*B0) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))*
        ((F0-V0) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul]
    ext i j
    simp only [Matrix.kroneckerMap_apply,Matrix.add_apply,add_mul]
  rw [hK]
  calc
    _≤‖((U*H) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))*
        ((M0*A-idealOutput g b hb*stateColumns m n) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))‖+
      ‖((U*B0) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))*
        ((F0-V0) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))‖ := norm_add_le _ _
    _≤‖(U*H) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)‖*
        ‖(M0*A-idealOutput g b hb*stateColumns m n) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)‖+
      ‖(U*B0) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)‖*
        ‖(F0-V0) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _≤_ := by
      have ha:=mul_le_mul h1 he1 (norm_nonneg _) (by norm_num : (0 : ℝ)≤1)
      have hb':=mul_le_mul h2 he2 (norm_nonneg _) (by norm_num : (0 : ℝ)≤1)
      simpa only [one_mul] using add_le_add ha hb'
end Source

/-- Reusable zero-work registered-frame coordinate. This is an identity for
an explicitly supplied input, not a physical reset or cleanliness claim. -/
theorem registered_frame_only_target (w b : ℕ) (hb : 0 < b) (q : Bool)
    (i : Fin (RegisteredFrame.width w b hb)) :
    RegisteredFrame.pack w b hb (fun _ => false) (fun _ => false) (fun _ => false) q i=
      if i=RegisteredFrame.target w b hb then q else false := frame_only_target w b hb q i

/-- Generic zero-ancilla embedding laws reused by arbitrary-height consumers. -/
theorem append_zero_ket (N K : ℕ) (v : Reg N) :
    appendZero N K *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv N K).symm (v,fun _ => false)) := appendZero_ket N K v

theorem append_zero_gram (N K : ℕ) : (appendZero N K).conjTranspose*appendZero N K=1 := appendZero_gram N K

theorem append_zero_word (N K : ℕ) (gs : List FiniteGateCode) (hg : finiteWordLegal N gs=true) :
    finiteCodeWordMatrix (N+K) gs*appendZero N K=appendZero N K*finiteCodeWordMatrix N gs :=
  appendZero_word N K gs hg

theorem padded_sum_generic {V : Type} [AddCommMonoid V] (N κ s : ℕ) (hκ : κ ≤ N)
    (f : Fin κ × Fin s → V) :
    (∑ t : Fin N × Fin s, if hr : t.1.val < κ then f (⟨t.1.val,hr⟩,t.2) else 0)=∑ t, f t :=
  padded_sum N κ s hκ f

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree.Cleanup
