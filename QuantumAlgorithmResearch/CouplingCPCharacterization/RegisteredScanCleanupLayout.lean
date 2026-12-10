import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceBits
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCountOutput
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSourceCleanup
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual gate-address assignment from the scan's existing labels to the
copy/scanner banks. Old source inputs stay in their existing tail. Output x
and two clean node regions are explicitly appended; no SWAP or reset word
is hidden in this coordinate description. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCleanupLayout
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanCountFrame RegisteredScanSourceBits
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

variable {m c p R J Kp Ks : ℕ}
abbrev Fresh (m Kp Ks : ℕ) := m+(Kp+Ks)
abbrev Width (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) (Kp Ks : ℕ) :=
  RegisteredScanCountFrame.width g b hb+Fresh m Kp Ks

private def tags (hcap : R+J=p+1) :
    GrandDAGWord.Wires m J R Kp Ks ↪ (Fin (p+1) ⊕ Fin m) ⊕ Fin (Fresh m Kp Ks) where
  toFun := fun v => match v with
    | .inl (.inl (.inl a)) => .inl (.inr a)
    | .inl (.inl (.inr j)) => .inl (.inl (Fin.cast ((Nat.add_comm J R).trans hcap) (j.castAdd R)))
    | .inl (.inr (.inl r)) => .inl (.inl (Fin.cast ((Nat.add_comm J R).trans hcap) (Fin.natAdd J r)))
    | .inl (.inr (.inr x)) => .inr (x.castAdd (Kp+Ks))
    | .inr (.inl w) => .inr (Fin.natAdd m (w.castAdd Ks))
    | .inr (.inr w) => .inr (Fin.natAdd m (Fin.natAdd Kp w))
  inj' := by
    intro u v h
    rcases u with ((a|j)|(r|x))|(q|s) <;> rcases v with ((a'|j')|(r'|x'))|(q'|s') <;>
      simp_all [Fin.ext_iff] <;> omega

private def places (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) (Kp Ks : ℕ) :
    (Fin (p+1) ⊕ Fin m) ⊕ Fin (Fresh m Kp Ks) ↪ Fin (Width g b hb Kp Ks) :=
  (Function.Embedding.sumMap
    ((Function.Embedding.sumMap (labelWire c p b hb) (Fin.castAddEmb g.nodes)).trans finSumFinEquiv.toEmbedding)
    (Function.Embedding.refl _)).trans finSumFinEquiv.toEmbedding

/-- Every cleanup gate is emitted on these actual scan/source/fresh wires. -/
def wires (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) :
    GrandDAGWord.Wires m J R Kp Ks ↪ Fin (Width g b hb Kp Ks) :=
  (tags hcap).trans (places g b hb Kp Ks)

def extendedPack (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (Kp Ks : ℕ) (s : Reg m) (u : Reg p) (t : Bool) : Reg (Width g b hb Kp Ks) :=
  join (RegisteredScanCountFrame.pack g b hb s (fun _ => false) u (fun _ => false) (fun _ => false) t)
    (fun _ => false)

theorem wires_old (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (i : Fin m) :
    wires g b hb hcap Kp Ks (.inl (.inl (.inl i)))=
      (Fin.natAdd (RegisteredScanLayer.width c p b hb) (i.castAdd g.nodes)).castAdd (Fresh m Kp Ks) := rfl

theorem wires_rank (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (i : Fin J) :
    wires g b hb hcap Kp Ks (.inl (.inl (.inr i)))=
      ((rankWire c p b hb hcap i).castAdd (m+g.nodes)).castAdd (Fresh m Kp Ks) := rfl

theorem wires_seed (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (i : Fin R) :
    wires g b hb hcap Kp Ks (.inl (.inr (.inl i)))=
      ((seedWire c p b hb hcap i).castAdd (m+g.nodes)).castAdd (Fresh m Kp Ks) := rfl

theorem wires_x (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (i : Fin m) :
    wires g b hb hcap Kp Ks (.inl (.inr (.inr i)))=
      Fin.natAdd (RegisteredScanCountFrame.width g b hb) (i.castAdd (Kp+Ks)) := rfl

theorem wires_copyWork (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (i : Fin Kp) :
    wires g b hb hcap Kp Ks (.inr (.inl i))=
      Fin.natAdd (RegisteredScanCountFrame.width g b hb) (Fin.natAdd m (i.castAdd Ks)) := rfl

theorem wires_clearWork (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (i : Fin Ks) :
    wires g b hb hcap Kp Ks (.inr (.inr i))=
      Fin.natAdd (RegisteredScanCountFrame.width g b hb) (Fin.natAdd m (Fin.natAdd Kp i)) := rfl

private theorem prefix_covered (c p b : ℕ) (hb : 0 < b) (k : Fin p) :
    ∃ j : Fin (p+1), labelWire c p b hb j=
      RegisteredScanLayer.bankWire c p b hb (prefixSlot c p k) := by
  let j : Fin (p+1) := ⟨p-k.val,by have hk:=k.isLt;omega⟩
  have hj : j.val≠0 := by dsimp [j];have hk:=k.isLt;omega
  refine ⟨j,?_⟩
  rw [labelWire_positive c p b hb j hj]
  congr 1
  apply congrArg (prefixSlot c p)
  apply Fin.ext
  dsimp [j]
  have hk:=k.isLt
  omega

/-- Outside the actual H label wires the explicitly zero-work scan frame
is zero. This statement does not constrain any actual approximate output. -/
theorem frame_zero_off_labels (c p b : ℕ) (hb : 0 < b) (u : Reg p) (t : Bool)
    (i : Fin (RegisteredScanLayer.width c p b hb))
    (hi : ∀ j, labelWire c p b hb j≠i) :
    RegisteredScanLayer.frame c p b hb (bank c p (fun _ => false) u)
      (fun _ => false) (fun _ => false) t i=false := by
  revert hi
  refine Fin.addCases (m:=RegisteredScanLayer.coreWidth c p b hb)
    (n:=RegisteredScanLayer.tailWidth c p) (fun a => ?_) (fun a => ?_) i
  · intro hi
    let core : Reg (RegisteredScanLayer.coreWidth c p b hb) :=
      RegisteredFrame.pack (massWidth c p) b hb (fun _ => false) (fun _ => false) (fun _ => false) t
    let tail : Reg (RegisteredScanLayer.tailWidth c p) :=
      booleanDAGInput (bankWidth c p) (RegisteredScanChooser.nodeCount c p) 0
        (bank c p (fun _ => false) u) (fun _ => false)
    change join core tail (a.castAdd (RegisteredScanLayer.tailWidth c p))=false
    rw [join_left]
    change RegisteredFrame.pack (massWidth c p) b hb (fun _ => false)
      (fun _ => false) (fun _ => false) t a=false
    rw [CountTree.Cleanup.registered_frame_only_target]
    have ha : a≠RegisteredFrame.target (massWidth c p) b hb := by
      intro h
      apply hi 0
      change (RegisteredFrame.target (massWidth c p) b hb).castAdd _=a.castAdd _
      rw [h]
    exact if_neg ha
  · intro hi
    change join _ (booleanDAGInput (bankWidth c p) (RegisteredScanChooser.nodeCount c p) 0
      (bank c p (fun _ => false) u) (fun _ => false)) (Fin.natAdd _ a)=false
    rw [join_right]
    revert hi
    refine Fin.addCases (m:=bankWidth c p) (n:=RegisteredScanChooser.nodeCount c p)
      (fun a => ?_) (fun a => ?_) a
    · intro hi
      have ha:=a.isLt
      simp only [booleanDAGInput,Fin.val_castAdd,dif_pos ha]
      change bank c p (fun _ => false) u a=false
      revert hi
      refine Fin.addCases (m:=slots p*c) (n:=p) (fun a => ?_) (fun k => ?_) a
      · intro _
        exact bank_leaf c p (fun _ => false) u a
      · intro hi
        obtain ⟨j,hj⟩:=prefix_covered c p b hb k
        apply False.elim
        apply hi j
        exact hj
    · intro _
      have ha : ¬bankWidth c p+a.val < bankWidth c p := by omega
      simp [booleanDAGInput,ha]

private theorem labels_covered (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (j : Fin (p+1)) :
    ∃ v, wires g b hb hcap Kp Ks v=
      ((labelWire c p b hb j).castAdd (m+g.nodes)).castAdd (Fresh m Kp Ks) := by
  let hJR : J+R=p+1 := (Nat.add_comm J R).trans hcap
  have hf (k : Fin (J+R)) :
      ∃ v, wires g b hb hcap Kp Ks v=
        ((labelWire c p b hb (Fin.cast hJR k)).castAdd (m+g.nodes)).castAdd (Fresh m Kp Ks) := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · exact ⟨.inl (.inl (.inr a)),rfl⟩
    · exact ⟨.inl (.inr (.inl a)),rfl⟩
  exact hf (Fin.cast hJR.symm j)

/-- The complete ideal scan column is in the actual copy/scanner frame
with one fixed all-zero outside background. Every appended input is explicit. -/
theorem extendedPack_state (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (s : Reg m) (q : GrandDAGCounts.Position R J) :
    extendedPack g b hb Kp Ks s
      (fun i => slotBit p (RegisteredScanSourceBank.leafIndex hcap q) i.val)
      (slotBit p (RegisteredScanSourceBank.leafIndex hcap q) p)=
      GrandDAGWord.state (wires g b hb hcap Kp Ks) (fun _ => false) s
        (GrandDAGScan.bits J q.2.val) (GrandDAGScan.bits R q.1.val) (fun _ => false) := by
  funext i
  by_cases hi : ∃ v, wires g b hb hcap Kp Ks v=i
  · obtain ⟨v,rfl⟩:=hi
    rw [GrandDAGWord.state_read]
    rcases v with ((a|j)|(r|x))|(w|z)
    · rw [wires_old,extendedPack,join_left]
      change join _ (booleanDAGInput m g.nodes 0 s (fun _ => false))
        (Fin.natAdd _ (a.castAdd g.nodes))=s a
      rw [join_right]
      simp [booleanDAGInput,a.isLt]
    · rw [wires_rank,extendedPack,join_left]
      change join (RegisteredScanLayer.frame c p b hb _ _ _ _) _
        ((rankWire c p b hb hcap j).castAdd (m+g.nodes))=_
      rw [join_left]
      change _ = GrandDAGScan.bits J q.2.val j
      simpa only [RegisteredScanCountOutput.frameBank_bank] using
        frame_source_rank c p b hb hcap (bank c p (fun _ => false) (fun _ => false))
          (fun _ => false) (fun _ => false) q j
    · rw [wires_seed,extendedPack,join_left]
      change join (RegisteredScanLayer.frame c p b hb _ _ _ _) _
        ((seedWire c p b hb hcap r).castAdd (m+g.nodes))=_
      rw [join_left]
      change _ = GrandDAGScan.bits R q.1.val r
      simpa only [RegisteredScanCountOutput.frameBank_bank] using
        frame_source_seed c p b hb hcap (bank c p (fun _ => false) (fun _ => false))
          (fun _ => false) (fun _ => false) q r
    · rw [wires_x,extendedPack,join_right]
      rfl
    · rw [wires_copyWork,extendedPack,join_right]
      rfl
    · rw [wires_clearWork,extendedPack,join_right]
      rfl
  · change _=Function.extend _ _ (fun _ => false) i
    rw [Function.extend_apply' _ _ _ hi]
    revert hi
    refine Fin.addCases (m:=RegisteredScanCountFrame.width g b hb) (n:=Fresh m Kp Ks)
      (fun a => ?_) (fun a => ?_) i
    · intro hi
      rw [extendedPack,join_left]
      revert hi
      refine Fin.addCases (m:=RegisteredScanLayer.width c p b hb) (n:=m+g.nodes)
        (fun a => ?_) (fun a => ?_) a
      · intro hi
        change join (RegisteredScanLayer.frame c p b hb _ _ _ _) _ (a.castAdd (m+g.nodes))=false
        rw [join_left]
        apply frame_zero_off_labels
        intro j hj
        obtain ⟨v,hv⟩:=labels_covered g b hb hcap Kp Ks j
        apply hi
        refine ⟨v,hv.trans ?_⟩
        rw [hj]
      · intro hi
        change join _ (booleanDAGInput m g.nodes 0 s (fun _ => false)) (Fin.natAdd _ a)=false
        rw [join_right]
        by_cases ha : a.val < m
        · apply False.elim
          apply hi
          refine ⟨.inl (.inl (.inl ⟨a.val,ha⟩)),?_⟩
          rw [wires_old]
          apply Fin.ext
          rfl
        · simp [booleanDAGInput,ha]
    · intro _
      rw [extendedPack,join_right]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCleanupLayout
