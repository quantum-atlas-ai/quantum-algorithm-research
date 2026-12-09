import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSourceObserved
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSource.DenseHistoryOracleWord
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate
/-! Actual paid old/x-bank SWAP after the measured seed reset, followed by
repeated use of the same physical register. The original primitive source
assumptions give arbitrary raw/reference half-trace error j*delta. Every failure
row is retained; exact cleanup of actual work is neither assumed nor claimed.
Four encoded slots only. General depth and total generation cost remain open. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
namespace GrandReturned
variable {m J R Kp Ks L : ℕ}
def oldWire (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) (i : Fin m) : Fin L :=
  e (.inl (.inl (.inl i)))
def newWire (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) (i : Fin m) : Fin L :=
  e (.inl (.inr (.inr i)))
private theorem old_new_ne (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) (i j : Fin m) :
    oldWire e i ≠ newWire e j := by
  intro h
  have h' := e.injective h
  cases h'
def swapPair (a x : Fin L) : List FiniteGateCode :=
  [.cx a.val x.val] ++ [.cx x.val a.val] ++ [.cx a.val x.val]
private theorem swapPair_basis (a x : Fin L) (hax : a ≠ x) (z : Reg L) :
    ApplyGate (finiteCodeWordMatrix L (swapPair a x)) (Qatlib.Foundations.PureStateMath.Ket z)=Qatlib.Foundations.PureStateMath.Ket (z ∘ Equiv.swap a x) := by
  rw [swapPair,finiteWordMatrix_append,finiteWordMatrix_append,applyGate_mul,applyGate_mul,
    Dyadic.nativeCX_action a x hax,Dyadic.nativeCX_action x a hax.symm,Dyadic.nativeCX_action a x hax]
  congr 1
  funext w
  by_cases hwa : w=a
  · subst w
    simp only [Function.comp_apply,Equiv.swap_apply_left,Function.update_of_ne hax,
      Function.update_self]
    cases z a <;> cases z x <;> rfl
  · by_cases hwx : w=x
    · subst w
      simp [Function.comp_apply,Function.update_of_ne hax.symm,Function.update_of_ne hax,
        Bool.xor_left_comm]
    · simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hwa hwx,hwa,hwx]
private theorem swapPair_state (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) (bg : Reg L)
    (a x : Reg m) (j : Reg J) (r : Reg R) (i : Fin m) :
    GrandDAGWord.state e bg a j r x ∘ Equiv.swap (oldWire e i) (newWire e i)=
      GrandDAGWord.state e bg (Function.update a i (x i)) j r (Function.update x i (a i)) := by
  funext w
  by_cases he : ∃ v, e v=w
  · obtain ⟨v,rfl⟩:=he
    unfold oldWire newWire
    rw [Function.comp_apply,Equiv.swap_apply_def]
    simp only [e.injective.eq_iff]
    rcases v with ((a'|j')|(r'|x'))|(p|s)
    all_goals simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,
      GrandDAGWord.state_read,GrandDAGWord.values,Sum.elim_inl,Sum.elim_inr,Function.update_apply]
    all_goals first | rfl | (split <;> simp_all only [GrandDAGWord.state_read,GrandDAGWord.values,Sum.elim_inl,Sum.elim_inr,eq_comm])
  · have ha : w ≠ oldWire e i := fun h => he ⟨_,h.symm⟩
    have hx : w ≠ newWire e i := fun h => he ⟨_,h.symm⟩
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ha hx]
    simp only [GrandDAGWord.state,Function.extend_apply' _ _ _ he]
def swapList (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) (is : List (Fin m)) : List FiniteGateCode :=
  is.flatMap (fun i => swapPair (oldWire e i) (newWire e i))
private theorem swapList_basis (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) (bg : Reg L)
    (is : List (Fin m)) (hd : is.Nodup) (a x : Reg m) (j : Reg J) (r : Reg R) :
    ApplyGate (finiteCodeWordMatrix L (swapList e is)) (Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg a j r x))=
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (fun i => if i ∈ is then x i else a i) j r
        (fun i => if i ∈ is then a i else x i)) := by
  induction is generalizing a x with
  | nil => simp [swapList,show finiteCodeWordMatrix L []=1 from rfl,ApplyGate]
  | cons i is ih =>
    rw [swapList,List.flatMap_cons,finiteWordMatrix_append,applyGate_mul,
      swapPair_basis _ _ (old_new_ne e i i),swapPair_state]
    change ApplyGate (finiteCodeWordMatrix L (swapList e is)) _=_
    rw [ih hd.tail]
    congr 2
    · funext w
      by_cases hw : w=i
      · subst w; simp [hd.notMem]
      · simp [hw]
    · funext w
      by_cases hw : w=i
      · subst w; simp [hd.notMem]
      · simp [hw]
def swapWord (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) : List FiniteGateCode :=
  swapList e (List.finRange m)
theorem swapWord_basis (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) (bg : Reg L)
    (a x : Reg m) (j : Reg J) (r : Reg R) :
    ApplyGate (finiteCodeWordMatrix L (swapWord e)) (Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg a j r x))=
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg x j r a) := by
  simpa only [swapWord,List.mem_finRange,if_true] using
    swapList_basis e bg (List.finRange m) (List.nodup_finRange m) a x j r
theorem swapWord_length (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) : (swapWord e).length=3*m := by
  simp [swapWord,swapList,swapPair,List.length_flatMap,List.sum_replicate,Nat.mul_comm]
theorem swapWord_legal (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) : finiteWordLegal L (swapWord e)=true := by
  unfold finiteWordLegal swapWord swapList
  rw [List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i _
  have hv : (oldWire e i).val ≠ (newWire e i).val := fun h => old_new_ne e i i (Fin.ext h)
  simp [swapPair,finiteCodeLegal,(oldWire e i).isLt,(newWire e i).isLt,hv,hv.symm]
end GrandReturned
namespace CountTree.Returned
open GrandObserved CountTree.Cleanup
variable {m c R J : ℕ}
private theorem inputFrame_eq (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b)
    (Kp Ks n : ℕ) :
    Observed.inputFrame g b hb Kp Ks n =
      address (fun a : Fin n => bitVecEquiv (Width g b hb Kp Ks)
        (extendedPack g b hb Kp Ks (bits m a.val) false false)) := by
  ext v a
  change (∑ z : Reg (Width g b hb Kp Ks),
    (if v=bitVecEquiv _ z then (1:ℂ) else 0) *
      ∑ t : Reg (CountTree.width g b hb),
        (if z=(regAppendEquiv _ _).symm (t,fun _=>false) then (1:ℂ) else 0) *
          ∑ u : Reg m, (if t=pack g b hb u (fun _=>false) false false then (1:ℂ) else 0) *
            (if u=bits m a.val then (1:ℂ) else 0)) = _
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl
private theorem returned_pack (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b)
    (hcap : 2^R*2^J=4) (Kp Ks : ℕ) (a : Reg m) :
    GrandDAGWord.state (wires g b hb hcap Kp Ks) (fun _=>false) a
      (fun _=>false) (fun _=>false) (fun _=>false)=extendedPack g b hb Kp Ks a false false := by
  apply pack_state g b hb hcap Kp Ks a (fun _=>false) (fun _=>false) false false
  intro i
  change ((regAppendEquiv J R).symm ((fun _=>false),(fun _=>false))) _ = _
  have hz : (regAppendEquiv J R).symm ((fun _=>false),(fun _=>false))=(fun _=>false) := by
    funext j
    refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · exact congrFun (congrArg Prod.fst ((regAppendEquiv J R).apply_symm_apply
        ((fun _=>false),(fun _=>false)))) j
    · exact congrFun (congrArg Prod.snd ((regAppendEquiv J R).apply_symm_apply
        ((fun _=>false),(fun _=>false)))) j
  rw [hz]
  split <;> rfl
theorem swap_returns_input (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b)
    (hcap : 2^R*2^J=4) (Kp Ks n : ℕ) :
    relabelGate (bitVecEquiv _) (finiteCodeWordMatrix _
      (GrandReturned.swapWord (wires g b hb hcap Kp Ks))) *
      outputEmbedding (n:=n) (wires g b hb hcap Kp Ks) (fun _=>false)=
      Observed.inputFrame g b hb Kp Ks n := by
  rw [inputFrame_eq]
  ext v a
  have h:=congrFun (GrandReturned.swapWord_basis (wires g b hb hcap Kp Ks) (fun _=>false)
    (fun _=>false) (bits m a.val) (fun _=>false) (fun _=>false)) ((bitVecEquiv _).symm v)
  rw [returned_pack g b hb hcap] at h
  change (∑ z : Fin (2^(Width g b hb Kp Ks)),
    (finiteCodeWordMatrix _ (GrandReturned.swapWord (wires g b hb hcap Kp Ks)))
      ((bitVecEquiv _).symm v) ((bitVecEquiv _).symm z) *
        (if z=bitVecEquiv _ (cleanBasis (wires g b hb hcap Kp Ks) (fun _=>false) a) then (1:ℂ) else 0)) = _
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Equiv.symm_apply_apply,cleanBasis,ApplyGate,mulVec_ket_apply,Qatlib.Foundations.PureStateMath.Ket,address,Equiv.symm_apply_eq] using h

section Actual
variable (g : GrandDAGBlock m (Fin (4*c))) (image : GrandDAGBlock (m+R) (Fin m))
  (pre : Preimage m R J) (b : ℕ) (hb : 0<b) (hcap : 2^R*2^J=4)
local notation "e" => wires g b hb hcap (GrandDAGBlock.nodes pre) (GrandDAGBlock.nodes (block image pre))
local notation "N" => Width g b hb (GrandDAGBlock.nodes pre) (GrandDAGBlock.nodes (block image pre))
local notation "sw" => GrandReturned.swapWord e
local notation "ws" => GrandObserved.seedWires e
noncomputable def repeatedProgram : ℕ → ObservedCircuit (Reg N)
  | 0 => .halt false
  | j+1 => labelPrepend (fullWord g image pre b hb hcap)
      (labelErase ws (labelPrepend sw (repeatedProgram j)))
theorem repeatedProgram_wellFormed (j : ℕ) :
    observedWellFormed (repeatedProgram g image pre b hb hcap j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    exact labelPrepend_wellFormed _ _ (full_resources g image pre b hb hcap).1
      (labelErase_wellFormed _ _ (labelPrepend_wellFormed _ _ (GrandReturned.swapWord_legal e) ih))
noncomputable def repeatedChannel (j : ℕ) : QuantumChannel (2^N) (2^N) :=
  ContextualSource.leafChannel (relabelObserved (bitVecEquiv _) (repeatedProgram g image pre b hb hcap j))
    (relabelObserved_wellFormed _ _ (repeatedProgram_wellFormed g image pre b hb hcap j))
@[simp] theorem repeatedChannel_zero (A : Operator (2^N)) :
    (repeatedChannel g image pre b hb hcap 0).map A=A := labelQuantumMap_halt false A
theorem repeatedChannel_succ (j : ℕ) (A : Operator (2^N)) :
    (repeatedChannel g image pre b hb hcap (j+1)).map A=
      (repeatedChannel g image pre b hb hcap j).map
        ((repeatedChannel g image pre b hb hcap 1).map A) := by
  change labelQuantumMap (repeatedProgram g image pre b hb hcap (j+1)) A=
    labelQuantumMap (repeatedProgram g image pre b hb hcap j)
      (labelQuantumMap (repeatedProgram g image pre b hb hcap 1) A)
  simp only [repeatedProgram,labelQuantumMap_prepend,labelQuantumMap_erase,labelQuantumMap_halt]
private noncomputable def postChannel : QuantumChannel (2^N) (2^N) :=
  ContextualSource.leafChannel (relabelObserved (bitVecEquiv N) (labelPrepend sw (.halt false)))
    (relabelObserved_wellFormed _ _ (labelPrepend_wellFormed sw _ (GrandReturned.swapWord_legal e) True.intro))
private theorem postChannel_map : (postChannel g image pre b hb hcap).map=
    Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N sw)) := by
  apply LinearMap.ext
  intro A
  exact (labelQuantumMap_prepend sw (.halt false) A).trans (labelQuantumMap_halt false _)
private theorem single_map : (repeatedChannel g image pre b hb hcap 1).map=
    (postChannel g image pre b hb hcap).map.comp (Observed.channel g image pre b hb hcap).map := by
  apply LinearMap.ext
  intro A
  change labelQuantumMap (repeatedProgram g image pre b hb hcap 1) A=_
  simp only [repeatedProgram,labelQuantumMap_prepend,labelQuantumMap_erase,labelQuantumMap_halt,
    postChannel_map,LinearMap.comp_apply,conjBranch_apply,Observed.channel_map,Observed.program]
private theorem post_encoding (n q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let E:=outputEmbedding (n:=n) e (fun _=>false) ⊗ₖ (1:Operator q)
    let I:=Observed.inputFrame g b hb pre.nodes (block image pre).nodes n ⊗ₖ (1:Operator q)
    tensorLeft (postChannel g image pre b hb hcap).map (E*X*E.conjTranspose)=I*X*I.conjTranspose := by
  dsimp only
  rw [postChannel_map,tensorLeft_conjBranch]
  change (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N sw) ⊗ₖ (1:Operator q))*_*_= _
  have he:=swap_returns_input g b hb hcap pre.nodes (block image pre).nodes n
  have hk : (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N sw) ⊗ₖ (1:Operator q))*
      (outputEmbedding (n:=n) e (fun _=>false) ⊗ₖ (1:Operator q))=
      Observed.inputFrame g b hb pre.nodes (block image pre).nodes n ⊗ₖ (1:Operator q) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    exact congrArg (fun M => M ⊗ₖ (1:Operator q)) he
  calc
    _ = ((relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N sw) ⊗ₖ (1:Operator q))*
        (outputEmbedding (n:=n) e (fun _=>false) ⊗ₖ (1:Operator q)))*X*
        ((relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N sw) ⊗ₖ (1:Operator q))*
        (outputEmbedding (n:=n) e (fun _=>false) ⊗ₖ (1:Operator q))).conjTranspose := by
      simp only [TensorGate,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hk]
theorem repeatedProgram_resources (j : ℕ) :
    ∀ ψ t, t∈observedTraces 1 (repeatedProgram g image pre b hb hcap j) ψ →
      t.queries=0 ∧ t.gates≤j*((fullWord g image pre b hb hcap).length+R+3*m) ∧ t.measurements≤j*R := by
  induction j with
  | zero => intro ψ t ht; simp only [repeatedProgram,observedTraces,List.mem_singleton] at ht; subst t; simp
  | succ j ih =>
    have hp : ∀ ψ t, t∈observedTraces 1 (labelPrepend sw (repeatedProgram g image pre b hb hcap j)) ψ →
        t.queries=0 ∧ t.gates≤j*((fullWord g image pre b hb hcap).length+R+3*m)+3*m ∧ t.measurements≤j*R := by
      intro ψ t ht
      rw [labelPrepend_traces] at ht
      obtain ⟨s,hs,rfl⟩:=List.mem_map.mp ht
      obtain ⟨hq,hg,hh⟩:=ih _ _ hs
      exact ⟨hq,by simpa only [GrandReturned.swapWord_length] using Nat.add_le_add_right hg (3*m),hh⟩
    intro ψ t ht
    obtain ⟨hq,hg,hh⟩:=labelPrependErase_continue_paths (fullWord g image pre b hb hcap) ws _ _ _ hp ψ t ht
    simp only [GrandObserved.seedWires,List.length_map,List.length_finRange] at hg hh
    exact ⟨hq,by nlinarith,by nlinarith⟩
end Actual
section Source
variable {n κ B : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (k : ℕ) (hB : 0<B) (hcap : 2^R*2^J=4)
local notation "g" => Source.fourArray κ pre prob ratio k hB hcap
local notation "D" => GrandDAGCounts.fields n κ prob ratio
attribute [local irreducible] Source.fourArray fullWord CountTree.word GrandDAGScan.block GrandDAGWord.code
  repeatedProgram Observed.program
private theorem single_raw_reference (π : StationaryLaw S) (hMatch : Matches G P image pre)
    (hp : ∀ r, 0<((D).probability r).2) (hd : ∀ x a, 0<((D).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0≤C) (hep : 0≤ep) (her : 0≤er)
    (hC : ∀ x a, π.prob x/π.prob a≤C)
    (hpe : ∀ r, |(D).probabilityValue r-G.probability r|≤ep)
    (hre : ∀ x a, |(D).ratioValue x a-π.prob x/π.prob a|≤er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))<1)
    (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let I:=Observed.inputFrame g b hb pre.nodes (block image pre).nodes n ⊗ₖ (1:Operator q)
    Matrix.traceNorm
      (tensorLeft (repeatedChannel g image pre b hb hcap 1).map (I*X*I.conjTranspose)-
        I*tensorLeft (weightedMap S π) X*I.conjTranspose)/2≤
      (24/((2^b : ℕ) : ℝ)+Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))*
        Matrix.traceNorm X := by
  dsimp only
  let I:=Observed.inputFrame g b hb pre.nodes (block image pre).nodes n ⊗ₖ (1:Operator q)
  let E:=outputEmbedding (n:=n) (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _=>false) ⊗ₖ (1:Operator q)
  have ho:=Observed.original_raw_reference G P image pre prob ratio k hB hcap π hMatch hp hd
    C ep er hC0 hep her hC hpe hre hsmall b hb hb2 q X
  change Matrix.traceNorm (tensorLeft (Observed.channel g image pre b hb hcap).map (I*X*I.conjTranspose)-
    E*tensorLeft (weightedMap S π) X*E.conjTranspose)/2≤_ at ho
  have hc:=Qatlib.Concepts.RawChannelWord.CptpWordBound.channel_raw_contraction (postChannel g image pre b hb hcap) q
    (tensorLeft (Observed.channel g image pre b hb hcap).map (I*X*I.conjTranspose)-
      E*tensorLeft (weightedMap S π) X*E.conjTranspose)
  rw [tensorLeft_sub,post_encoding] at hc
  rw [single_map,tensorLeft_comp]
  linarith

/-- Same physical workspace at every step, all actual dirty/failure rows, and
arbitrary complex reference input. Only ideal anchors use the clean encoding. -/
theorem original_raw_reference (π : StationaryLaw S) (hMatch : Matches G P image pre)
    (hp : ∀ r, 0<((D).probability r).2) (hd : ∀ x a, 0<((D).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0≤C) (hep : 0≤ep) (her : 0≤er)
    (hC : ∀ x a, π.prob x/π.prob a≤C)
    (hpe : ∀ r, |(D).probabilityValue r-G.probability r|≤ep)
    (hre : ∀ x a, |(D).ratioValue x a-π.prob x/π.prob a|≤er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))<1)
    (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (j q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let I:=Observed.inputFrame g b hb pre.nodes (block image pre).nodes n ⊗ₖ (1:Operator q)
    Matrix.traceNorm
      (tensorLeft (repeatedChannel g image pre b hb hcap j).map (I*X*I.conjTranspose)-
        I*((fun Y=>tensorLeft (weightedMap S π) Y)^[j]) X*I.conjTranspose)/2≤
      (j:ℝ)*(24/((2^b : ℕ) : ℝ)+Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))*
        Matrix.traceNorm X := by
  dsimp only
  let I:=Observed.inputFrame g b hb pre.nodes (block image pre).nodes n ⊗ₖ (1:Operator q)
  let Enc := fun Y : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ => I*Y*I.conjTranspose
  let W : QuantumChannel n n := ⟨weightedMap S π,(grand_channel_endpoint G π).2.2.1,
    (grand_channel_endpoint G π).2.2.2⟩
  let F:=fun Y : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ=>tensorLeft W.map Y
  let δ:=24/((2^b:ℕ):ℝ)+Real.sqrt (2*((κ*2^J:ℕ):ℝ)*(C*ep+er+ep*er+1/((2^k:ℕ):ℝ)))
  have hδ : 0≤δ := by dsimp only [δ]; positivity
  have hs (Y : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
      Matrix.traceNorm (tensorLeft (repeatedChannel g image pre b hb hcap 1).map (Enc Y)-Enc (F Y))/2≤δ*Matrix.traceNorm Y :=
    single_raw_reference G P image pre prob ratio k hB hcap π hMatch hp hd C ep er hC0 hep her
      hC hpe hre hsmall b hb hb2 q Y
  change Matrix.traceNorm (tensorLeft (repeatedChannel g image pre b hb hcap j).map (Enc X)-Enc ((F^[j]) X))/2≤
    (j:ℝ)*δ*Matrix.traceNorm X
  induction j generalizing X with
  | zero =>
    have hz : (repeatedChannel g image pre b hb hcap 0).map=LinearMap.id := LinearMap.ext (repeatedChannel_zero g image pre b hb hcap)
    simp only [hz,tensorLeft_id,Function.iterate_zero,id_eq,sub_self,Matrix.traceNorm_zero,Nat.cast_zero,zero_mul,zero_div,le_refl]
  | succ j ih =>
    let A:=tensorLeft (repeatedChannel g image pre b hb hcap 1).map (Enc X)-Enc (F X)
    have hc:=Qatlib.Concepts.RawChannelWord.CptpWordBound.channel_raw_contraction (repeatedChannel g image pre b hb hcap j) q A
    have hi:=ih (F X)
    have hn:=Qatlib.Concepts.RawChannelWord.CptpWordBound.channel_raw_contraction W q X
    have hm : (repeatedChannel g image pre b hb hcap (j+1)).map=
        (repeatedChannel g image pre b hb hcap j).map.comp (repeatedChannel g image pre b hb hcap 1).map :=
      LinearMap.ext (repeatedChannel_succ g image pre b hb hcap j)
    have he : tensorLeft (repeatedChannel g image pre b hb hcap (j+1)).map (Enc X)-Enc ((F^[j+1]) X)=
        tensorLeft (repeatedChannel g image pre b hb hcap j).map A+
          (tensorLeft (repeatedChannel g image pre b hb hcap j).map (Enc (F X))-Enc ((F^[j]) (F X))) := by
      rw [hm,tensorLeft_comp,Function.iterate_succ_apply]
      dsimp only [A]
      rw [tensorLeft_sub,sub_add_sub_cancel]
    rw [he]
    have ht:=Matrix.traceNorm_add_le
      (tensorLeft (repeatedChannel g image pre b hb hcap j).map A)
      (tensorLeft (repeatedChannel g image pre b hb hcap j).map (Enc (F X))-Enc ((F^[j]) (F X)))
    have hib : Matrix.traceNorm
        (tensorLeft (repeatedChannel g image pre b hb hcap j).map (Enc (F X))-Enc ((F^[j]) (F X)))/2≤
        (j:ℝ)*δ*Matrix.traceNorm X := hi.trans (mul_le_mul_of_nonneg_left hn (mul_nonneg (Nat.cast_nonneg j) hδ))
    have hsb:=hs X
    change Matrix.traceNorm A/2≤δ*Matrix.traceNorm X at hsb
    push_cast
    nlinarith
end Source
end CountTree.Returned
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
