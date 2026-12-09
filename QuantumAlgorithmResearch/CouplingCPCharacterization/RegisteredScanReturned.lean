import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanObserved
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSourceRepeat
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Paid output/source SWAP and repeated execution on the same actual
arbitrary-height source register. Actual dirty/failure rows are never reset
by assumption; only the ideal comparison uses the clean input encoding. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
namespace RegisteredScanReturned
open GrandObserved RegisteredScanCleanupLayout RegisteredScanMass
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full
  RegisteredScanPartialCleanup.word GrandDAGScan.block GrandDAGWord.code
variable {m c p R J : ℕ}
private theorem returned_pack (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b)
    (hcap : R+J=p+1) (Kp Ks : ℕ) (a : Reg m) :
    GrandDAGWord.state (wires g b hb hcap Kp Ks) (fun _=>false) a
      (fun _=>false) (fun _=>false) (fun _=>false)=extendedPack g b hb Kp Ks a (fun _=>false) false := by
  have he := extendedPack_state g b hb hcap Kp Ks a
    ((0 : Fin (2^R)),(0 : Fin (2^J)))
  have hz : (RegisteredScanSourceBank.leafIndex hcap ((0 : Fin (2^R)),(0 : Fin (2^J)))).val=0 := by
    rw [RegisteredScanSourceBank.leafIndex_value]
    simp
  have hbits (q : ℕ) : bits q 0=(fun _ => false) := by
    funext i
    exact Nat.zero_testBit i.val
  simp only [Fin.val_zero,hbits] at he
  simpa only [RegisteredScanMass.slotBit,hz,Nat.zero_testBit] using he.symm
theorem swap_returns_input (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b)
    (hcap : R+J=p+1) (image : GrandDAGBlock (m+R) (Fin m))
    (pre : Preimage m R J) (n : ℕ) :
    relabelGate (bitVecEquiv _) (finiteCodeWordMatrix _
      (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes))) *
      outputEmbedding (n:=n) (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _=>false)=
      RegisteredScanObserved.inputFrame g image pre b hb n := by
  rw [RegisteredScanObserved.inputFrame_eq_address]
  ext v a
  have h:=congrFun (GrandReturned.swapWord_basis (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _=>false)
    (fun _=>false) (bits m a.val) (fun _=>false) (fun _=>false)) ((bitVecEquiv _).symm v)
  rw [returned_pack g b hb hcap] at h
  change (∑ z : Fin (2^(Width g b hb pre.nodes (block image pre).nodes)),
    (finiteCodeWordMatrix _ (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes)))
      ((bitVecEquiv _).symm v) ((bitVecEquiv _).symm z) *
        (if z=bitVecEquiv _ (cleanBasis (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _=>false) a) then (1:ℂ) else 0)) = _
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Equiv.symm_apply_apply,cleanBasis,ApplyGate,mulVec_ket_apply,Qatlib.Foundations.PureStateMath.Ket,address,Equiv.symm_apply_eq] using h

section Actual
variable (g : GrandDAGBlock m (Fin (slots p*c))) (image : GrandDAGBlock (m+R) (Fin m))
  (pre : Preimage m R J) (b : ℕ) (hb : 0<b) (hcap : R+J=p+1)
local notation "e" => wires g b hb hcap (GrandDAGBlock.nodes pre) (GrandDAGBlock.nodes (block image pre))
local notation "N" => Width g b hb (GrandDAGBlock.nodes pre) (GrandDAGBlock.nodes (block image pre))
local notation "sw" => GrandReturned.swapWord e
local notation "ws" => GrandObserved.seedWires e
noncomputable def repeatedProgram : ℕ → ObservedCircuit (Reg N)
  | 0 => .halt false
  | j+1 => labelPrepend (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (labelErase ws (labelPrepend sw (repeatedProgram j)))
theorem repeatedProgram_wellFormed (j : ℕ) :
    observedWellFormed (repeatedProgram g image pre b hb hcap j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    exact labelPrepend_wellFormed _ _ (RegisteredScanPartialCleanup.resources g image pre b hb hcap).1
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
    (postChannel g image pre b hb hcap).map.comp (RegisteredScanObserved.channel g image pre b hb hcap).map := by
  apply LinearMap.ext
  intro A
  change labelQuantumMap (repeatedProgram g image pre b hb hcap 1) A=_
  simp only [repeatedProgram,labelQuantumMap_prepend,labelQuantumMap_erase,labelQuantumMap_halt,
    postChannel_map,LinearMap.comp_apply,conjBranch_apply,RegisteredScanObserved.channel_map,RegisteredScanObserved.program]
private theorem post_encoding (n q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let E:=outputEmbedding (n:=n) e (fun _=>false) ⊗ₖ (1:Operator q)
    let I:=RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1:Operator q)
    tensorLeft (postChannel g image pre b hb hcap).map (E*X*E.conjTranspose)=I*X*I.conjTranspose := by
  dsimp only
  rw [postChannel_map,tensorLeft_conjBranch]
  change (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N sw) ⊗ₖ (1:Operator q))*_*_= _
  have he:=swap_returns_input g b hb hcap image pre n
  have hk : (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N sw) ⊗ₖ (1:Operator q))*
      (outputEmbedding (n:=n) e (fun _=>false) ⊗ₖ (1:Operator q))=
      RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1:Operator q) := by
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
      t.queries=0 ∧ t.gates≤j*((RegisteredScanPartialCleanup.word g image pre b hb hcap).length+R+3*m) ∧ t.measurements≤j*R := by
  induction j with
  | zero => intro ψ t ht; simp only [repeatedProgram,observedTraces,List.mem_singleton] at ht; subst t; simp
  | succ j ih =>
    have hp : ∀ ψ t, t∈observedTraces 1 (labelPrepend sw (repeatedProgram g image pre b hb hcap j)) ψ →
        t.queries=0 ∧ t.gates≤j*((RegisteredScanPartialCleanup.word g image pre b hb hcap).length+R+3*m)+3*m ∧ t.measurements≤j*R := by
      intro ψ t ht
      rw [labelPrepend_traces] at ht
      obtain ⟨s,hs,rfl⟩:=List.mem_map.mp ht
      obtain ⟨hq,hg,hh⟩:=ih _ _ hs
      exact ⟨hq,by simpa only [GrandReturned.swapWord_length (wires g b hb hcap pre.nodes (block image pre).nodes)] using Nat.add_le_add_right hg (3*m),hh⟩
    intro ψ t ht
    obtain ⟨hq,hg,hh⟩:=labelPrependErase_continue_paths (RegisteredScanPartialCleanup.word g image pre b hb hcap) ws _ _ _ hp ψ t ht
    simp only [GrandObserved.seedWires,List.length_map,List.length_finRange] at hg hh
    exact ⟨hq,by nlinarith,by nlinarith⟩
/-- Every actual path pays for the same source word, all seed resets and
all three-CX SWAPs at every repetition. -/
theorem repeatedProgram_gate_bound (j : ℕ) :
    ∀ ψ t, t∈observedTraces 1 (repeatedProgram g image pre b hb hcap j) ψ →
      t.queries=0 ∧ t.gates≤j*(2*(30*g.nodes+slots p*c)+
        (p+1)*RegisteredScanDepth.stageGateBound c p b+2*p+
        (30*(pre.nodes+(block image pre).nodes)+2*m+J)+R+3*m) ∧
      t.measurements≤j*R := by
  intro ψ t ht
  obtain ⟨hq,hg,hm⟩ := repeatedProgram_resources g image pre b hb hcap j ψ t ht
  have hbnd := RegisteredScanPartialCleanup.gate_bound g image pre b hb hcap
  rw [(finiteCodeCircuit_counts _ _).2] at hbnd
  exact ⟨hq,hg.trans (Nat.mul_le_mul_left j
    (Nat.add_le_add_right (Nat.add_le_add_right hbnd R) (3*m))),hm⟩
end Actual
section Source
variable {n κ B : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (P : WeightedGrandSlots G (2^J))
variable (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (k : ℕ) (hB : 0<B) (hcap : R+J=p+1)
local notation "g" => RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
attribute [local irreducible] RegisteredScanSourceBank.leafArray RegisteredScanCountWord.word
  repeatedProgram RegisteredScanObserved.program
private theorem single_raw_reference (π : StationaryLaw S) (hMatch : MatchesLookup G P.lookup image pre)
    (hp : ∀ r : Fin κ, 0<((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probability r).2) (hd : ∀ x a : Fin n, 0<((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0≤C) (hep : 0≤ep) (her : 0≤er)
    (hC : ∀ x a, π.prob x/π.prob a≤C)
    (hpe : ∀ r : Fin κ, |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probabilityValue r-G.probability r|≤ep)
    (hre : ∀ x a : Fin n, |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratioValue x a-π.prob x/π.prob a|≤er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))<1)
    (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let I:=RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1:Operator q)
    Matrix.traceNorm
      (tensorLeft (repeatedChannel g image pre b hb hcap 1).map (I*X*I.conjTranspose)-
        I*tensorLeft (weightedMap S π) X*I.conjTranspose)/2≤
      (12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))*
        Matrix.traceNorm X := by
  dsimp only
  let I:=RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1:Operator q)
  let E:=outputEmbedding (n:=n) (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _=>false) ⊗ₖ (1:Operator q)
  have ho:=RegisteredScanObserved.original_raw_reference G π P image pre hMatch prob ratio k hB hcap hp hd
    C ep er hC0 hep her hC hpe hre hsmall b hb hb2 q X
  change Matrix.traceNorm (tensorLeft (RegisteredScanObserved.channel g image pre b hb hcap).map (I*X*I.conjTranspose)-
    E*tensorLeft (weightedMap S π) X*E.conjTranspose)/2≤_ at ho
  have hc:=Qatlib.Concepts.RawChannelWord.CptpWordBound.channel_raw_contraction (postChannel g image pre b hb hcap) q
    (tensorLeft (RegisteredScanObserved.channel g image pre b hb hcap).map (I*X*I.conjTranspose)-
      E*tensorLeft (weightedMap S π) X*E.conjTranspose)
  rw [tensorLeft_sub,post_encoding] at hc
  rw [single_map,tensorLeft_comp]
  linarith

/-- Same physical workspace at every step, all actual dirty/failure rows, and
arbitrary complex reference input. Only ideal anchors use the clean encoding. -/
theorem original_raw_reference (π : StationaryLaw S) (hMatch : MatchesLookup G P.lookup image pre)
    (hp : ∀ r : Fin κ, 0<((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probability r).2) (hd : ∀ x a : Fin n, 0<((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0≤C) (hep : 0≤ep) (her : 0≤er)
    (hC : ∀ x a, π.prob x/π.prob a≤C)
    (hpe : ∀ r : Fin κ, |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probabilityValue r-G.probability r|≤ep)
    (hre : ∀ x a : Fin n, |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratioValue x a-π.prob x/π.prob a|≤er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))<1)
    (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (j q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let I:=RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1:Operator q)
    Matrix.traceNorm
      (tensorLeft (repeatedChannel g image pre b hb hcap j).map (I*X*I.conjTranspose)-
        I*((fun Y=>tensorLeft (weightedMap S π) Y)^[j]) X*I.conjTranspose)/2≤
      (j:ℝ)*(12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))*
        Matrix.traceNorm X := by
  dsimp only
  let I:=RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1:Operator q)
  let Enc := fun Y : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ => I*Y*I.conjTranspose
  let W : QuantumChannel n n := ⟨weightedMap S π,(grand_channel_endpoint G π).2.2.1,
    (grand_channel_endpoint G π).2.2.2⟩
  let F:=fun Y : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ=>tensorLeft W.map Y
  let δ:=12*((p+1:ℕ):ℝ)/((2^b:ℕ):ℝ)+Real.sqrt (2*((κ*2^J:ℕ):ℝ)*(C*ep+er+ep*er+1/((2^k:ℕ):ℝ)))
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
end RegisteredScanReturned
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
