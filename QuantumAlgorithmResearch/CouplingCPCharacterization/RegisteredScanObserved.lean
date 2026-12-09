import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanWeightedCleanup
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSourceObserved
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The actual arbitrary-height count/scan/copy/scanner word followed by
measurement and paid conditional reset of every seed wire. All histories and
all physical failure rows are retained. The target is the original source map
in clean physical x coordinates, with no executed decoder or output-cleanup
certificate. Classical access/generation fees remain separate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanObserved
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
attribute [local irreducible] RegisteredScanChooser.choose
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

variable {m c p R J : ℕ}

noncomputable def inputFrame (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (n : ℕ) :
    Matrix (Fin (2^(Width g b hb pre.nodes (block image pre).nodes))) (Fin n) ℂ :=
  rowMap _*(RegisteredScanPartialCleanup.inputColumns g image pre b hb*CountTree.stateColumns m n)

private theorem address_ket {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}
    (f : A → Fin N) (a : A) : address f *ᵥ Qatlib.Foundations.PureStateMath.Ket a=Qatlib.Foundations.PureStateMath.Ket (f a) := by
  funext y
  simp [address,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- The actual initialized source encoding, including all explicitly appended
zero wires. This is a column identity, not an operation resetting an output. -/
theorem inputFrame_basis (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (n : ℕ) (a : Fin n) :
    inputFrame g image pre b hb n *ᵥ Qatlib.Foundations.PureStateMath.Ket a=
      Qatlib.Foundations.PureStateMath.Ket (bitVecEquiv _ (extendedPack g b hb pre.nodes (block image pre).nodes
        (bits m a.val) (fun _ => false) false)) := by
  funext v
  simp only [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change (∑ z : Reg (Width g b hb pre.nodes (block image pre).nodes),
    (if v=bitVecEquiv _ z then (1 : ℂ) else 0)*
      ∑ u : Reg m,
        (∑ t : Reg (RegisteredScanCountFrame.width g b hb),
          (if z=(regAppendEquiv _ _).symm (t,fun _ => false) then (1 : ℂ) else 0)*
            (if t=RegisteredScanCountFrame.pack g b hb u (fun _ => false)
              (fun _ => false) (fun _ => false) (fun _ => false) false then (1 : ℂ) else 0))*
          (if u=bits m a.val then (1 : ℂ) else 0))=_
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl


theorem inputFrame_eq_address (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (n : ℕ) :
    inputFrame g image pre b hb n=
      address (fun a : Fin n => bitVecEquiv _
        (extendedPack g b hb pre.nodes (block image pre).nodes
          (bits m a.val) (fun _ => false) false)) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro a
  rw [inputFrame_basis,address_ket]

private theorem extendedPack_injective (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (Kp Ks : ℕ) :
    Function.Injective (fun s : Reg m => extendedPack g b hb Kp Ks s (fun _ => false) false) := by
  intro s t h
  have h0 := congrArg (fun v : Reg (Width g b hb Kp Ks) =>
    ((regAppendEquiv (RegisteredScanCountFrame.width g b hb) (Fresh m Kp Ks)) v).1) h
  change ((regAppendEquiv _ _)
    ((regAppendEquiv _ _).symm (_, (fun _ => false)))).1=
    ((regAppendEquiv _ _)
    ((regAppendEquiv _ _).symm (_, (fun _ => false)))).1 at h0
  simp only [Equiv.apply_symm_apply] at h0
  have h1 := congrArg (fun v : Reg (RegisteredScanCountFrame.width g b hb) =>
    ((regAppendEquiv (RegisteredScanLayer.width c p b hb) (m+g.nodes)) v).2) h0
  change ((regAppendEquiv _ _)
    ((regAppendEquiv _ _).symm (_,booleanDAGInput m g.nodes 0 s (fun _ => false)))).2=
    ((regAppendEquiv _ _)
    ((regAppendEquiv _ _).symm (_,booleanDAGInput m g.nodes 0 t (fun _ => false)))).2 at h1
  simp only [Equiv.apply_symm_apply] at h1
  funext i
  have hi := congrFun h1 (i.castAdd g.nodes)
  simpa only [booleanDAGInput,Fin.val_castAdd,dif_pos i.isLt] using hi

theorem inputFrame_gram (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (n : ℕ) (hN : n ≤ 2^m) :
    (inputFrame g image pre b hb n).conjTranspose*inputFrame g image pre b hb n=1 := by
  have hf : Function.Injective (fun a : Fin n => bitVecEquiv _
      (extendedPack g b hb pre.nodes (block image pre).nodes
        (bits m a.val) (fun _ => false) false)) := by
    intro a d h
    have he := extendedPack_injective g b hb pre.nodes (block image pre).nodes
      ((bitVecEquiv _).injective h)
    apply grandEncode_injective m hN
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa only [grandEncode,bits,BitVec.getLsbD_ofNat,hi,decide_true,Bool.true_and]
      using congrFun he ⟨i,hi⟩
  rw [inputFrame_eq_address]
  ext a d
  simp [address,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

noncomputable def program (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) :
    ObservedCircuit (Reg (Width g b hb pre.nodes (block image pre).nodes)) :=
  labelPrepend (RegisteredScanPartialCleanup.word g image pre b hb hcap)
    (labelErase (seedWires (wires g b hb hcap pre.nodes (block image pre).nodes)) (.halt false))

theorem program_resources (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) :
    observedWellFormed (program g image pre b hb hcap) ∧
    ∀ ψ t, t ∈ observedTraces 1 (program g image pre b hb hcap) ψ →
      t.queries=0 ∧ t.gates ≤ (RegisteredScanPartialCleanup.word g image pre b hb hcap).length+R ∧
        t.measurements ≤ R := by
  constructor
  · exact labelPrepend_wellFormed _ _ (RegisteredScanPartialCleanup.resources g image pre b hb hcap).1
      (labelErase_wellFormed _ _ True.intro)
  · simpa only [seedWires,List.length_map,List.length_finRange,program] using
      labelPrependErase_paths (RegisteredScanPartialCleanup.word g image pre b hb hcap)
        (seedWires (wires g b hb hcap pre.nodes (block image pre).nodes)) false

noncomputable def channel (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) :
    QuantumChannel (2^(Width g b hb pre.nodes (block image pre).nodes))
      (2^(Width g b hb pre.nodes (block image pre).nodes)) :=
  ContextualSource.leafChannel (relabelObserved (bitVecEquiv _) (program g image pre b hb hcap))
    (relabelObserved_wellFormed _ _ (program_resources g image pre b hb hcap).1)

@[simp] theorem channel_map (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) :
    (channel g image pre b hb hcap).map=labelQuantumMap (program g image pre b hb hcap) := rfl

section Source
variable {n κ B : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2^J))
variable (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
variable (hMatch : MatchesLookup G P.lookup image pre)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
local notation "g" => RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
attribute [local irreducible] RegisteredScanSourceBank.leafArray RegisteredScanPartialCleanup.word
  GrandDAGScan.block GrandDAGWord.code program

include hMatch

/-- Same actual unconditional measured/reset program, same original weighted
map, arbitrary complex reference input and every physical output row. Only
the ideal anchor is clean; no actual failure component is projected away. -/
theorem original_raw_reference
    (hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probability r).2)
    (hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratioValue x a-π.prob x/π.prob a| ≤ er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let e := wires g b hb hcap pre.nodes (block image pre).nodes
    let I := inputFrame g image pre b hb n ⊗ₖ (1 : Operator q)
    let E := outputEmbedding (n:=n) e (fun _ => false) ⊗ₖ (1 : Operator q)
    Matrix.traceNorm
      (tensorLeft (labelQuantumMap (program g image pre b hb hcap)) (I*X*I.conjTranspose)-
        E*tensorLeft (weightedMap S π) X*E.conjTranspose)/2 ≤
      (12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+
        Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))*
        Matrix.traceNorm X := by
  classical
  dsimp only
  let L := Width g b hb pre.nodes (block image pre).nodes
  let e := wires g b hb hcap pre.nodes (block image pre).nodes
  let A := RegisteredScanPartialCleanup.inputColumns g image pre b hb*CountTree.stateColumns m n
  let I0 := inputFrame g image pre b hb n
  let U := finiteCodeWordMatrix L (RegisteredScanPartialCleanup.word g image pre b hb hcap)
  let UF := relabelGate (bitVecEquiv L) U
  let W := UF*I0
  let V := afterEmbedding (n:=n) (κ:=κ) (fun _ => false) image pre e*grandKrausStack G π
  let F := GrandDAGWord.after (n:=n) (κ:=κ) image pre e (fun _ => false)*grandKrausStack G π
  let δ := 12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+
    Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)))
  have hU : UF.conjTranspose*UF=1 := by
    have hu := (finite_code_word_determinant_invariant L
      (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (RegisteredScanPartialCleanup.resources g image pre b hb hcap).1).1
    simpa only [UF,Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (relabelGate_mem_unitary hu (bitVecEquiv L))
  have hW : W.conjTranspose*W=1 := CountTree.Observed.gram_mul_general _ _ hU
    (inputFrame_gram g image pre b hb n hMatch.state_capacity)
  have hV : V.conjTranspose*V=1 := by
    dsimp only [V]
    rw [afterEmbedding_eq_general]
    exact CountTree.Observed.gram_mul_general _ _
      (CountTree.Observed.gram_mul_general _ _ (rowMap_gram_general L)
        (GrandDAGWord.after_gram image pre e (fun _ => false) hMatch.state_capacity hMatch.seed_capacity))
      (CountTree.Observed.stack_gram_general G π)
  have hWF : W=rowMap L*(U*A) := by
    change relabelGate (bitVecEquiv L) U*(rowMap L*A)=rowMap L*(U*A)
    rw [← Matrix.mul_assoc,rowMap_intertwine_general U,Matrix.mul_assoc]
  have hVF : V=rowMap L*F := by
    dsimp only [V,F]
    rw [afterEmbedding_eq_general,Matrix.mul_assoc]
  have he := RegisteredScanWeightedCleanup.original_reference G π P image pre hMatch prob ratio k hB hcap
    hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 (Ref:=Fin q)
  have herr : ‖(W-V) ⊗ₖ (1 : Operator q)‖ ≤ δ := by
    rw [hWF,hVF,← Matrix.mul_sub]
    have hn : ‖rowMap L ⊗ₖ (1 : Operator q)‖ ≤ 1 :=
      CountTree.Observed.isometry_norm_le_general _
        (CountTree.Observed.reference_gram_general _ (rowMap_gram_general L) q)
    have hk : (rowMap L*(U*A-F)) ⊗ₖ (1 : Operator q)=
        (rowMap L ⊗ₖ (1 : Operator q))*((U*A-F) ⊗ₖ (1 : Operator q)) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rw [hk]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hn he (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul δ))
  let T := labelEraseChannel (seedWires e)
  have hbound := CountTree.Observed.transported_raw_error_general T W V hW hV δ q herr X
  have htarget := GrandObserved.erase_original_reference (m:=m) (J:=J) (R:=R) (L:=L) (n:=n) (κ:=κ)
    (fun _ => false) image pre e G π hMatch.seed_capacity q X
  change tensorLeft T.map ((V ⊗ₖ (1 : Operator q))*X*(V ⊗ₖ (1 : Operator q)).conjTranspose)=_ at htarget
  have hactual := prepend_erase_reference_general (N:=L) (d:=n) (q:=q)
    (RegisteredScanPartialCleanup.word g image pre b hb hcap) (seedWires e) I0 X
  change tensorLeft (labelQuantumMap (labelPrepend (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (labelErase (seedWires e) (.halt false)))) _=
      tensorLeft T.map ((W ⊗ₖ (1 : Operator q))*X*(W ⊗ₖ (1 : Operator q)).conjTranspose) at hactual
  simp only [program]
  change Matrix.traceNorm
    (tensorLeft (labelQuantumMap (labelPrepend (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (labelErase (seedWires e) (.halt false))))
      ((I0 ⊗ₖ (1 : Operator q))*X*(I0 ⊗ₖ (1 : Operator q)).conjTranspose)-
      (outputEmbedding (n:=n) e (fun _ => false) ⊗ₖ (1 : Operator q))*
        tensorLeft (weightedMap S π) X*(outputEmbedding (n:=n) e (fun _ => false) ⊗ₖ (1 : Operator q)).conjTranspose)/2 ≤
      δ*Matrix.traceNorm X
  rw [hactual,← htarget]
  exact hbound

end Source
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanObserved
