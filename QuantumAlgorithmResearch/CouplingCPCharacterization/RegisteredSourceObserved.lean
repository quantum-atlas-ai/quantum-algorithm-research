import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSourceCleanup
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelFrameNorm
import Qatlib.Concepts.RawChannelWord.CptpWordBound.RawChannelWord
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSource.DenseHistoryOracleWord
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate
/-! Actual registered source word followed by every seed measurement and paid
conditional reset, with unconditional leaf forgetting. The same original source
and primitive accuracy give a complete raw/reference half-trace bound at clean
physical output coordinates. Actual failure/padding rows are retained. Four
encoded slots only; exact workspace reuse and general depth remain open. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
namespace GrandObserved
variable {m J R Kp Ks L n κ : ℕ}
variable (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) (bg : Reg L)
def seedWire (i : Fin R) : Fin L := e (.inl (.inr (.inl i)))
def seedWires : List (Fin L) := (List.finRange R).map (seedWire e)
theorem seedWire_injective : Function.Injective (seedWire e) := by
  intro i j h
  have h' := e.injective h
  simpa only [seedWire, Sum.inl.injEq, Sum.inr.injEq] using h'
theorem seedWires_nodup : (seedWires e).Nodup :=
  (List.nodup_finRange R).map (seedWire_injective e)
noncomputable def cleanBasis (x : Fin n) : Reg L :=
  GrandDAGWord.state e bg (fun _ => false) (fun _ => false) (fun _ => false) (bits m x.val)
theorem clean_seed (x : Fin n) (i : Fin R) : cleanBasis e bg x (seedWire e i)=false := by
  exact GrandDAGWord.state_read e bg _ _ _ _ (.inl (.inr (.inl i)))
variable (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
variable (ep : GrandDAGWord.Wires m J R pre.nodes (block image pre).nodes ↪ Fin L)
theorem after_fill (hκ : κ ≤ 2^R) (x : Fin n) (r : Fin κ) :
    GrandDAGWord.afterBasis image pre ep bg x r =
      labelFill (seedWire ep) (cleanBasis ep bg x) (Fin.castLE hκ r) := by
  funext w
  by_cases hw : w ∈ seedWires ep
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    rw [labelFill_on _ (seedWire_injective ep)]
    exact GrandDAGWord.state_read ep bg _ _ _ _ (.inl (.inr (.inl i)))
  · rw [labelFill_off _ _ _ _ hw]
    by_cases he : ∃ t, ep t=w
    · obtain ⟨t,rfl⟩ := he
      unfold GrandDAGWord.afterBasis cleanBasis
      rw [GrandDAGWord.state_read,GrandDAGWord.state_read]
      rcases t with ((a|j)|(r'|x'))|(p|s)
      all_goals try rfl
      exact False.elim (hw (List.mem_map.mpr ⟨r', List.mem_finRange _, rfl⟩))
    · unfold GrandDAGWord.afterBasis cleanBasis GrandDAGWord.state
      rw [Function.extend_apply' _ _ _ he,Function.extend_apply' _ _ _ he]
theorem after_history (hκ : κ ≤ 2^R) (x y : Fin n) (r s : Fin κ) :
    labelBitHistory (seedWires ep) (GrandDAGWord.afterBasis image pre ep bg x r)=
      labelBitHistory (seedWires ep) (GrandDAGWord.afterBasis image pre ep bg y s) ↔ r=s := by
  rw [after_fill bg image pre ep hκ,after_fill bg image pre ep hκ]
  change labelBitHistory ((List.finRange R).map (seedWire ep)) _ =
    labelBitHistory ((List.finRange R).map (seedWire ep)) _ ↔ _
  rw [labelFill_history _ (seedWire_injective ep),labelFill_history _ (seedWire_injective ep)]
  constructor
  · intro h
    apply Fin.ext
    exact congrArg (fun z : Fin (2^R) => z.val) (labelNumberHistory_injective R h)
  · rintro rfl
    rfl
theorem after_cleared (hκ : κ ≤ 2^R) (x : Fin n) (r : Fin κ) :
    labelCleared (seedWires ep) (GrandDAGWord.afterBasis image pre ep bg x r)=cleanBasis ep bg x := by
  rw [after_fill bg image pre ep hκ]
  exact labelFill_cleared _ _ (clean_seed ep bg x) _
theorem erase_after_unit (hκ : κ ≤ 2^R) (x y : Fin n) (r s : Fin κ) :
    (labelEraseChannel (seedWires ep)).map
      (Matrix.single (bitVecEquiv L (GrandDAGWord.afterBasis image pre ep bg x r))
        (bitVecEquiv L (GrandDAGWord.afterBasis image pre ep bg y s)) 1) =
      if r=s then Matrix.single (bitVecEquiv L (cleanBasis ep bg x))
        (bitVecEquiv L (cleanBasis ep bg y)) 1 else 0 := by
  rw [labelEraseChannel_matrixUnit _ (seedWires_nodup ep),
    after_cleared bg image pre ep hκ,after_cleared bg image pre ep hκ]
  simp only [after_history bg image pre ep hκ]
-- Address matrices, not executable decoders.
noncomputable def address {A : Type} (f : A → Fin L) : Matrix (Fin L) A ℂ :=
  fun i a => if i=f a then 1 else 0
private theorem address_conjugate {A : Type} [Fintype A] [DecidableEq A]
    (f : A → Fin L) (X : Matrix A A ℂ) :
    address f*X*(address f).conjTranspose =
      ∑ a, ∑ b, X a b • Matrix.single (f a) (f b) 1 := by
  ext i j
  simp [address,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single,
    Matrix.sum_apply,eq_comm]
  simp_rw [show ∀ a : A, (if j=f a then ∑ b, if i=f b then X b a else 0 else 0) =
      ∑ b, if i=f b ∧ j=f a then X b a else 0 by
    intro a; by_cases h : j=f a <;> simp [h]]
  rw [Finset.sum_comm]
noncomputable def outputEmbedding : Matrix (Fin (2^L)) (Fin n) ℂ :=
  address (fun x => bitVecEquiv L (cleanBasis e bg x))
noncomputable def afterEmbedding : Matrix (Fin (2^L)) (Fin n × Fin κ) ℂ :=
  address (fun p => bitVecEquiv L (GrandDAGWord.afterBasis image pre ep bg p.1 p.2))
theorem erase_after (hκ : κ ≤ 2^R) (Z : Matrix (Fin n × Fin κ) (Fin n × Fin κ) ℂ) :
    (labelEraseChannel (seedWires ep)).map
      (afterEmbedding (n:=n) (κ:=κ) bg image pre ep*Z*(afterEmbedding (n:=n) (κ:=κ) bg image pre ep).conjTranspose) =
      outputEmbedding (n:=n) ep bg*(Matrix.of (fun x y => ∑ r, Z (x,r) (y,r)))*(outputEmbedding (n:=n) ep bg).conjTranspose := by
  rw [afterEmbedding,address_conjugate,outputEmbedding,address_conjugate]
  simp only [map_sum,map_smul,Fintype.sum_prod_type,Matrix.of_apply]
  simp_rw [erase_after_unit bg image pre ep hκ]
  simp only [smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

variable {S : CouplingSource (Fin n)} (G : GrandRepresentation S κ) (π : StationaryLaw S)
theorem erase_original (hκ : κ ≤ 2^R) (A : Operator n) :
    (labelEraseChannel (seedWires ep)).map
      ((afterEmbedding (n:=n) (κ:=κ) bg image pre ep*grandKrausStack G π)*A*
        (afterEmbedding (n:=n) (κ:=κ) bg image pre ep*grandKrausStack G π).conjTranspose) =
      outputEmbedding (n:=n) ep bg*weightedMap S π A*(outputEmbedding (n:=n) ep bg).conjTranspose := by
  have he := erase_after bg image pre ep hκ (grandKrausStack G π*A*(grandKrausStack G π).conjTranspose)
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc] at he ⊢
  rw [he]
  congr 2
  funext x y
  have hs := congrFun (congrFun (seedKraus_form G π A) x) y
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    grandKrausStack,Finset.sum_mul,Finset.mul_sum,Matrix.of_apply,mul_assoc] using hs.symm

private theorem rectangular_reference {D E q : ℕ} (M : Matrix (Fin E) (Fin D) ℂ)
    (X : Matrix (Fin D × Fin q) (Fin D × Fin q) ℂ) :
    tensorLeft (conjBranch M) X=(M ⊗ₖ (1 : Operator q))*X*(M ⊗ₖ (1 : Operator q)).conjTranspose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [tensorLeft,conjBranch,MatrixMap.conj,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,apply_ite]

theorem erase_original_reference (hκ : κ ≤ 2^R) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let V:=afterEmbedding (n:=n) (κ:=κ) bg image pre ep*grandKrausStack G π
    let E:=outputEmbedding (n:=n) ep bg
    tensorLeft (labelEraseChannel (seedWires ep)).map
      ((V ⊗ₖ (1 : Operator q))*X*(V ⊗ₖ (1 : Operator q)).conjTranspose)=
      (E ⊗ₖ (1 : Operator q))*tensorLeft (weightedMap S π) X*(E ⊗ₖ (1 : Operator q)).conjTranspose := by
  dsimp only
  have hm : (labelEraseChannel (seedWires ep)).map.comp
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch
        (afterEmbedding (n:=n) (κ:=κ) bg image pre ep*grandKrausStack G π))=
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (outputEmbedding (n:=n) ep bg)).comp
        (weightedMap S π) := by
    apply LinearMap.ext
    intro A
    exact erase_original bg image pre ep G π hκ A
  have hh:=congrArg (fun f => tensorLeft f X) hm
  simpa only [tensorLeft_comp,rectangular_reference] using hh

private theorem prepend_erase_reference {N d q : ℕ} (word : List FiniteGateCode)
    (ws : List (Fin N)) (I : Matrix (Fin (2^N)) (Fin d) ℂ)
    (X : Matrix (Fin d × Fin q) (Fin d × Fin q) ℂ) :
    let W:=relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word)*I
    tensorLeft (labelQuantumMap (labelPrepend word (labelErase ws (.halt false))))
      ((I ⊗ₖ (1 : Operator q))*X*(I ⊗ₖ (1 : Operator q)).conjTranspose)=
      tensorLeft (labelEraseChannel ws).map
        ((W ⊗ₖ (1 : Operator q))*X*(W ⊗ₖ (1 : Operator q)).conjTranspose) := by
  dsimp only
  have hm : labelQuantumMap (labelPrepend word (labelErase ws (.halt false)))=
      (labelEraseChannel ws).map.comp
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch
          (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word))) := by
    apply LinearMap.ext
    intro A
    exact labelQuantumMap_prepend word _ A
  rw [hm,tensorLeft_comp,rectangular_reference]
  have hk : (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word)*I) ⊗ₖ (1 : Operator q)=
      (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word) ⊗ₖ (1 : Operator q))*(I ⊗ₖ (1 : Operator q)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hk]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem address_gram {A : Type} [Fintype A] [DecidableEq A]
    (f : A → Fin L) (hf : Function.Injective f) :
    (address f).conjTranspose*address f=1 := by
  ext a b
  simp [address,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
noncomputable def rowMap (L : ℕ) : Matrix (Fin (2^L)) (Reg L) ℂ := address (bitVecEquiv L)
private theorem rowMap_gram (L : ℕ) : (rowMap L).conjTranspose*rowMap L=1 :=
  address_gram _ (bitVecEquiv L).injective
private theorem rowMap_apply {A : Type} [Fintype A] [DecidableEq A]
    (X : Matrix (Reg L) A ℂ) (v : Fin (2^L)) (a : A) :
    (rowMap L*X) v a=X ((bitVecEquiv L).symm v) a := by
  have he (x : Reg L) : v=bitVecEquiv L x ↔ x=(bitVecEquiv L).symm v := by
    constructor
    · intro h; exact ((bitVecEquiv L).symm_apply_eq.mpr h).symm
    · intro h; rw [h,Equiv.apply_symm_apply]
  simp [rowMap,address,Matrix.mul_apply,he]
private theorem afterEmbedding_eq :
    afterEmbedding (n:=n) (κ:=κ) bg image pre ep=
      rowMap L*GrandDAGWord.after (n:=n) (κ:=κ) image pre ep bg := by
  ext v a
  rw [rowMap_apply]
  simp [afterEmbedding,address,GrandDAGWord.after,Equiv.symm_apply_eq]

end GrandObserved
namespace CountTree.Observed
open GrandObserved CountTree.Cleanup
variable {m c R J : ℕ}
private theorem pack_injective (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) :
    Function.Injective (fun s : Reg m => CountTree.pack g b hb s (fun _ => false) false false) := by
  intro s t h
  have he:=congrArg (fun v : Reg (CountTree.width g b hb) =>
    ((regAppendEquiv (treeSize c b hb) (m+g.nodes)) v).2) h
  change ((regAppendEquiv (treeSize c b hb) (m+g.nodes))
    ((regAppendEquiv (treeSize c b hb) (m+g.nodes)).symm (_,booleanDAGInput m g.nodes 0 s (fun _ => false)))).2=
    ((regAppendEquiv (treeSize c b hb) (m+g.nodes))
    ((regAppendEquiv (treeSize c b hb) (m+g.nodes)).symm (_,booleanDAGInput m g.nodes 0 t (fun _ => false)))).2 at he
  simp only [Equiv.apply_symm_apply] at he
  funext i
  have hi:=congrFun he (i.castAdd g.nodes)
  simpa only [booleanDAGInput,Fin.val_castAdd,dif_pos i.isLt] using hi
private theorem input_gram (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b) :
    (inputColumns g b hb).conjTranspose*inputColumns g b hb=1 := by
  have hf:=pack_injective g b hb
  ext a d
  simp [inputColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
private theorem states_gram (m n : ℕ) (hN : n≤2^m) :
    (stateColumns m n).conjTranspose*stateColumns m n=1 := by
  have hf : Function.Injective (fun a : Fin n => bits m a.val) := by
    intro a b h
    apply grandEncode_injective m hN
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa only [grandEncode,bits,BitVec.getLsbD_ofNat,hi,decide_true,Bool.true_and] using congrFun h ⟨i,hi⟩
  ext a d
  simp [stateColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
private theorem zeros_gram (N K : ℕ) : (appendZero N K).conjTranspose*appendZero N K=1 := by
  have hf : Function.Injective (fun v : Reg N => (regAppendEquiv N K).symm (v,fun _ => false)) := by
    intro s t h
    exact congrArg Prod.fst ((regAppendEquiv N K).symm.injective h)
  have hzero : appendZero N K =
      (fun (z : Reg (N+K)) (v : Reg N) =>
        if z=(regAppendEquiv N K).symm (v,fun _ => false) then (1 : ℂ) else 0) := rfl
  simp only [hzero]
  ext s t
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hf.eq_iff, Matrix.one_apply, eq_comm]
noncomputable def inputFrame (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b)
    (Kp Ks n : ℕ) : Matrix (Fin (2^(Width g b hb Kp Ks))) (Fin n) ℂ :=
  rowMap _*(appendZero (CountTree.width g b hb) (Fresh m Kp Ks)*(inputColumns g b hb*stateColumns m n))
private theorem gram_mul {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (F : Matrix A B ℂ) (E : Matrix B C ℂ)
    (hF : F.conjTranspose*F=1) (hE : E.conjTranspose*E=1) : (F*E).conjTranspose*(F*E)=1 := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc F.conjTranspose,hF,Matrix.one_mul,hE]
theorem inputFrame_gram (g : GrandDAGBlock m (Fin (4*c))) (b : ℕ) (hb : 0<b)
    (Kp Ks n : ℕ) (hN : n≤2^m) :
    (inputFrame g b hb Kp Ks n).conjTranspose*inputFrame g b hb Kp Ks n=1 := by
  exact gram_mul _ _ (rowMap_gram _) (gram_mul _ _ (zeros_gram _ _)
    (gram_mul _ _ (input_gram g b hb) (states_gram m n hN)))


private theorem isometry_norm_le {A O : Type*} [Fintype A] [DecidableEq A] [Fintype O]
    (W : Matrix O A ℂ) (hW : W.conjTranspose*W = 1) : ‖W‖ ≤ 1 := by
  have hn : ‖W‖*‖W‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hW]
    exact Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le
  nlinarith [norm_nonneg W]

/-- Rectangular raw conjugation error. The square-factorization proof uses
existing trace-norm APIs; no density/positivity or nonempty-register premise. -/
private theorem frame_raw_error {A O : Type*} [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O]
    (W V : Matrix O A ℂ) (hW : W.conjTranspose*W = 1)
    (hV : V.conjTranspose*V = 1) (delta : ℝ) (he : ‖W-V‖ ≤ delta)
    (X : Matrix A A ℂ) :
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose) ≤
      2*delta*Matrix.traceNorm X := by
  classical
  let E := W-V
  have hnW := isometry_norm_le W hW
  have hnV := isometry_norm_le V hV
  have htw : Matrix.traceNorm (W*X*W.conjTranspose) = Matrix.traceNorm X := by
    rw [Matrix.traceNorm_isometry_right (u := W) (by
      unfold Matrix.Isometry
      convert hW using 1
      ext i j
      simp [Matrix.one_apply])]
    exact Matrix.traceNorm_isometry_left (u := W) (by
      unfold Matrix.Isometry
      convert hW using 1
      ext i j
      simp [Matrix.one_apply])
  have htv : Matrix.traceNorm (V*X*V.conjTranspose) = Matrix.traceNorm X := by
    rw [Matrix.traceNorm_isometry_right (u := V) (by
      unfold Matrix.Isometry
      convert hV using 1
      ext i j
      simp [Matrix.one_apply])]
    exact Matrix.traceNorm_isometry_left (u := V) (by
      unfold Matrix.Isometry
      convert hV using 1
      ext i j
      simp [Matrix.one_apply])
  have hf1 : (E*W.conjTranspose)*(W*X*W.conjTranspose) = E*X*W.conjTranspose := by
    calc
      _ = E*(W.conjTranspose*W)*X*W.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW]; simp
  have hf2 : (V*X*V.conjTranspose)*(V*E.conjTranspose) = V*X*E.conjTranspose := by
    calc
      _ = V*X*(V.conjTranspose*V)*E.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV]; simp
  have hsplit : W*X*W.conjTranspose-V*X*V.conjTranspose =
      (E*W.conjTranspose)*(W*X*W.conjTranspose)+
        (V*X*V.conjTranspose)*(V*E.conjTranspose) := by
    rw [hf1, hf2]
    dsimp [E]
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hn1 : ‖E*W.conjTranspose‖ ≤ delta := by
    calc
      _ ≤ ‖E‖*‖W.conjTranspose‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖E‖*‖W‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ ‖E‖*1 := mul_le_mul_of_nonneg_left hnW (norm_nonneg E)
      _ ≤ delta := by simpa [E] using he
  have hn2 : ‖V*E.conjTranspose‖ ≤ delta := by
    calc
      _ ≤ ‖V‖*‖E.conjTranspose‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖V‖*‖E‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1*‖E‖ := mul_le_mul_of_nonneg_right hnV (norm_nonneg E)
      _ ≤ delta := by simpa [E] using he
  rw [hsplit]
  calc
    _ ≤ Matrix.traceNorm ((E*W.conjTranspose)*(W*X*W.conjTranspose))+
        Matrix.traceNorm ((V*X*V.conjTranspose)*(V*E.conjTranspose)) := Matrix.traceNorm_add_le _ _
    _ ≤ ‖E*W.conjTranspose‖*Matrix.traceNorm (W*X*W.conjTranspose)+
        Matrix.traceNorm (V*X*V.conjTranspose)*‖V*E.conjTranspose‖ :=
      add_le_add (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
        (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)
    _ ≤ delta*Matrix.traceNorm X+Matrix.traceNorm X*delta := by
      rw [htw, htv]
      exact add_le_add (mul_le_mul_of_nonneg_right hn1 (Matrix.traceNorm_nonneg X))
        (mul_le_mul_of_nonneg_left hn2 (Matrix.traceNorm_nonneg X))
    _ = _ := by ring

private theorem rowMap_intertwine {L : ℕ} (U : Matrix (Reg L) (Reg L) ℂ) :
    relabelGate (bitVecEquiv L) U*rowMap L=rowMap L*U := by
  ext a b
  rw [rowMap_apply]
  simp [rowMap,address,Matrix.mul_apply,relabelGate,Matrix.reindex_apply]
private theorem reference_gram {A O : Type} [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O]
    (F : Matrix O A ℂ) (hF : F.conjTranspose*F=1) (q : ℕ) :
    (F ⊗ₖ (1 : Operator q)).conjTranspose*(F ⊗ₖ (1 : Operator q))=1 := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,hF,Matrix.one_mul,Matrix.one_kronecker_one]
private theorem stack_gram {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) :
    (grandKrausStack G π).conjTranspose*grandKrausStack G π=1 := by
  ext a b
  have h:=congrFun (congrFun (seedKraus_complete G π) a) b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,grandKrausStack,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply] using h

noncomputable def program (g : GrandDAGBlock m (Fin (4*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0<b) (hcap : 2^R*2^J=4) :
    ObservedCircuit (Reg (Width g b hb pre.nodes (block image pre).nodes)) :=
  labelPrepend (fullWord g image pre b hb hcap)
    (labelErase (seedWires (wires g b hb hcap pre.nodes (block image pre).nodes)) (.halt false))
theorem program_resources (g : GrandDAGBlock m (Fin (4*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0<b) (hcap : 2^R*2^J=4) :
    observedWellFormed (program g image pre b hb hcap) ∧
    ∀ ψ t, t ∈ observedTraces 1 (program g image pre b hb hcap) ψ →
      t.queries=0 ∧ t.gates≤(fullWord g image pre b hb hcap).length+R ∧ t.measurements≤R := by
  constructor
  · exact labelPrepend_wellFormed _ _ (full_resources g image pre b hb hcap).1
      (labelErase_wellFormed _ _ True.intro)
  · simpa only [seedWires,List.length_map,List.length_finRange,program] using
      labelPrependErase_paths (fullWord g image pre b hb hcap)
        (seedWires (wires g b hb hcap pre.nodes (block image pre).nodes)) false

noncomputable def channel (g : GrandDAGBlock m (Fin (4*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0<b) (hcap : 2^R*2^J=4) :
    QuantumChannel (2^(Width g b hb pre.nodes (block image pre).nodes))
      (2^(Width g b hb pre.nodes (block image pre).nodes)) :=
  ContextualSource.leafChannel (relabelObserved (bitVecEquiv _) (program g image pre b hb hcap))
    (relabelObserved_wellFormed _ _ (program_resources g image pre b hb hcap).1)
@[simp] theorem channel_map (g : GrandDAGBlock m (Fin (4*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0<b) (hcap : 2^R*2^J=4) :
    (channel g image pre b hb hcap).map=labelQuantumMap (program g image pre b hb hcap) := rfl

private theorem transported_raw_error {d n : ℕ} (T : QuantumChannel d d)
    (W V : Matrix (Fin d) (Fin n) ℂ) (hW : W.conjTranspose*W=1) (hV : V.conjTranspose*V=1)
    (δ : ℝ) (q : ℕ) (he : ‖(W-V) ⊗ₖ (1 : Operator q)‖≤δ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    Matrix.traceNorm
      (tensorLeft T.map ((W ⊗ₖ (1 : Operator q))*X*(W ⊗ₖ (1 : Operator q)).conjTranspose)-
       tensorLeft T.map ((V ⊗ₖ (1 : Operator q))*X*(V ⊗ₖ (1 : Operator q)).conjTranspose))/2≤
      δ*Matrix.traceNorm X := by
  have he' : ‖(W ⊗ₖ (1 : Operator q))-(V ⊗ₖ (1 : Operator q))‖≤δ := by
    have hk : (W ⊗ₖ (1 : Operator q))-(V ⊗ₖ (1 : Operator q))=(W-V) ⊗ₖ (1 : Operator q) := by
      ext a b
      simp [Matrix.kroneckerMap_apply,sub_mul]
    rw [hk]
    exact he
  have hraw:=frame_raw_error (W ⊗ₖ (1 : Operator q)) (V ⊗ₖ (1 : Operator q))
    (reference_gram W hW q) (reference_gram V hV q) δ he' X
  have ht:=Qatlib.Concepts.RawChannelWord.CptpWordBound.channel_raw_contraction T q
    ((W ⊗ₖ (1 : Operator q))*X*(W ⊗ₖ (1 : Operator q)).conjTranspose-
      (V ⊗ₖ (1 : Operator q))*X*(V ⊗ₖ (1 : Operator q)).conjTranspose)
  rw [← tensorLeft_sub]
  linarith [ht.trans hraw]

section Source
variable {n κ B k : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (k : ℕ) (hB : 0<B) (hcap : 2^R*2^J=4)
local notation "g" => Source.fourArray κ pre prob ratio k hB hcap
local notation "D" => GrandDAGCounts.fields n κ prob ratio
attribute [local irreducible] Source.fourArray fullWord CountTree.word GrandDAGScan.block GrandDAGWord.code program

/-- The actual emitted word followed by measured/paid reset of every seed bit.
All leaves, all physical output rows and all raw finite references are retained. -/
theorem original_raw_reference (π : StationaryLaw S) (hMatch : Matches G P image pre)
    (hp : ∀ r, 0<((D).probability r).2) (hd : ∀ x a, 0<((D).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0≤C) (hep : 0≤ep) (her : 0≤er)
    (hC : ∀ x a, π.prob x/π.prob a≤C)
    (hpe : ∀ r, |(D).probabilityValue r-G.probability r|≤ep)
    (hre : ∀ x a, |(D).ratioValue x a-π.prob x/π.prob a|≤er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))<1)
    (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let e:=wires g b hb hcap pre.nodes (block image pre).nodes
    let I:=inputFrame g b hb pre.nodes (block image pre).nodes n ⊗ₖ (1 : Operator q)
    let E:=outputEmbedding (n:=n) e (fun _ => false) ⊗ₖ (1 : Operator q)
    Matrix.traceNorm
      (tensorLeft (labelQuantumMap (program g image pre b hb hcap)) (I*X*I.conjTranspose)-
        E*tensorLeft (weightedMap S π) X*E.conjTranspose)/2≤
      (24/((2^b : ℕ) : ℝ)+Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))*
        Matrix.traceNorm X := by
  classical
  dsimp only
  let L:=Width g b hb pre.nodes (block image pre).nodes
  let e:=wires g b hb hcap pre.nodes (block image pre).nodes
  let H:=appendZero (CountTree.width g b hb) (Fresh m pre.nodes (block image pre).nodes)
  let A:=inputColumns g b hb*stateColumns m n
  let I0:=inputFrame g b hb pre.nodes (block image pre).nodes n
  let U:=finiteCodeWordMatrix L (fullWord g image pre b hb hcap)
  let UF:=relabelGate (bitVecEquiv L) U
  let W:=UF*I0
  let V:=afterEmbedding (n:=n) (κ:=κ) (fun _ => false) image pre e*grandKrausStack G π
  let F:=GrandDAGWord.after (n:=n) (κ:=κ) image pre e (fun _ => false)*grandKrausStack G π
  let δ:=24/((2^b : ℕ) : ℝ)+Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)))
  have hU : UF.conjTranspose*UF=1 := by
    have hu:=(finite_code_word_determinant_invariant L (fullWord g image pre b hb hcap)
      (full_resources g image pre b hb hcap).1).1
    simpa only [UF,Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (relabelGate_mem_unitary hu (bitVecEquiv L))
  have hW : W.conjTranspose*W=1 := gram_mul _ _ hU
    (inputFrame_gram g b hb _ _ n hMatch.state_capacity)
  have hV : V.conjTranspose*V=1 := by
    dsimp only [V]
    rw [afterEmbedding_eq]
    exact gram_mul _ _ (gram_mul _ _ (rowMap_gram L)
      (GrandDAGWord.after_gram image pre e (fun _ => false) hMatch.state_capacity hMatch.seed_capacity))
      (stack_gram G π)
  have hWF : W=rowMap L*(U*(H*A)) := by
    change relabelGate (bitVecEquiv L) U*(rowMap L*(H*A))=rowMap L*(U*(H*A))
    rw [← Matrix.mul_assoc,rowMap_intertwine U,Matrix.mul_assoc]
  have hVF : V=rowMap L*F := by
    dsimp only [V,F]
    rw [afterEmbedding_eq,Matrix.mul_assoc]
  have he := CountTree.Cleanup.original_reference G P image pre prob ratio k hB hcap π hMatch
    hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 q
  have herr : ‖(W-V) ⊗ₖ (1 : Operator q)‖≤δ := by
    rw [hWF,hVF,← Matrix.mul_sub]
    have hn : ‖rowMap L ⊗ₖ (1 : Operator q)‖≤1 :=
      isometry_norm_le _ (reference_gram _ (rowMap_gram L) q)
    have hk : (rowMap L*(U*(H*A)-F)) ⊗ₖ (1 : Operator q)=
        (rowMap L ⊗ₖ (1 : Operator q))*((U*(H*A)-F) ⊗ₖ (1 : Operator q)) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rw [hk]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hn he (norm_nonneg _) (by norm_num : (0 : ℝ)≤1)).trans_eq (one_mul δ))
  let T:=labelEraseChannel (seedWires e)
  have hbound:=transported_raw_error T W V hW hV δ q herr X
  have htarget:=GrandObserved.erase_original_reference (m:=m) (J:=J) (R:=R) (L:=L) (n:=n) (κ:=κ)
    (fun _ => false) image pre e G π hMatch.seed_capacity q X
  change tensorLeft T.map ((V ⊗ₖ (1 : Operator q))*X*(V ⊗ₖ (1 : Operator q)).conjTranspose)=_ at htarget
  have hactual:=prepend_erase_reference (N:=L) (d:=n) (q:=q)
    (fullWord g image pre b hb hcap) (seedWires e) I0 X
  change tensorLeft (labelQuantumMap (labelPrepend (fullWord g image pre b hb hcap)
      (labelErase (seedWires e) (.halt false)))) _=
      tensorLeft T.map ((W ⊗ₖ (1 : Operator q))*X*(W ⊗ₖ (1 : Operator q)).conjTranspose) at hactual
  simp only [program]
  change Matrix.traceNorm
    (tensorLeft (labelQuantumMap (labelPrepend (fullWord g image pre b hb hcap)
      (labelErase (seedWires e) (.halt false))))
      ((I0 ⊗ₖ (1 : Operator q))*X*(I0 ⊗ₖ (1 : Operator q)).conjTranspose)-
       (outputEmbedding (n:=n) e (fun _ => false) ⊗ₖ (1 : Operator q))*
        tensorLeft (weightedMap S π) X*(outputEmbedding (n:=n) e (fun _ => false) ⊗ₖ (1 : Operator q)).conjTranspose)/2≤δ*Matrix.traceNorm X
  rw [hactual,← htarget]
  exact hbound

end Source

end CountTree.Observed

namespace GrandObserved

/-- The actual paid word followed by measured/reset erasure, on every raw
finite-reference input. This identity imposes no initialized-frame contract. -/
theorem prepend_erase_reference_general {N d q : ℕ} (word : List FiniteGateCode)
    (ws : List (Fin N)) (I : Matrix (Fin (2^N)) (Fin d) ℂ)
    (X : Matrix (Fin d × Fin q) (Fin d × Fin q) ℂ) :
    let W := relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word)*I
    tensorLeft (labelQuantumMap (labelPrepend word (labelErase ws (.halt false))))
      ((I ⊗ₖ (1 : Operator q))*X*(I ⊗ₖ (1 : Operator q)).conjTranspose) =
      tensorLeft (labelEraseChannel ws).map
        ((W ⊗ₖ (1 : Operator q))*X*(W ⊗ₖ (1 : Operator q)).conjTranspose) :=
  prepend_erase_reference word ws I X

theorem rowMap_gram_general (L : ℕ) :
    (rowMap L).conjTranspose*rowMap L = 1 :=
  rowMap_gram L

theorem rowMap_intertwine_general {L : ℕ} (U : Matrix (Reg L) (Reg L) ℂ) :
    relabelGate (bitVecEquiv L) U*rowMap L = rowMap L*U :=
  CountTree.Observed.rowMap_intertwine U

theorem afterEmbedding_eq_general {m J R L n κ : ℕ} (bg : Reg L)
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (block image pre).nodes ↪ Fin L) :
    afterEmbedding (n:=n) (κ:=κ) bg image pre e =
      rowMap L*GrandDAGWord.after (n:=n) (κ:=κ) image pre e bg :=
  afterEmbedding_eq bg image pre e

end GrandObserved

namespace CountTree.Observed

theorem gram_mul_general {A B C : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (F : Matrix A B ℂ) (E : Matrix B C ℂ)
    (hF : F.conjTranspose*F = 1) (hE : E.conjTranspose*E = 1) :
    (F*E).conjTranspose*(F*E) = 1 :=
  gram_mul F E hF hE

theorem isometry_norm_le_general {A O : Type*} [Fintype A] [DecidableEq A]
    [Fintype O] (W : Matrix O A ℂ) (hW : W.conjTranspose*W = 1) : ‖W‖ ≤ 1 :=
  isometry_norm_le W hW

theorem reference_gram_general {A O : Type} [Fintype A] [DecidableEq A]
    [Fintype O] [DecidableEq O] (F : Matrix O A ℂ)
    (hF : F.conjTranspose*F = 1) (q : ℕ) :
    (F ⊗ₖ (1 : Operator q)).conjTranspose*(F ⊗ₖ (1 : Operator q)) = 1 :=
  reference_gram F hF q

theorem stack_gram_general {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) :
    (grandKrausStack G π).conjTranspose*grandKrausStack G π = 1 :=
  stack_gram G π

/-- A common actual CPTP postprocessing transports the initialized-column
operator-norm estimate without discarding any actual physical row. -/
theorem transported_raw_error_general {d n : ℕ} (T : QuantumChannel d d)
    (W V : Matrix (Fin d) (Fin n) ℂ)
    (hW : W.conjTranspose*W = 1) (hV : V.conjTranspose*V = 1)
    (δ : ℝ) (q : ℕ) (he : ‖(W-V) ⊗ₖ (1 : Operator q)‖ ≤ δ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    Matrix.traceNorm
      (tensorLeft T.map ((W ⊗ₖ (1 : Operator q))*X*(W ⊗ₖ (1 : Operator q)).conjTranspose)-
        tensorLeft T.map ((V ⊗ₖ (1 : Operator q))*X*(V ⊗ₖ (1 : Operator q)).conjTranspose))/2 ≤
      δ*Matrix.traceNorm X :=
  transported_raw_error T W V hW hV δ q he X

end CountTree.Observed
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
