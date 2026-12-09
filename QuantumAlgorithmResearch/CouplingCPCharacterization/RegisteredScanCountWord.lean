import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCountFrame
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! A continuous paid count-load / complete scan / count-adjoint word.
The comparison below retains every physical row and every source coherence.
Its output is initially factored through the ideal scan and the actual count
adjoint; the explicit cleaned preparation column is a separate consumer. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCountWord
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanCountFrame
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

private theorem front_ket (n k : ℕ) (v : Reg n × Reg k) :
    CountTree.frontProduct n k *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv n k).symm v) := by
  funext r
  simp [CountTree.frontProduct,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem front_gram (n k : ℕ) :
    (CountTree.frontProduct n k).conjTranspose*CountTree.frontProduct n k=1 := by
  have hf := (regAppendEquiv n k).symm.injective
  ext a d
  simp [CountTree.frontProduct,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
private theorem tensor_ket {I O T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (A : Matrix O I ℂ) (v : I) (t : T) :
    (A ⊗ₖ (1 : Matrix T T ℂ)) *ᵥ Qatlib.Foundations.PureStateMath.Ket (v,t)=TensorState (A *ᵥ Qatlib.Foundations.PureStateMath.Ket v) (Qatlib.Foundations.PureStateMath.Ket t) := by
  funext r
  rcases r with ⟨a,b⟩
  simp [Matrix.mulVec,dotProduct,Matrix.one_apply,TensorState,Qatlib.Foundations.PureStateMath.Ket]

variable {m c p : ℕ}

def bank0 (g : GrandDAGBlock m (Fin (slots p*c))) (s : Reg m) :=
  bank c p (g.value s) (fun _ => false)
noncomputable def inputColumns (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) :
    Matrix (Reg (width g b hb)) (Reg m) ℂ :=
  fun r s => Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) false) r
theorem inputColumns_ket (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) (s : Reg m) :
    inputColumns g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) false) := by
  funext r
  simp [inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
noncomputable def pullback (g : GrandDAGBlock m (Fin (slots p*c))) :
    Matrix ((Bool × Reg (bankWidth c p)) × Reg (m+g.nodes)) (Reg m) ℂ :=
  fun r s => Qatlib.Foundations.PureStateMath.Ket ((false,bank0 g s),booleanDAGInput m g.nodes 0 s (fun _ => false)) r
theorem pullback_ket (g : GrandDAGBlock m (Fin (slots p*c))) (s : Reg m) :
    pullback g *ᵥ Qatlib.Foundations.PureStateMath.Ket s=Qatlib.Foundations.PureStateMath.Ket ((false,bank0 g s),booleanDAGInput m g.nodes 0 s (fun _ => false)) := by
  funext r
  simp [pullback,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
theorem pullback_gram (g : GrandDAGBlock m (Fin (slots p*c))) :
    (pullback g).conjTranspose*pullback g=1 := by
  have hf : Function.Injective (fun s : Reg m =>
      ((false,bank0 g s),booleanDAGInput m g.nodes 0 s (fun _ => false))) := by
    intro s t h
    have he := congrArg Prod.snd h
    funext i
    have hi := congrFun he (i.castAdd g.nodes)
    simpa only [booleanDAGInput,Fin.val_castAdd,dif_pos i.isLt] using hi
  ext a d
  simp [pullback,Qatlib.Foundations.PureStateMath.Ket,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

noncomputable def loadedInputs (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) :=
  CountTree.frontProduct (treeSize c p b hb) (m+g.nodes)*
    (RegisteredScanLayer.allInputs c p b hb ⊗ₖ (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*pullback g
noncomputable def loadedIdeal (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) :=
  CountTree.frontProduct (treeSize c p b hb) (m+g.nodes)*
    ((RegisteredScanLayer.allInputs c p b hb*RegisteredScanDepth.treeIdeal c p) ⊗ₖ
      (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*pullback g
theorem loadedInputs_ket (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) (s : Reg m) :
    loadedInputs g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (g.value s) (fun _ => false) (fun _ => false) (fun _ => false) false) := by
  rw [loadedInputs,← Matrix.mulVec_mulVec,pullback_ket,← Matrix.mulVec_mulVec,tensor_ket,
    RegisteredScanIdeal.allInputs_ket,tensorState_ket_ket,front_ket]
  rfl
theorem countLoad_columns (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) :
    finiteCodeWordMatrix (width g b hb) (countLoad g b hb)*inputColumns g b hb=loadedInputs g b hb := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro s
  rw [← Matrix.mulVec_mulVec,inputColumns_ket,loadedInputs_ket]
  exact countLoad_basis g b hb s (fun _ => false) (fun _ => false) (fun _ => false) false

noncomputable def idealOutput (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) :=
  finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb))*loadedIdeal g b hb
def word (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  countLoad g b hb++RegisteredScanDepth.treeWord c p b hb++finiteWordAdjoint (countLoad g b hb)

theorem word_resources (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) :
    finiteWordLegal (width g b hb) (word g b hb)=true ∧
    QueryCount (finiteCodeCircuit (width g b hb) (word g b hb))=0 ∧
    GateCount (finiteCodeCircuit (width g b hb) (word g b hb))=(word g b hb).length ∧
    (word g b hb).length=2*(countLoad g b hb).length+(RegisteredScanDepth.treeWord c p b hb).length := by
  have ha := countLoad_resources g b hb
  have ht := RegisteredScanDepth.tree_resources c p b hb
  have he := RegisteredTree.word_legal (n:=treeSize c p b hb) (k:=m+g.nodes) _ ht.1
  have hi := finite_gate_word_paid_adjoint_semantics (width g b hb) (countLoad g b hb)
    (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) ha.1
  refine ⟨?_,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,?_⟩
  · simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨ha.1,he⟩,hi.1⟩
  · simp only [word,List.length_append,hi.2.1]
    omega

theorem word_gate_bound (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) :
    GateCount (finiteCodeCircuit (width g b hb) (word g b hb))≤
      2*(30*g.nodes+slots p*c)+(p+1)*RegisteredScanDepth.stageGateBound c p b+2*p := by
  rw [(finiteCodeCircuit_counts _ _).2,(word_resources g b hb).2.2.2]
  have hc := (countLoad_resources g b hb).2.2.2
  have ht := RegisteredScanDepth.tree_gate_bound c p b hb
  rw [(finiteCodeCircuit_counts _ _).2] at ht
  omega

private theorem kron_sub_left {I O T : Type} (A B : Matrix O I ℂ) (C : Matrix T T ℂ) :
    (A-B) ⊗ₖ C=A ⊗ₖ C-B ⊗ₖ C := by
  ext r v
  rcases r with ⟨o,t⟩
  rcases v with ⟨i,u⟩
  simp only [Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]

theorem wholeError_factor (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) :
    finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb=
      finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb))*
        CountTree.frontProduct (treeSize c p b hb) (m+g.nodes)*
        ((finiteCodeWordMatrix (treeSize c p b hb) (RegisteredScanDepth.treeWord c p b hb)*
          RegisteredScanLayer.allInputs c p b hb-
          RegisteredScanLayer.allInputs c p b hb*RegisteredScanDepth.treeIdeal c p) ⊗ₖ
            (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*pullback g := by
  have ht := RegisteredScanDepth.tree_resources c p b hb
  have hf := CountTree.word_front_product (treeSize c p b hb) (m+g.nodes)
    (RegisteredScanDepth.treeWord c p b hb) ht.1
  have hm : finiteCodeWordMatrix (width g b hb) (RegisteredScanDepth.treeWord c p b hb)*loadedInputs g b hb=
      CountTree.frontProduct (treeSize c p b hb) (m+g.nodes)*
        ((finiteCodeWordMatrix (treeSize c p b hb) (RegisteredScanDepth.treeWord c p b hb)*
          RegisteredScanLayer.allInputs c p b hb) ⊗ₖ
            (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*pullback g := by
    have hk : (finiteCodeWordMatrix (treeSize c p b hb) (RegisteredScanDepth.treeWord c p b hb) ⊗ₖ
        (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))*
        (RegisteredScanLayer.allInputs c p b hb ⊗ₖ (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ))=
        ((finiteCodeWordMatrix (treeSize c p b hb) (RegisteredScanDepth.treeWord c p b hb)*
          RegisteredScanLayer.allInputs c p b hb) ⊗ₖ
            (1 : Matrix (Reg (m+g.nodes)) (Reg (m+g.nodes)) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rw [loadedInputs,← Matrix.mul_assoc,← Matrix.mul_assoc,hf,
      Matrix.mul_assoc (CountTree.frontProduct (treeSize c p b hb) (m+g.nodes)) _ _,hk]
  rw [word,finiteWordMatrix_append,finiteWordMatrix_append,Matrix.mul_assoc,Matrix.mul_assoc,
    countLoad_columns,hm]
  simp only [idealOutput,loadedIdeal,kron_sub_left,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

/-- Dimension-independent all-source/finite-reference estimate. The source
register is retained in the pullback, even if count banks coincide. -/
theorem whole_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  have hP := isometry_norm_le (front_gram (treeSize c p b hb) (m+g.nodes))
  have hQ := isometry_norm_le (pullback_gram g)
  have hl := (countLoad_resources g b hb).1
  have ha := finite_gate_word_paid_adjoint_semantics (width g b hb) (countLoad g b hb) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) hl
  have hU := isometry_norm_le (Matrix.mem_unitaryGroup_iff'.mp
    (finite_code_word_determinant_invariant (width g b hb) (finiteWordAdjoint (countLoad g b hb)) ha.1).1)
  have hUP : ‖finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb))*
      CountTree.frontProduct (treeSize c p b hb) (m+g.nodes)‖≤1 :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hU hP (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hbase : ‖finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb‖≤
      12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
    rw [wholeError_factor]
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hQ).trans
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hUP).trans
    exact RegisteredScanDepth.tree_reference_error (R:=Reg (m+g.nodes)) c p b hb hb2
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  exact (l2_norm_kronecker_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hI).trans hbase)

theorem stateColumns_gram (m n : ℕ) (hN : n≤2^m) :
    (CountTree.stateColumns m n).conjTranspose*CountTree.stateColumns m n=1 := by
  have hf : Function.Injective (fun a : Fin n => GrandDAGScan.bits m a.val) := by
    intro a b h
    have he : grandEncode m a=grandEncode m b := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simpa only [grandEncode,BitVec.getLsbD_ofNat,hi,decide_true,Bool.true_and,
        GrandDAGScan.bits] using congrFun h ⟨i,hi⟩
    have hd := congrArg (grandDecode n) he
    simpa only [grandDecode_encode m hN,Option.some.injEq] using hd
  ext a d
  simp [CountTree.stateColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

/-- Original finite source states are injected into the actual input register;
the dimension-free error is retained after this genuine encoding. -/
theorem encoded_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (g : GrandDAGBlock m (Fin (slots p*c))) (n b : ℕ) (hN : n≤2^m)
    (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (width g b hb) (word g b hb)*(inputColumns g b hb*CountTree.stateColumns m n)-
      idealOutput g b hb*CountTree.stateColumns m n) ⊗ₖ (1 : Matrix R R ℂ))‖≤
        12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  have hS := isometry_norm_le (stateColumns_gram m n hN)
  have hSr : ‖CountTree.stateColumns m n ⊗ₖ (1 : Matrix R R ℂ)‖≤1 :=
    (l2_norm_kronecker_le _ _).trans ((mul_le_mul hS hI (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hf : finiteCodeWordMatrix (width g b hb) (word g b hb)*(inputColumns g b hb*CountTree.stateColumns m n)-
      idealOutput g b hb*CountTree.stateColumns m n=
      (finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb)*
        CountTree.stateColumns m n := by
    rw [Matrix.sub_mul,Matrix.mul_assoc]
  rw [hf]
  have hK : ((finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb)*
        CountTree.stateColumns m n) ⊗ₖ (1 : Matrix R R ℂ)=
      ((finiteCodeWordMatrix (width g b hb) (word g b hb)*inputColumns g b hb-idealOutput g b hb) ⊗ₖ
        (1 : Matrix R R ℂ))*(CountTree.stateColumns m n ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hK]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hSr).trans (whole_reference_error g b hb hb2))

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCountWord
