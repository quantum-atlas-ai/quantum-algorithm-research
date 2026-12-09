import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredEightIdeal
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredEightTransfer
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The same actual eight-leaf word on a shared RR core, including two paid
selector/target transfers. The physical operator error retains every failure
row, arbitrary bank/target coherences, and every finite reference. Identification
with normalized leaf amplitudes is a separate preparation consumer. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredEightDepth
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredEight RegisteredEightTransfer
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator

private theorem contraction {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Matrix I J ℂ) (hF : F.conjTranspose*F=1) : ‖F‖≤1 := by
  have hp : IsStarProjection (1 : Matrix J J ℂ) := by rw [isStarProjection_iff']; simp
  have hn : ‖F‖*‖F‖≤1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hF]
    exact IsStarProjection.norm_le _ hp
  nlinarith [norm_nonneg F]

private theorem context_sum {n k : ℕ} {I : Type} [Fintype I] (bg : Reg (n+k))
    (ψ : I → Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (RegisteredTree.frontWires n k) bg (∑ i, ψ i)=
      ∑ i, wireContextEmbed (RegisteredTree.frontWires n k) bg (ψ i) := by
  simp only [wireContextEmbed,Finset.sum_apply,Finset.sum_smul]
  exact Finset.sum_comm
private theorem context_smul {n k : ℕ} (bg : Reg (n+k)) (a : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (RegisteredTree.frontWires n k) bg (a • ψ)=
      a • wireContextEmbed (RegisteredTree.frontWires n k) bg ψ := by
  simp [wireContextEmbed,Finset.smul_sum,smul_smul]
private theorem zero_context (n k : ℕ) (s : Reg n) :
    wireContextExtend (RegisteredTree.frontWires n k) (append (fun _=>false) (fun _=>false)) s=
      append s (fun _=>false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change wireContextExtend (RegisteredTree.frontWires n k) _ s
      ((RegisteredTree.frontWires n k) j)=_
    rw [(wire_context_extend _ _ _ _).1,append_left]
  · have hn : ¬∃ a, (RegisteredTree.frontWires n k) a=Fin.natAdd n j := by
      rintro ⟨a,ha⟩
      have hv:=congrArg Fin.val ha
      have hi:=a.isLt
      change a.val=n+j.val at hv
      omega
    rw [(wire_context_extend _ _ _ _).2.1 s _ hn,append_right,append_right]
private theorem extension_context (n k : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (RegisteredTree.frontWires n k) (append (fun _=>false) (fun _=>false)) ψ=
      zeroExtension n k *ᵥ ψ := by
  conv_lhs => rw [state_ket_expansion ψ]
  conv_rhs => rw [state_ket_expansion ψ]
  simp only [context_sum,context_smul,Matrix.mulVec_sum,Matrix.mulVec_smul,
    wire_context_ket,zero_context,zeroExtension_ket]
private theorem word_extension (n k : ℕ) (gs : List FiniteGateCode)
    (hg : finiteWordLegal n gs=true) :
    finiteCodeWordMatrix (n+k) gs*zeroExtension n k=
      zeroExtension n k*finiteCodeWordMatrix n gs := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro s
  have h:=RegisteredTree.word_context n k gs hg (append (fun _=>false) (fun _=>false)) (Qatlib.Foundations.PureStateMath.Ket s)
  simpa only [extension_context,ApplyGate,Matrix.mulVec_mulVec] using h

noncomputable def stage (c b : ℕ) (hb : 0<b) (i : Fin 3) :=
  finiteCodeWordMatrix (width c b hb) (RegisteredEightLayer.word c b hb i)
noncomputable def ideal (c : ℕ) :=
  RegisteredEightIdeal.rotation c 2*actionMatrix c 1*RegisteredEightIdeal.rotation c 1*
    actionMatrix c 0*RegisteredEightIdeal.rotation c 0

theorem stage_error (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) (i : Fin 3) :
    ‖stage c b hb i*E c b hb-E c b hb*RegisteredEightIdeal.rotation c i‖≤
      12/((2^b : ℕ) : ℝ) := by
  have hf : stage c b hb i*E c b hb-E c b hb*RegisteredEightIdeal.rotation c i=
      zeroExtension (RegisteredEightLayer.width c b hb) (2*b)*
        (finiteCodeWordMatrix (RegisteredEightLayer.width c b hb) (RegisteredEightLayer.word c b hb i)*
          RegisteredEightLayer.allInputs c b hb-RegisteredEightLayer.allIdeal c b hb i) := by
    have hw := word_extension (RegisteredEightLayer.width c b hb) (2*b)
      (RegisteredEightLayer.word c b hb i) (RegisteredEightLayer.word_resources c b hb i).1
    have hleft : stage c b hb i*E c b hb=
        zeroExtension (RegisteredEightLayer.width c b hb) (2*b)*
          (finiteCodeWordMatrix (RegisteredEightLayer.width c b hb) (RegisteredEightLayer.word c b hb i)*
            RegisteredEightLayer.allInputs c b hb) := by
      calc
        _=(finiteCodeWordMatrix (RegisteredEightLayer.width c b hb+2*b)
            (RegisteredEightLayer.word c b hb i)*
            zeroExtension (RegisteredEightLayer.width c b hb) (2*b))*
            RegisteredEightLayer.allInputs c b hb := (Matrix.mul_assoc _ _ _).symm
        _=(zeroExtension (RegisteredEightLayer.width c b hb) (2*b)*
            finiteCodeWordMatrix (RegisteredEightLayer.width c b hb) (RegisteredEightLayer.word c b hb i))*
            RegisteredEightLayer.allInputs c b hb := congrArg (fun M => M*RegisteredEightLayer.allInputs c b hb) hw
        _=_ := Matrix.mul_assoc _ _ _
    rw [hleft,RegisteredEightIdeal.allIdeal_factor,Matrix.mul_sub]
    exact congrArg (fun Z : Matrix (Reg (RegisteredEightLayer.width c b hb+2*b))
      (Bool × Reg (bankWidth c)) ℂ => zeroExtension (RegisteredEightLayer.width c b hb) (2*b)*
      (finiteCodeWordMatrix (RegisteredEightLayer.width c b hb) (RegisteredEightLayer.word c b hb i)*
        RegisteredEightLayer.allInputs c b hb)-Z)
      (Matrix.mul_assoc (zeroExtension (RegisteredEightLayer.width c b hb) (2*b))
        (RegisteredEightLayer.allInputs c b hb) (RegisteredEightIdeal.rotation c i))
  rw [hf]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      (contraction _ (zeroExtension_gram _ _)))).trans
        (RegisteredEightLayer.error_bound c b hb hb2 i)

private theorem compose_error {P V : Type} [Fintype P] [Fintype V] [DecidableEq P] [DecidableEq V]
    (F G : Matrix P P ℂ) (S T : Matrix V V ℂ) (J : Matrix P V ℂ) (δ ε : ℝ)
    (hF : ‖F‖≤1) (hT : ‖T‖≤1)
    (hFJ : ‖F*J-J*S‖≤δ) (hGJ : ‖G*J-J*T‖≤ε) :
    ‖F*G*J-J*(S*T)‖≤ε+δ := by
  have hf : F*G*J-J*(S*T)=F*(G*J-J*T)+(F*J-J*S)*T := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [hf]
  apply (norm_add_le _ _).trans
  exact add_le_add
    (((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hF)).trans hGJ)
    (((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)).trans hFJ)

theorem three_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (width c b hb) (threeWord c b hb)*E c b hb-
      E c b hb*ideal c) ⊗ₖ (1 : Matrix R R ℂ))‖≤36/((2^b : ℕ) : ℝ) := by
  let U := stage c b hb
  let T := fun i : Fin 2 => finiteCodeWordMatrix (width c b hb) (transferWord c b hb i)
  let S := RegisteredEightIdeal.rotation c
  let A := actionMatrix c
  let δ : ℝ := 12/((2^b : ℕ) : ℝ)
  have hU (i : Fin 3) : ‖U i‖≤1 := by
    have hl:=RegisteredTree.word_legal (n:=RegisteredEightLayer.width c b hb) (k:=2*b) _
      (RegisteredEightLayer.word_resources c b hb i).1
    exact contraction _ (Matrix.mem_unitaryGroup_iff'.mp
      (finite_code_word_determinant_invariant _ _ hl).1)
  have hT (i : Fin 2) : ‖T i‖≤1 :=
    contraction _ (Matrix.mem_unitaryGroup_iff'.mp
      (finite_code_word_determinant_invariant _ _ (transfer_resources c b hb i).1).1)
  have hS (i : Fin 3) : ‖S i‖≤1 :=
    contraction _ (Matrix.mem_unitaryGroup_iff'.mp (RegisteredEightIdeal.rotation_unitary c i))
  have hA (i : Fin 2) : ‖A i‖≤1 := contraction _ (actionMatrix_gram c i)
  have mul_contraction {I : Type} [Fintype I] [DecidableEq I]
      (X Y : Matrix I I ℂ) (hX : ‖X‖≤1) (hY : ‖Y‖≤1) : ‖X*Y‖≤1 :=
    (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hX hY (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hstage (i : Fin 3) : ‖U i*E c b hb-E c b hb*S i‖≤δ :=
    stage_error c b hb hb2 i
  have hstep (i : Fin 2) (j : Fin 3) :
      ‖(U j*T i)*E c b hb-E c b hb*(S j*A i)‖≤δ := by
    have hf : (U j*T i)*E c b hb-E c b hb*(S j*A i)=
        (U j*E c b hb-E c b hb*S j)*A i := by
      simp only [Matrix.sub_mul,Matrix.mul_assoc]
      change U j*(finiteCodeWordMatrix (width c b hb) (transferWord c b hb i)*E c b hb)-
        E c b hb*(S j*A i)=_
      rw [transfer_E]
    rw [hf]
    exact ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hA i))).trans (hstage j)
  have h01 := compose_error (U 1*T 0) (U 0) (S 1*A 0) (S 0) (E c b hb) δ δ
    (mul_contraction _ _ (hU 1) (hT 0)) (hS 0) (hstep 0 1) (hstage 0)
  have h012 := compose_error (U 2*T 1) ((U 1*T 0)*U 0)
    (S 2*A 1) ((S 1*A 0)*S 0) (E c b hb) δ (δ+δ)
    (mul_contraction _ _ (hU 2) (hT 1))
    (mul_contraction _ _ (mul_contraction _ _ (hS 1) (hA 0)) (hS 0)) (hstep 1 2) h01
  have hbase : ‖finiteCodeWordMatrix (width c b hb) (threeWord c b hb)*E c b hb-
      E c b hb*ideal c‖≤36/((2^b : ℕ) : ℝ) := by
    have hn : (δ+δ)+δ=36/((2^b : ℕ) : ℝ) := by dsimp [δ]; ring
    simpa only [threeWord,finiteWordMatrix_append,ideal,Matrix.mul_assoc,hn,U,T,S,A,stage] using h012
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  exact (l2_norm_kronecker_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hI).trans hbase)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredEightDepth
