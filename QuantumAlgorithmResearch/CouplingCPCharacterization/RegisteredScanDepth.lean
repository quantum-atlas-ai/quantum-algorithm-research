import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanIdeal
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTransfer
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError

/-! Arbitrary positive depth on one actual RR core. Only the target is moved
between stages; actual selector failures remain in the core. Their previous
error is transported by a full-space unitary, rather than assuming cleanup.
The ideal anchor alone has zero selectors. No selector spill is allocated. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDepth
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

private theorem contraction {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Matrix I J ℂ) (hF : F.conjTranspose*F=1) : ‖F‖≤1 := by
  have hp : IsStarProjection (1 : Matrix J J ℂ) := by rw [isStarProjection_iff']; simp
  have hn : ‖F‖*‖F‖≤1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hF]
    exact IsStarProjection.norm_le _ hp
  nlinarith [norm_nonneg F]
private theorem mul_bound {I : Type} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) (hX : ‖X‖≤1) (hY : ‖Y‖≤1) : ‖X*Y‖≤1 :=
  (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hX hY (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
private theorem word_bound (n : ℕ) (gs : List FiniteGateCode) (hg : finiteWordLegal n gs=true) :
    ‖finiteCodeWordMatrix n gs‖≤1 :=
  contraction _ (Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant n gs hg).1)

def block (c p b : ℕ) (hb : 0<b) (i : Fin p) : List FiniteGateCode :=
  RegisteredScanTransfer.transferWord c p b hb i++RegisteredScanLayer.word c p b hb i.succ
noncomputable def localIdeal (c p : ℕ) (i : Fin p) :=
  RegisteredScanIdeal.rotation c p i.succ*RegisteredScanTransfer.actionMatrix c p i

def wordFrom (c p b : ℕ) (hb : 0<b) (ws : List FiniteGateCode) : List (Fin p) → List FiniteGateCode
  | [] => ws
  | i :: js => wordFrom c p b hb (ws++block c p b hb i) js
noncomputable def idealFrom (c p : ℕ)
    (V : Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ) :
    List (Fin p) → Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ
  | [] => V
  | i :: js => idealFrom c p (localIdeal c p i*V) js
def treeWord (c p b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  wordFrom c p b hb (RegisteredScanLayer.word c p b hb 0) (List.finRange p)
noncomputable def treeIdeal (c p : ℕ) :=
  idealFrom c p (RegisteredScanIdeal.rotation c p 0) (List.finRange p)

theorem block_legal (c p b : ℕ) (hb : 0<b) (i : Fin p) :
    finiteWordLegal (RegisteredScanLayer.width c p b hb) (block c p b hb i)=true := by
  simpa only [block,finiteWordLegal,List.all_append,Bool.and_eq_true] using
    ⟨(RegisteredScanTransfer.transfer_resources c p b hb i).1,
      (RegisteredScanLayer.word_resources c p b hb i.succ).1⟩
theorem localIdeal_bound (c p : ℕ) (i : Fin p) : ‖localIdeal c p i‖≤1 :=
  mul_bound _ _
    (contraction _ (Matrix.mem_unitaryGroup_iff'.mp (RegisteredScanIdeal.rotation_unitary c p i.succ)))
    (contraction _ (RegisteredScanTransfer.actionMatrix_gram c p i))

theorem block_error (c p b : ℕ) (hb : 0<b) (hb2 : 2≤b) (i : Fin p) :
    ‖finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (block c p b hb i)*
      RegisteredScanLayer.allInputs c p b hb-
      RegisteredScanLayer.allInputs c p b hb*localIdeal c p i‖≤12/((2^b : ℕ) : ℝ) := by
  have hf : finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (block c p b hb i)*
        RegisteredScanLayer.allInputs c p b hb-
        RegisteredScanLayer.allInputs c p b hb*localIdeal c p i=
      (finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (RegisteredScanLayer.word c p b hb i.succ)*
        RegisteredScanLayer.allInputs c p b hb-
        RegisteredScanLayer.allInputs c p b hb*RegisteredScanIdeal.rotation c p i.succ)*
          RegisteredScanTransfer.actionMatrix c p i := by
    simp only [block,finiteWordMatrix_append,localIdeal,Matrix.sub_mul,Matrix.mul_assoc]
    rw [RegisteredScanTransfer.transfer_E]
  rw [hf]
  have h := RegisteredScanLayer.error_bound c p b hb hb2 i.succ
  rw [RegisteredScanIdeal.allIdeal_factor] at h
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _)
      (contraction _ (RegisteredScanTransfer.actionMatrix_gram c p i)))).trans h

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

theorem loop_error (c p b : ℕ) (hb : 0<b) (hb2 : 2≤b) (js : List (Fin p))
    (ws : List FiniteGateCode)
    (V : Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ) (C : ℝ)
    (hV : ‖V‖≤1)
    (hErr : ‖finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) ws*
      RegisteredScanLayer.allInputs c p b hb-RegisteredScanLayer.allInputs c p b hb*V‖≤C) :
    ‖finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (wordFrom c p b hb ws js)*
      RegisteredScanLayer.allInputs c p b hb-
      RegisteredScanLayer.allInputs c p b hb*idealFrom c p V js‖≤
        C+(js.length : ℝ)*(12/((2^b : ℕ) : ℝ)) := by
  induction js generalizing ws V C with
  | nil => simpa only [wordFrom,idealFrom,List.length_nil,Nat.cast_zero,zero_mul,add_zero] using hErr
  | cons i js ih =>
    have hs := compose_error
      (finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (block c p b hb i))
      (finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) ws)
      (localIdeal c p i) V (RegisteredScanLayer.allInputs c p b hb)
      (12/((2^b : ℕ) : ℝ)) C (word_bound _ _ (block_legal c p b hb i)) hV
      (block_error c p b hb hb2 i) hErr
    have hs' : ‖finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (ws++block c p b hb i)*
        RegisteredScanLayer.allInputs c p b hb-
        RegisteredScanLayer.allInputs c p b hb*(localIdeal c p i*V)‖≤C+12/((2^b : ℕ) : ℝ) := by
      simpa only [finiteWordMatrix_append] using hs
    have hi := ih (ws++block c p b hb i) (localIdeal c p i*V) (C+12/((2^b : ℕ) : ℝ))
      (mul_bound _ _ (localIdeal_bound c p i) hV) hs'
    calc
      _ ≤ (C+12/((2^b : ℕ) : ℝ))+(js.length : ℝ)*(12/((2^b : ℕ) : ℝ)) := hi
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

/-- The base operator estimate, retaining every physical output row. -/
theorem tree_error (c p b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (treeWord c p b hb)*
      RegisteredScanLayer.allInputs c p b hb-RegisteredScanLayer.allInputs c p b hb*treeIdeal c p‖≤
        12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  have he := RegisteredScanLayer.error_bound c p b hb hb2 0
  rw [RegisteredScanIdeal.allIdeal_factor] at he
  have hl := loop_error c p b hb hb2 (List.finRange p) (RegisteredScanLayer.word c p b hb 0)
    (RegisteredScanIdeal.rotation c p 0) (12/((2^b : ℕ) : ℝ))
    (contraction _ (Matrix.mem_unitaryGroup_iff'.mp (RegisteredScanIdeal.rotation_unitary c p 0))) he
  have hn : 12/((2^b : ℕ) : ℝ)+(p : ℝ)*(12/((2^b : ℕ) : ℝ))=
      12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by push_cast; ring
  simpa only [treeWord,treeIdeal,List.length_finRange,hn] using hl

/-- Arbitrary positive height p+1, all bank/target inputs, every finite reference.
The input alone has zero selector work. Every actual dirty selector row remains. -/
theorem tree_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (c p b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (treeWord c p b hb)*
      RegisteredScanLayer.allInputs c p b hb-
      RegisteredScanLayer.allInputs c p b hb*treeIdeal c p) ⊗ₖ (1 : Matrix R R ℂ))‖≤
        12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  exact (l2_norm_kronecker_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hI).trans (tree_error c p b hb hb2))

theorem wordFrom_legal (c p b : ℕ) (hb : 0<b) (js : List (Fin p)) (ws : List FiniteGateCode)
    (hws : finiteWordLegal (RegisteredScanLayer.width c p b hb) ws=true) :
    finiteWordLegal (RegisteredScanLayer.width c p b hb) (wordFrom c p b hb ws js)=true := by
  induction js generalizing ws with
  | nil => exact hws
  | cons i js ih =>
    apply ih
    simpa only [finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨hws,block_legal c p b hb i⟩
theorem wordFrom_length (c p b : ℕ) (hb : 0<b) (js : List (Fin p)) (ws : List FiniteGateCode) :
    (wordFrom c p b hb ws js).length=ws.length+(js.map (fun i => (block c p b hb i).length)).sum := by
  induction js generalizing ws with
  | nil => simp [wordFrom]
  | cons i js ih => simp [wordFrom,ih,List.length_append,Nat.add_assoc]
theorem tree_resources (c p b : ℕ) (hb : 0<b) :
    finiteWordLegal (RegisteredScanLayer.width c p b hb) (treeWord c p b hb)=true ∧
    QueryCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb) (treeWord c p b hb))=0 ∧
    GateCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb) (treeWord c p b hb))=(treeWord c p b hb).length ∧
    (treeWord c p b hb).length=(RegisteredScanLayer.word c p b hb 0).length+
      ((List.finRange p).map (fun i => 2+(RegisteredScanLayer.word c p b hb i.succ).length)).sum := by
  refine ⟨wordFrom_legal c p b hb (List.finRange p) (RegisteredScanLayer.word c p b hb 0)
      (RegisteredScanLayer.word_resources c p b hb 0).1,
    (finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,?_⟩
  rw [treeWord,wordFrom_length]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [block,List.length_append,(RegisteredScanTransfer.transfer_resources c p b hb i).2]

/-- A common upper bound, not an assertion that lowered stage lengths agree. -/
def stageGateBound (c p b : ℕ) : ℕ :=
  2*(30*RegisteredScanChooser.nodeCount c p+2*massWidth c p)+
    2*(30*(256*b*(massWidth c p+b+3)^2+10*massWidth c p+65*b+65)+5*b+3)+
    3*(2400*(b+1)+736)+134*b+78

theorem stage_length_le (c p b : ℕ) (hb : 0<b) (i : Fin (p+1)) :
    (RegisteredScanLayer.word c p b hb i).length≤ stageGateBound c p b :=
  (RegisteredScanLayer.word_resources c p b hb i).2.2.2.2

theorem wordFrom_length_le (c p b : ℕ) (hb : 0<b) (js : List (Fin p))
    (ws : List FiniteGateCode) :
    (wordFrom c p b hb ws js).length≤ws.length+js.length*(2+stageGateBound c p b) := by
  induction js generalizing ws with
  | nil => simp [wordFrom]
  | cons i js ih =>
    have hi := ih (ws++block c p b hb i)
    have hb' : (block c p b hb i).length≤2+stageGateBound c p b := by
      rw [block,List.length_append,(RegisteredScanTransfer.transfer_resources c p b hb i).2]
      exact Nat.add_le_add_left (stage_length_le c p b hb i.succ) 2
    simp only [List.length_append] at hi
    change (wordFrom c p b hb (ws++block c p b hb i) js).length≤_
    calc
      _ ≤ ws.length+(block c p b hb i).length+js.length*(2+stageGateBound c p b) := hi
      _ ≤ ws.length+(2+stageGateBound c p b)+js.length*(2+stageGateBound c p b) := by omega
      _ = _ := by simp only [List.length_cons]; ring

/-- The same emitted word pays every stage load/inverse, RR middle and 2p CX. -/
theorem tree_gate_bound (c p b : ℕ) (hb : 0<b) :
    GateCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb) (treeWord c p b hb))≤
      (p+1)*stageGateBound c p b+2*p := by
  rw [(finiteCodeCircuit_counts _ _).2]
  have hl := wordFrom_length_le c p b hb (List.finRange p) (RegisteredScanLayer.word c p b hb 0)
  simp only [List.length_finRange] at hl
  change (wordFrom c p b hb (RegisteredScanLayer.word c p b hb 0) (List.finRange p)).length≤_
  have hs := stage_length_le c p b hb 0
  nlinarith

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDepth
