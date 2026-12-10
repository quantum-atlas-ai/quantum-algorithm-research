import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredOAA
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate
/-! Uniform coherent-parameter error for the actual registered OAA word.
All legal original unsigned encodings remain distinct physical sectors,
even when they represent the same rational probability. Auxiliary inputs
start zero; output includes every physical row and every failure amplitude.
The proof adds no gates and makes no output-support assumption. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredFrame
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredArithmetic
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
attribute [local irreducible] arithmetic width full

def rawSlot (w b : ℕ) (hb : 0<b) (i : Fin (2*w)) : Fin (width w b hb) :=
  ⟨i.val,by have hi:=i.isLt; unfold width sourceSize tailSize; omega⟩

theorem pack_raw (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) (i : Fin (2*w)) : pack w b hb x z y t (rawSlot w b hb i)=x i := by
  change (if h : i.val<sourceSize w b hb then _ else _) = x i
  rw [dif_pos (by have hi:=i.isLt; unfold sourceSize; omega)]
  simp [booleanDAGInput,rawSlot,i.isLt]

def LegalRaw (w : ℕ) := {x : Reg (2*w) //
  0<booleanWordLSBValue w (booleanWordAdderRight w x) ∧
  booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)}

noncomputable instance (w : ℕ) : Fintype (LegalRaw w) := inferInstanceAs (Fintype {x : Reg (2*w) // 0<booleanWordLSBValue w (booleanWordAdderRight w x) ∧ booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)})

noncomputable def jointColumns (w b : ℕ) (hb : 0<b) :
    Matrix (Reg (width w b hb)) ((Reg b × Bool) × LegalRaw w) ℂ :=
  fun r v => if r=pack w b hb v.2.val (fun _ => false) v.1.1 v.1.2 then 1 else 0

theorem jointColumns_gram (w b : ℕ) (hb : 0<b) :
    (jointColumns w b hb).conjTranspose*jointColumns w b hb=1 := by
  have hf : Function.Injective (fun v : (Reg b × Bool) × LegalRaw w =>
      pack w b hb v.2.val (fun _ => false) v.1.1 v.1.2) := by
    intro v u h
    dsimp only at h
    have hx : v.2=u.2 := by
      apply Subtype.ext
      funext i
      simpa only [pack_raw] using congrArg (fun r => r (rawSlot w b hb i)) h
    apply Prod.ext
    · have he := h
      rw [hx] at he
      exact pack_injective w b hb u.2.val (fun _ => false) he
    · exact hx
  ext a c
  simp [jointColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

noncomputable def zeroColumns (b : ℕ) : Matrix (Reg b × Bool) Bool ℂ :=
  fun v t => if v=((fun _ => false),t) then 1 else 0

theorem zeroColumns_ket (b : ℕ) (t : Bool) :
    zeroColumns b *ᵥ Qatlib.Foundations.PureStateMath.Ket t=Qatlib.Foundations.PureStateMath.Ket ((fun _ => false),t) := by
  funext r
  simp [zeroColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem input_factor (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    inputColumns w b hb x=columns w b hb x (fun _ => false)*zeroColumns b := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro t
  rw [← Matrix.mulVec_mulVec,zeroColumns_ket,columns_ket,inputColumns_ket]

noncomputable def targetModel (b : ℕ) (U : Matrix Bool Bool ℂ) : Matrix (Reg b × Bool) (Reg b × Bool) ℂ :=
  fun r v => if r.1=v.1 then U r.2 v.2 else 0

theorem targetModel_ket (b : ℕ) (U : Matrix Bool Bool ℂ) (v : Reg b × Bool) :
    targetModel b U *ᵥ Qatlib.Foundations.PureStateMath.Ket v=U false v.2 • Qatlib.Foundations.PureStateMath.Ket (v.1,false)+U true v.2 • Qatlib.Foundations.PureStateMath.Ket (v.1,true) := by
  funext r
  simp only [mulVec_ket_apply,targetModel,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]
  rcases r with ⟨r,t⟩
  cases t <;> simp [Prod.ext_iff]

theorem target_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (U : Matrix Bool Bool ℂ) :
    wireGate (width w b hb) (target w b hb) U*columns w b hb x (fun _ => false)=
      columns w b hb x (fun _ => false)*targetModel b U := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,columns_ket,targetModel_ket,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,columns_ket,columns_ket]
  simpa only [ApplyGate,pack_target,pack_update_target] using
    applyGate_wireGate_ket (width w b hb) (target w b hb) U (pack w b hb x (fun _ => false) v.1 v.2)

noncomputable def idealRotation (w : ℕ) (x : Reg (2*w)) : Matrix Bool Bool ℂ :=
  Dyadic.realRotation (Dyadic.signedRoot false (1-probability w x)) (Dyadic.signedRoot false (probability w x))
noncomputable def physicalError (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    Matrix (Reg (width w b hb)) Bool ℂ :=
  (finiteCodeWordMatrix (width w b hb) (full w b hb)-
    wireGate (width w b hb) (target w b hb) (idealRotation w x))*inputColumns w b hb x
noncomputable def smallError (w b : ℕ) (_hb : 0<b) (x : Reg (2*w)) : Matrix (Reg b × Bool) Bool ℂ :=
  (smallOAA b (smallBlock b (probability w x))-targetModel b (idealRotation w x))*zeroColumns b

theorem error_factor (w b : ℕ) (hb : 0<b) (x : LegalRaw w) :
    physicalError w b hb x.val=columns w b hb x.val (fun _ => false)*smallError w b hb x.val := by
  unfold physicalError smallError
  rw [input_factor,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    full_columns w b hb x.val x.property.1 x.property.2,target_columns]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

private theorem contraction {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Matrix I J ℂ) (hF : F.conjTranspose*F=1) : ‖F‖≤1 := by
  have hp : IsStarProjection (1 : Matrix J J ℂ) := by rw [isStarProjection_iff']; simp
  have hn : ‖F‖*‖F‖≤1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hF]
    exact IsStarProjection.norm_le _ hp
  nlinarith [norm_nonneg F]

theorem smallError_bound (w b : ℕ) (hb : 0<b) (hb2 : 2≤b) (x : LegalRaw w) :
    ‖smallError w b hb x.val‖≤12/((2^b : ℕ) : ℝ) := by
  have h := full_reference_error (R:=Unit) w b hb hb2 x.val x.property.1 x.property.2
  change ‖physicalError w b hb x.val ⊗ₖ (1 : Matrix Unit Unit ℂ)‖≤_ at h
  rw [l2_norm_kronecker,norm_one,mul_one] at h
  have he : smallError w b hb x.val=(columns w b hb x.val (fun _ => false)).conjTranspose*
      physicalError w b hb x.val := by
    rw [error_factor,← Matrix.mul_assoc,columns_gram,Matrix.one_mul]
  rw [he]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by rw [Matrix.l2_opNorm_conjTranspose]; exact contraction _ (columns_gram w b hb x.val _))).trans h)

private theorem block_slice {X I O : Type} [Fintype X] [DecidableEq X] [Fintype I]
    (D : X → Matrix O I ℂ) (v : Qatlib.Foundations.PureStateMath.QState (I × X)) (o : O) (x : X) :
    (Matrix.blockDiagonal D *ᵥ v) (o,x)=(D x *ᵥ (fun i => v (i,x))) o := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,ite_mul]

private theorem block_bound {X I O : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (D : X → Matrix O I ℂ) (C : ℝ) (hC : 0≤C) (hD : ∀ x, ‖D x‖≤C) :
    ‖Matrix.blockDiagonal D‖≤C := by
  apply l2_opNorm_le_of_mulVec_le hC
  intro v
  have hs : (∑ r, ‖(Matrix.blockDiagonal D *ᵥ v) r‖^2)≤C^2*∑ r, ‖v r‖^2 := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := (l2_norm_mulVec_fromVec_le (D x) (fun i => v (i,x))).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,norm_toEuclidean_fromVec_sq,norm_toEuclidean_fromVec_sq] at hsq
    simpa only [block_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq,← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  nlinarith [hs]

noncomputable def allInputs (w b : ℕ) (hb : 0<b) : Matrix (Reg (width w b hb)) (Bool × LegalRaw w) ℂ :=
  fun r v => inputColumns w b hb v.2.val r v.1
noncomputable def allIdeal (w b : ℕ) (hb : 0<b) : Matrix (Reg (width w b hb)) (Bool × LegalRaw w) ℂ :=
  fun r v => (wireGate (width w b hb) (target w b hb) (idealRotation w v.2.val)*inputColumns w b hb v.2.val) r v.1

/-- Every legal raw encoding and target column is represented exactly once. -/
theorem allInputs_gram (w b : ℕ) (hb : 0<b) :
    (allInputs w b hb).conjTranspose*allInputs w b hb=1 := by
  have hf : Function.Injective (fun v : Bool × LegalRaw w =>
      pack w b hb v.2.val (fun _ => false) (fun _ => false) v.1) := by
    intro v u h
    dsimp only at h
    apply Prod.ext
    · simpa only [pack_target] using congrArg (fun r => r (target w b hb)) h
    · apply Subtype.ext
      funext i
      simpa only [pack_raw] using congrArg (fun r => r (rawSlot w b hb i)) h
  ext a c
  simp [allInputs,inputColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

theorem allError_factor (w b : ℕ) (hb : 0<b) :
    finiteCodeWordMatrix (width w b hb) (full w b hb)*allInputs w b hb-allIdeal w b hb=
      jointColumns w b hb*Matrix.blockDiagonal (fun x : LegalRaw w => smallError w b hb x.val) := by
  ext r v
  have hf := congrFun (congrFun (error_factor w b hb v.2) r) v.1
  simpa [physicalError,allInputs,allIdeal,jointColumns,columns,Matrix.sub_mul,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.blockDiagonal_apply,mul_ite,sub_mul,Finset.sum_sub_distrib] using hf

theorem all_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (w b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (width w b hb) (full w b hb)*allInputs w b hb-allIdeal w b hb) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤12/((2^b : ℕ) : ℝ) := by
  have he := contraction (jointColumns w b hb) (jointColumns_gram w b hb)
  have hd := block_bound (fun x : LegalRaw w => smallError w b hb x.val)
    (12/((2^b : ℕ) : ℝ)) (by positivity) (smallError_bound w b hb hb2)
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  rw [allError_factor]
  calc
    _ ≤ ‖jointColumns w b hb*Matrix.blockDiagonal (fun x : LegalRaw w => smallError w b hb x.val)‖*
        ‖(1 : Matrix R R ℂ)‖ := l2_norm_kronecker_le _ _
    _ ≤ ‖jointColumns w b hb*Matrix.blockDiagonal (fun x : LegalRaw w => smallError w b hb x.val)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hI
    _ ≤ ‖Matrix.blockDiagonal (fun x : LegalRaw w => smallError w b hb x.val)‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
    _ ≤ _ := hd
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredFrame
