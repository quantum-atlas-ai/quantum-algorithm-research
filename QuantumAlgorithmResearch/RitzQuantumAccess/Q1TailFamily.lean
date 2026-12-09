import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamilyData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrix
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-!
# Distinct raw prefixes share one actual matrix-access circuit

The full raw-input diagonal corner supplies all cross-prefix zero entries.
The unchanged row and swap preparations act on every family column.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
private abbrev tfI := Fin 2 × Fin 2
private abbrev tfJ := tfI × tfI
private abbrev tfE (M m : ℕ) (p : BooleanDAGWord (M+4) m) := q1TailMatrixLabelInject M m p
private def tfB (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :=
  q1ComputedMeanInput p (q1TailInput M s (fun _ => false))
private def tfX_SINGLE (M : ℕ) (s : Reg M) (j : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Reg (M+4) :=
  q1TailInput M s (q1FormedEntryBits j.1 j.2)
private theorem tf_at (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M)
    (i k : Fin 2 × Fin 2) (j : Fin 4) :
    q1ComputedMeanInput p (q1TailInput M s (q1FormedEntryBits i k)) ((tfE M m p) j) = q1FormedEntryBits i k j := by
  change (if hj : M+j.val < M+4 then q1TailInput M s (q1FormedEntryBits i k) ⟨M+j.val,hj⟩ else false) = _
  have hj := j.isLt
  have hn : ¬M+j.val < M := by omega
  simp (disch := omega) [q1TailInput,hn]
private theorem tf_input (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) (i k : Fin 2 × Fin 2) :
    q1EntryLabelInput (tfE M m p) (tfB M m p s) i k = q1ComputedMeanInput p (q1TailInput M s (q1FormedEntryBits i k)) := by
  funext j
  by_cases hj : ∃ t, (tfE M m p) t=j
  · obtain ⟨t,rfl⟩ := hj
    rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).1,tf_at]
  · rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).2.1 _ j hj]
    by_cases hm : j.val < M+4
    · have hb : j.val < M := by
        by_contra hn
        let t : Fin 4 := ⟨j.val-M,by omega⟩
        apply hj
        refine ⟨t,?_⟩
        apply Fin.ext
        change M+(j.val-M)=j.val
        omega
      simp [tfB,q1ComputedMeanInput,q1TailInput,hm,hb]
    · simp [tfB,q1ComputedMeanInput,hm]
private theorem tf_inj (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) : Function.Injective (tfX_SINGLE M s) := by
  intro j k h
  apply @q1_entry_label_input_injective (q1ComputedMeanWires p) (tfE M m p) (tfB M m p s) j k
  simp only [tf_input]
  exact congrArg (q1ComputedMeanInput p) h

private def tfX {A : Type*} (M : ℕ) (s : A → Reg M) (j : tfJ × A) : Reg (M+4) :=
  tfX_SINGLE M (s j.2) j.1
private theorem tf_raw_inj {A : Type*} (M m : ℕ) (p : BooleanDAGWord (M+4) m)
    (s : A → Reg M) (hs : Function.Injective s) : Function.Injective (tfX M s) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ h
  have hab : a=b := hs (by
    funext u
    have hu := congrFun h ⟨u.val,by have := u.isLt; omega⟩
    simpa only [tfX,tfX_SINGLE,q1TailInput,dif_pos u.isLt] using hu)
  subst b
  exact Prod.ext (tf_inj M m p (s a) h) rfl
private theorem tf_mean_input_inj {M m : ℕ} (p : BooleanDAGWord M m) :
    Function.Injective (q1ComputedMeanInput p) := by
  intro x y h
  funext i
  have hi := congrFun h ⟨i.val,by have := i.isLt; dsimp only [q1ComputedMeanWires]; omega⟩
  simpa only [q1ComputedMeanInput,dif_pos i.isLt] using hi
private noncomputable def tfJoint {A : Type*} (M m : ℕ) (p : BooleanDAGWord (M+4) m)
    (s : A → Reg M) (j : tfJ × A) : Reg (q1ComputedMeanWires p) :=
  q1EntryLabelInput (tfE M m p) (tfB M m p (s j.2)) j.1.1 j.1.2
private theorem tf_joint_inj {A : Type*} (M m : ℕ) (p : BooleanDAGWord (M+4) m)
    (s : A → Reg M) (hs : Function.Injective s) : Function.Injective (tfJoint M m p s) := by
  intro j k h
  apply tf_raw_inj M m p s hs
  apply tf_mean_input_inj p
  simpa only [tfJoint,tf_input,tfX,tfX_SINGLE] using h
private noncomputable def tfLabel {A : Type*} (M m : ℕ) (p : BooleanDAGWord (M+4) m)
    (s : A → Reg M) : Matrix (Reg (q1ComputedMeanWires p)) (tfJ × A) ℂ :=
  fun x j => q1EntryLabelFrame (tfE M m p) (tfB M m p (s j.2)) x j.1
private theorem tf_family_entry {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) (hs : Function.Injective s) :
    (tfLabel M m p s)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * tfLabel M m p s =
      Matrix.blockDiagonal (fun a => Matrix.diagonal (fun j : tfJ => q1TailMatrixSignal M m p (s a) j.1 j.2)) := by
  ext j k
  have hr := congrFun (congrFun (q1_computed_mean_corner _ _ p) (tfX M s j)) (tfX M s k)
  simp only [Matrix.diagonal_apply,(tf_raw_inj M m p s hs).eq_iff] at hr
  rw [Matrix.blockDiagonal_diagonal]
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,tfLabel,q1EntryLabelFrame,tf_input,q1ComputedMeanFrame,
    Matrix.diagonal_apply,q1TailMatrixSignal,tfX,tfX_SINGLE] using hr
private theorem tf_row_legal {q : ℕ} (e : Fin 4 ↪ Fin q) : reflectionLegal (q1EntryRowSteps e) := by
  intro g hg
  simp only [q1EntryRowSteps,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl <;> exact hadamard_unitary
private theorem tf_swap_legal {q : ℕ} (e : Fin 4 ↪ Fin q) : reflectionLegal (q1EntrySwapSteps e) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact (knownSwapSteps_spec (e 0) (e 2)).1 g hg
  · exact (knownSwapSteps_spec (e 1) (e 3)).1 g hg
private theorem tf_left_legal {q : ℕ} (e : Fin 4 ↪ Fin q) : reflectionLegal (q1EntryLeftSteps e) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact tf_row_legal e g hg
  · exact tf_swap_legal e g hg

private noncomputable def tf_R : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ :=
  fun p k => if p.2=k then 1/2 else 0
private noncomputable def tf_L : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ :=
  fun p k => if p.1=k then 1/2 else 0
private theorem tf_right_coeff {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (x : Reg q) (k : Fin 2 × Fin 2) :
    (q1EntryLabelFrame e s*tf_R) x k = (1/2 : ℂ)*(∑ i : Fin 2 × Fin 2, q1EntryLabelFrame e s x (i,k)) := by
  simp only [Matrix.mul_apply,tf_R]
  rw [Fintype.sum_prod_type]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
private theorem tf_left_coeff {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (x : Reg q) (k : Fin 2 × Fin 2) :
    (q1EntryLabelFrame e s*tf_L) x k = (1/2 : ℂ)*(∑ i : Fin 2 × Fin 2, q1EntryLabelFrame e s x (k,i)) := by
  simp only [Matrix.mul_apply,tf_L]
  rw [Fintype.sum_prod_type]
  simp only [mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
private theorem tf_right_image {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) :
    reflectionProgramMatrix (q1EntryRowSteps e)*q1EntryMatrixFrame e s = q1EntryLabelFrame e s*tf_R := by
  ext x k
  rw [tf_right_coeff]
  have hb := congrFun (q1_entry_row_prepare q e s k) x
  rw [run_reflectionCompile] at hb
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,q1EntryMatrixFrame,q1EntryLabelFrame,
    ApplyGate,Qatlib.Foundations.PureStateMath.Ket,Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using hb
private theorem tf_left_prepare {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (k : Fin 2 × Fin 2) :
    Run 1 (reflectionCompile (q1EntryLeftSteps e)) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,0) k)) =
      (1/2 : ℂ) • ∑ i : Fin 2 × Fin 2, Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s k i) := by
  rw [q1EntryLeftSteps,reflectionCompile_append,run_append,q1_entry_row_prepare,
    run_reflectionCompile_smul,run_reflectionCompile_sum]
  simp only [q1_entry_swap_basis]
private theorem tf_left_image {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) :
    reflectionProgramMatrix (q1EntryLeftSteps e)*q1EntryMatrixFrame e s = q1EntryLabelFrame e s*tf_L := by
  ext x k
  rw [tf_left_coeff]
  have hb := congrFun (tf_left_prepare e s k) x
  rw [run_reflectionCompile] at hb
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,q1EntryMatrixFrame,q1EntryLabelFrame,
    ApplyGate,Qatlib.Foundations.PureStateMath.Ket,Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using hb
private theorem tf_contract (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (tf_L : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ)ᴴ *
      (Matrix.diagonal (fun p => S p.1 p.2) :
        Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) * tf_R =
      ((fun i k => S i k/4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have htwo : (starRingEnd ℂ) 2=(2:ℂ) := by
    calc
      (starRingEnd ℂ) 2 = (starRingEnd ℂ) (1+1) := congrArg _ (by norm_num)
      _ = (1+1:ℂ) := by rw [map_add,map_one]
      _ = 2 := by norm_num
  ext i k
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,tf_L,tf_R,Fintype.sum_prod_type,htwo] <;> ring


private theorem tf_family_right_image {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) :
    reflectionProgramMatrix (q1EntryRowSteps (tfE M m p))*q1TailFamilyFrame M m p s =
      tfLabel M m p s*Matrix.blockDiagonal (fun _ : A => tf_R) := by
  ext x k
  have h := congrFun (congrFun (tf_right_image (tfE M m p) (tfB M m p (s k.2))) x) k.1
  simpa [Matrix.mul_apply,q1TailFamilyFrame,q1TailMatrixFrame,tfLabel,tfE,tfB,Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type,mul_ite,mul_zero] using h
private theorem tf_family_left_image {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) :
    reflectionProgramMatrix (q1EntryLeftSteps (tfE M m p))*q1TailFamilyFrame M m p s =
      tfLabel M m p s*Matrix.blockDiagonal (fun _ : A => tf_L) := by
  ext x k
  have h := congrFun (congrFun (tf_left_image (tfE M m p) (tfB M m p (s k.2))) x) k.1
  simpa [Matrix.mul_apply,q1TailFamilyFrame,q1TailMatrixFrame,tfLabel,tfE,tfB,Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type,mul_ite,mul_zero] using h

theorem q1_tail_family_isometry {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) (hs : Function.Injective s) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TailFamilyFrame M m p s) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext k l
  by_cases h : k=l
  · subst l
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,q1TailFamilyFrame,q1TailMatrixFrame,q1EntryMatrixFrame]
  · have hn : tfJoint M m p s (((0,0),k.1),k.2) ≠ tfJoint M m p s (((0,0),l.1),l.2) := by
      intro he
      have hh := tf_joint_inj M m p s hs he
      apply h
      exact Prod.ext (congrArg (fun j : tfJ × A => j.1.2) hh) (congrArg (fun j : tfJ × A => j.2) hh)
    simp only [tfJoint,tfE,tfB] at hn
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,q1TailFamilyFrame,q1TailMatrixFrame,q1EntryMatrixFrame,
      Ne.symm hn,h]

theorem q1_tail_family_corner {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) (hs : Function.Injective s) :
    (q1TailFamilyFrame M m p s)ᴴ * reflectionProgramMatrix (q1TailMatrixSteps M m p) *
      q1TailFamilyFrame M m p s =
      (fun i k => (Matrix.blockDiagonal fun a => q1TailMatrixSignal M m p (s a)) i k/4) := by
  have he : (q1TailFamilyFrame M m p s)ᴴ * reflectionProgramMatrix (q1TailMatrixSteps M m p) *
      q1TailFamilyFrame M m p s =
      (reflectionProgramMatrix (q1EntryLeftSteps (tfE M m p))*q1TailFamilyFrame M m p s)ᴴ *
        reflectionProgramMatrix (q1ComputedMeanSteps p) *
        (reflectionProgramMatrix (q1EntryRowSteps (tfE M m p))*q1TailFamilyFrame M m p s) := by
    rw [q1TailMatrixSteps,q1EntryMatrixSteps,reflectionProgramMatrix_append,reflectionProgramMatrix_append,
      reflectionAdjoint_matrix _ (tf_left_legal (tfE M m p)),Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,tf_family_left_image,tf_family_right_image,Matrix.conjTranspose_mul]
  calc
    _ = (Matrix.blockDiagonal (fun _ : A => tf_L))ᴴ *
        ((tfLabel M m p s)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * tfLabel M m p s) *
        Matrix.blockDiagonal (fun _ : A => tf_R) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [tf_family_entry M m p s hs,Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul,
        ←Matrix.blockDiagonal_mul]
      simp only [tf_contract]
      ext ⟨i,a⟩ ⟨k,b⟩
      simp only [Matrix.blockDiagonal_apply]
      split_ifs <;> simp

theorem q1_tail_family_block_encoding {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) (hs : Function.Injective s) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (Matrix.blockDiagonal fun a => q1TailMatrixSignal M m p (s a))
      (reflectionProgramMatrix (q1TailMatrixSteps M m p))
      (q1TailFamilyFrame M m p s) (q1TailFamilyFrame M m p s) 4 0 := by
  have hu := (q1_tail_matrix_resources M m p).2.2.2.2.2.2.2
  have hi := q1_tail_family_isometry M m p s hs
  refine ⟨hu,hi,hi,by norm_num,le_rfl,?_⟩
  have he : (4:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1TailFamilyFrame M m p s)
      (reflectionProgramMatrix (q1TailMatrixSteps M m p)) (q1TailFamilyFrame M m p s) =
      Matrix.blockDiagonal (fun a => q1TailMatrixSignal M m p (s a)) := by
    rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_tail_family_corner M m p s hs]
    ext i k
    simp
    ring
  rw [he,sub_self,norm_zero]

end QuantumAlgorithmResearch.RitzQuantumAccess
