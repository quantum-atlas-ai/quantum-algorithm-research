import QuantumAlgorithmResearch.RitzQuantumAccess.Q1EntryMatrixData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Real row preparation and swapped-label matrix corner

Both preparations are actual gate lists. The literal adjoint of the left list
is executed, so every Hadamard and every CNOT of each swap is charged.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private theorem em_at {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (i k : Fin 2 × Fin 2) (j : Fin 4) :
    q1EntryLabelInput e s i k (e j) = q1FormedEntryBits i k j :=
  (wire_context_extend 4 q e s).1 _ j
private theorem em_out {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (i k : Fin 2 × Fin 2)
    (j : Fin q) (hj : ¬ ∃ t, e t=j) : q1EntryLabelInput e s i k j = s j :=
  (wire_context_extend 4 q e s).2.1 _ j hj
private theorem em_bit_inj (a b : Fin 2) (h : decide (a=1)=decide (b=1)) : a=b := by
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction
theorem q1_entry_label_input_injective {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) :
    Function.Injective (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => q1EntryLabelInput e s p.1 p.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have hb : q1FormedEntryBits i k = q1FormedEntryBits j l :=
    (wire_context_extend 4 q e s).2.2 h
  apply Prod.ext <;> apply Prod.ext
  · apply em_bit_inj
    simpa [q1FormedEntryBits] using congrFun hb 0
  · apply em_bit_inj
    simpa [q1FormedEntryBits] using congrFun hb 1
  · apply em_bit_inj
    simpa [q1FormedEntryBits] using congrFun hb 2
  · apply em_bit_inj
    simpa [q1FormedEntryBits] using congrFun hb 3

theorem q1_entry_frames_isometry (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1EntryLabelFrame e s) ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1EntryMatrixFrame e s) := by
  constructor
  · unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
    ext p r
    by_cases h : p=r
    · subst r
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,q1EntryLabelFrame]
    · have hn := fun he => h (q1_entry_label_input_injective e s he)
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,q1EntryLabelFrame,Ne.symm hn,h]
  · unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
    ext k l
    by_cases h : k=l
    · subst l
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,q1EntryMatrixFrame]
    · have hn : q1EntryLabelInput e s (0,0) k ≠ q1EntryLabelInput e s (0,0) l := by
        intro he
        have hh := @q1_entry_label_input_injective q e s ((0,0),k) ((0,0),l) he
        exact h (congrArg Prod.snd hh)
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,q1EntryMatrixFrame,Ne.symm hn,h]

private theorem em_update0 {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (a b c : Fin 2) (k : Fin 2 × Fin 2) :
    Function.update (q1EntryLabelInput e s (a,b) k) (e 0) (decide (c=1)) = q1EntryLabelInput e s (c,b) k := by
  simp only [q1EntryLabelInput,wire_context_update]
  apply congrArg (wireContextExtend e s)
  funext j
  fin_cases j <;> simp [Function.update,q1FormedEntryBits]
private theorem em_update1 {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (a b c : Fin 2) (k : Fin 2 × Fin 2) :
    Function.update (q1EntryLabelInput e s (a,b) k) (e 1) (decide (c=1)) = q1EntryLabelInput e s (a,c) k := by
  simp only [q1EntryLabelInput,wire_context_update]
  apply congrArg (wireContextExtend e s)
  funext j
  fin_cases j <;> simp [Function.update,q1FormedEntryBits]
private noncomputable abbrev em_r : ℂ := (Real.sqrt 2 : ℂ)⁻¹
private theorem em_h0 {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (b : Fin 2) (k : Fin 2 × Fin 2) :
    ApplyGate (wireGate q (e 0) Hadamard) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,b) k)) =
      em_r • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,b) k)+em_r • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (1,b) k) := by
  rw [applyGate_wireGate_ket,em_at]
  have hf := em_update0 e s 0 b 0 k
  have ht := em_update0 e s 0 b 1 k
  simpa [q1FormedEntryBits,Hadamard,em_r] using congrArg₂ (fun x y => em_r • Qatlib.Foundations.PureStateMath.Ket x+em_r • Qatlib.Foundations.PureStateMath.Ket y) hf ht
private theorem em_h1 {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (a : Fin 2) (k : Fin 2 × Fin 2) :
    ApplyGate (wireGate q (e 1) Hadamard) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (a,0) k)) =
      em_r • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (a,0) k)+em_r • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (a,1) k) := by
  rw [applyGate_wireGate_ket,em_at]
  have hf := em_update1 e s a 0 0 k
  have ht := em_update1 e s a 0 1 k
  simpa [q1FormedEntryBits,Hadamard,em_r] using congrArg₂ (fun x y => em_r • Qatlib.Foundations.PureStateMath.Ket x+em_r • Qatlib.Foundations.PureStateMath.Ket y) hf ht

theorem q1_entry_row_prepare (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) (k : Fin 2 × Fin 2) :
    Run 1 (reflectionCompile (q1EntryRowSteps e)) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,0) k)) =
      (1/2 : ℂ) • ∑ i : Fin 2 × Fin 2, Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s i k) := by
  have hr : em_r*em_r=(1/2 : ℂ) := by
    rw [←pow_two,inv_pow,sqrt2_sq]
    norm_num
  change ApplyGate (wireGate q (e 1) Hadamard)
    (ApplyGate (wireGate q (e 0) Hadamard) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,0) k))) = _
  rw [em_h0]
  simp only [ApplyGate,Matrix.mulVec_add,Matrix.mulVec_smul]
  change em_r • ApplyGate (wireGate q (e 1) Hadamard) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,0) k))+
    em_r • ApplyGate (wireGate q (e 1) Hadamard) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (1,0) k)) = _
  rw [em_h1,em_h1]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,smul_add,smul_smul,hr]

theorem q1_entry_row_coherent (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) :
    Run 1 (reflectionCompile (q1EntryRowSteps e))
      (∑ k, ψ k • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,0) k)) =
      (1/2 : ℂ) • ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ψ p.2 • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s p.1 p.2) := by
  rw [show (∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ψ p.2 • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s p.1 p.2)) =
    ∑ i : Fin 2 × Fin 2, ∑ k : Fin 2 × Fin 2, ψ k • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s i k) from
      Fintype.sum_prod_type _]
  simp only [run_reflectionCompile_sum,run_reflectionCompile_smul,q1_entry_row_prepare,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

theorem q1_entry_swap_basis (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) (i k : Fin 2 × Fin 2) :
    Run 1 (reflectionCompile (q1EntrySwapSteps e)) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s i k)) =
      Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s k i) := by
  rw [q1EntrySwapSteps,reflectionCompile_append,run_append,
    (knownSwapSteps_spec (e 0) (e 2)).2.2,(knownSwapSteps_spec (e 1) (e 3)).2.2]
  congr 1
  funext j
  by_cases hj : ∃ t, e t=j
  · obtain ⟨t,rfl⟩ := hj
    fin_cases t <;> simp [Function.comp_def,Equiv.swap_apply_def,e.injective.eq_iff,em_at,q1FormedEntryBits]
  · have h0 : j ≠ e 0 := fun h => hj ⟨0,h.symm⟩
    have h1 : j ≠ e 1 := fun h => hj ⟨1,h.symm⟩
    have h2 : j ≠ e 2 := fun h => hj ⟨2,h.symm⟩
    have h3 : j ≠ e 3 := fun h => hj ⟨3,h.symm⟩
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h1 h3,Equiv.swap_apply_of_ne_of_ne h0 h2]
    rw [em_out e s i k j hj,em_out e s k i j hj]

private theorem em_row_legal {q : ℕ} (e : Fin 4 ↪ Fin q) : reflectionLegal (q1EntryRowSteps e) := by
  intro g hg
  simp only [q1EntryRowSteps,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl <;> exact hadamard_unitary
private theorem em_swap_legal {q : ℕ} (e : Fin 4 ↪ Fin q) : reflectionLegal (q1EntrySwapSteps e) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact (knownSwapSteps_spec (e 0) (e 2)).1 g hg
  · exact (knownSwapSteps_spec (e 1) (e 3)).1 g hg
private theorem em_left_legal {q : ℕ} (e : Fin 4 ↪ Fin q) : reflectionLegal (q1EntryLeftSteps e) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact em_row_legal e g hg
  · exact em_swap_legal e g hg

theorem q1_entry_matrix_resources (q : ℕ) (e : Fin 4 ↪ Fin q)
    (gs : List (ReflectionGate q)) (hgs : reflectionLegal gs) :
    let ws := q1EntryMatrixSteps e gs
    reflectionLegal ws ∧ ws.length=gs.length+10 ∧ QueryCount (reflectionCompile ws)=0 ∧
      GateCount (reflectionCompile ws)=ws.length ∧ reflectionProgramMatrix ws ∈ Matrix.unitaryGroup (Reg q) ℂ := by
  have hl : reflectionLegal (q1EntryMatrixSteps e gs) := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact em_row_legal e g hg
      · exact hgs g hg
    · exact reflectionAdjoint_legal _ (em_left_legal e) g hg
  refine ⟨hl,?_,queryCount_reflectionCompile _,gateCount_reflectionCompile _,reflectionProgramMatrix_unitary _ hl⟩
  have h02 : e 0 ≠ e 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (e.injective h)
  have h13 : e 1 ≠ e 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (e.injective h)
  simp [q1EntryMatrixSteps,q1EntryLeftSteps,q1EntryRowSteps,q1EntrySwapSteps,knownSwapSteps,h02,h13,reflectionAdjoint_length]


private noncomputable def em_R : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ :=
  fun p k => if p.2=k then 1/2 else 0
private noncomputable def em_L : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ :=
  fun p k => if p.1=k then 1/2 else 0
private theorem em_right_coeff {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (x : Reg q) (k : Fin 2 × Fin 2) :
    (q1EntryLabelFrame e s*em_R) x k = (1/2 : ℂ)*(∑ i : Fin 2 × Fin 2, q1EntryLabelFrame e s x (i,k)) := by
  simp only [Matrix.mul_apply,em_R]
  rw [Fintype.sum_prod_type]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
private theorem em_left_coeff {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (x : Reg q) (k : Fin 2 × Fin 2) :
    (q1EntryLabelFrame e s*em_L) x k = (1/2 : ℂ)*(∑ i : Fin 2 × Fin 2, q1EntryLabelFrame e s x (k,i)) := by
  simp only [Matrix.mul_apply,em_L]
  rw [Fintype.sum_prod_type]
  simp only [mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
private theorem em_right_image {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) :
    reflectionProgramMatrix (q1EntryRowSteps e)*q1EntryMatrixFrame e s = q1EntryLabelFrame e s*em_R := by
  ext x k
  rw [em_right_coeff]
  have hb := congrFun (q1_entry_row_prepare q e s k) x
  rw [run_reflectionCompile] at hb
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,q1EntryMatrixFrame,q1EntryLabelFrame,
    ApplyGate,Qatlib.Foundations.PureStateMath.Ket,Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using hb
private theorem em_left_prepare {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) (k : Fin 2 × Fin 2) :
    Run 1 (reflectionCompile (q1EntryLeftSteps e)) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,0) k)) =
      (1/2 : ℂ) • ∑ i : Fin 2 × Fin 2, Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s k i) := by
  rw [q1EntryLeftSteps,reflectionCompile_append,run_append,q1_entry_row_prepare,
    run_reflectionCompile_smul,run_reflectionCompile_sum]
  simp only [q1_entry_swap_basis]
private theorem em_left_image {q : ℕ} (e : Fin 4 ↪ Fin q) (s : Reg q) :
    reflectionProgramMatrix (q1EntryLeftSteps e)*q1EntryMatrixFrame e s = q1EntryLabelFrame e s*em_L := by
  ext x k
  rw [em_left_coeff]
  have hb := congrFun (em_left_prepare e s k) x
  rw [run_reflectionCompile] at hb
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,q1EntryMatrixFrame,q1EntryLabelFrame,
    ApplyGate,Qatlib.Foundations.PureStateMath.Ket,Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using hb
private theorem em_contract (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (em_L : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ)ᴴ *
      (Matrix.diagonal (fun p => S p.1 p.2) :
        Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) * em_R =
      ((fun i k => S i k/4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have htwo : (starRingEnd ℂ) 2=(2:ℂ) := by
    calc
      (starRingEnd ℂ) 2 = (starRingEnd ℂ) (1+1) := congrArg _ (by norm_num)
      _ = (1+1:ℂ) := by rw [map_add,map_one]
      _ = 2 := by norm_num
  ext i k
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,em_L,em_R,Fintype.sum_prod_type,htwo] <;> ring

theorem q1_entry_matrix_corner (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q)
    (gs : List (ReflectionGate q)) (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hentry : (q1EntryLabelFrame e s)ᴴ * reflectionProgramMatrix gs * q1EntryLabelFrame e s =
      Matrix.diagonal (fun p => S p.1 p.2)) :
    (q1EntryMatrixFrame e s)ᴴ * reflectionProgramMatrix (q1EntryMatrixSteps e gs) * q1EntryMatrixFrame e s =
      (fun i k => S i k/4) := by
  have he : (q1EntryMatrixFrame e s)ᴴ * reflectionProgramMatrix (q1EntryMatrixSteps e gs) * q1EntryMatrixFrame e s =
      (reflectionProgramMatrix (q1EntryLeftSteps e)*q1EntryMatrixFrame e s)ᴴ * reflectionProgramMatrix gs *
        (reflectionProgramMatrix (q1EntryRowSteps e)*q1EntryMatrixFrame e s) := by
    rw [q1EntryMatrixSteps,reflectionProgramMatrix_append,reflectionProgramMatrix_append,
      reflectionAdjoint_matrix _ (em_left_legal e),Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,em_left_image,em_right_image,Matrix.conjTranspose_mul]
  calc
    _ = em_Lᴴ *((q1EntryLabelFrame e s)ᴴ * reflectionProgramMatrix gs * q1EntryLabelFrame e s)*em_R := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hentry,em_contract]

end QuantumAlgorithmResearch.RitzQuantumAccess
