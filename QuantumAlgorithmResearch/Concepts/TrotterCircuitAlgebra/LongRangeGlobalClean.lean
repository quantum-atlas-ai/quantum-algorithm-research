module

public import Qatlib.Foundations.OperatorErrors.OperatorError
public import Qatlib.Foundations.PureStateMath.Qubit
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Arbitrary-site clean register embeddings and chronological rectangular
error accumulation. Physical geometry and native local routing are separate. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {I P : Type*}

/-- Data occupy the site map; all other physical bits are zero. -/
def globalCleanBits (ι : I → P) (x : I → Bool) : P → Bool :=
  Function.extend ι x (fun _ => false)

theorem globalCleanBits_data (ι : I → P) (hι : Function.Injective ι)
    (x : I → Bool) (i : I) : globalCleanBits ι x (ι i)=x i :=
  hι.extend_apply x (fun _ => false) i

theorem globalCleanBits_aux (ι : I → P) (x : I → Bool) (p : P)
    (hp : ¬ ∃ i, ι i=p) : globalCleanBits ι x p=false :=
  Function.extend_apply' x (fun _ => false) p hp

theorem globalCleanBits_injective (ι : I → P) (hι : Function.Injective ι) :
    Function.Injective (globalCleanBits ι) := by
  intro x y h
  funext i
  have hi := congrFun h (ι i)
  simpa only [globalCleanBits_data ι hι] using! hi

/-- The actual rectangular basis inclusion, with any number of auxiliaries. -/
def globalCleanInput (ι : I → P) : Matrix (P → Bool) (I → Bool) ℂ :=
  fun p x => if p=globalCleanBits ι x then 1 else 0

theorem globalCleanInput_entry (ι : I → P) (p : P → Bool) (x : I → Bool) :
    globalCleanInput ι p x = if p=globalCleanBits ι x then 1 else 0 := rfl

variable [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

omit [DecidableEq I] in
theorem globalCleanInput_isometry (ι : I → P) (hι : Function.Injective ι) :
    (globalCleanInput ι)ᴴ*globalCleanInput ι=1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, globalCleanInput]
  simp [Matrix.one_apply,(globalCleanBits_injective ι hι).eq_iff,eq_comm]

theorem globalCleanInput_norm (ι : I → P) (hι : Function.Injective ι) :
    ‖globalCleanInput ι‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (globalCleanInput ι)
  rw [globalCleanInput_isometry ι hι,norm_one] at h
  nlinarith [norm_nonneg (globalCleanInput ι)]

theorem globalCleanInput_norm_le_one (ι : I → P) (hι : Function.Injective ι) :
    ‖globalCleanInput ι‖ ≤ 1 := (globalCleanInput_norm ι hι).le

section Rectangular
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem globalClean_local_error (J : Matrix B A ℂ) (hJ : ‖J‖ ≤ 1)
    (C E : Matrix B B ℂ) (U : Matrix A A ℂ) (η : ℝ)
    (hintertwine : E*J=J*U) (herr : ‖C-E‖ ≤ η) :
    ‖C*J-J*U‖ ≤ η := by
  rw [← hintertwine,← Matrix.sub_mul]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hJ)).trans herr

/-- Adjoint the very same physical implementation. Clean leakage does not
require a reset before the inverse error is bounded. -/
theorem globalClean_inverse_error (J : Matrix B A ℂ)
    (C : Matrix B B ℂ) (U : Matrix A A ℂ) (η : ℝ)
    (hC : C ∈ Matrix.unitaryGroup B ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ)
    (herr : ‖C*J-J*U‖ ≤ η) :
    ‖Cᴴ*J-J*Uᴴ‖ ≤ η := by
  have hCC : Cᴴ*C=1 := by simpa only [Matrix.star_eq_conjTranspose] using! hC.1
  have hUU : U*Uᴴ=1 := by simpa only [Matrix.star_eq_conjTranspose] using! hU.2
  have he : Cᴴ*J-J*Uᴴ= -(Cᴴ*(C*J-J*U)*Uᴴ) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,hCC,
      Matrix.one_mul]
    rw [Matrix.mul_assoc (Cᴴ*J) U Uᴴ,hUU,Matrix.mul_one]
    abel
  have hCn : ‖Cᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one hC
  have hUn : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one hU
  rw [he,norm_neg]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hUn)).trans
      (((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hCn)).trans herr)

/-- Every occurrence is retained. No intermediate auxiliary reset is assumed. -/
theorem globalClean_product_error_sum {α : Type*} (xs : List α)
    (J : Matrix B A ℂ) (C : α → Matrix B B ℂ) (U : α → Matrix A A ℂ)
    (η : α → ℝ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup B ℂ)
    (hU : ∀ x ∈ xs, U x ∈ Matrix.unitaryGroup A ℂ)
    (herr : ∀ x ∈ xs, ‖C x*J-J*U x‖ ≤ η x) :
    ‖(xs.map C).prod*J-J*(xs.map U).prod‖ ≤ (xs.map η).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hCt := fun y hy => hC y (List.mem_cons_of_mem x hy)
    have hUt := fun y hy => hU y (List.mem_cons_of_mem x hy)
    have het := fun y hy => herr y (List.mem_cons_of_mem x hy)
    have hi := ih hCt hUt het
    have hCp : ‖C x‖ ≤ 1 := l2_norm_unitary_le_one (hC x (by simp))
    have hUp : ‖(xs.map U).prod‖ ≤ 1 := by
      apply l2_norm_unitary_le_one
      apply Submonoid.list_prod_mem
      intro V hV
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hV
      exact hUt y hy
    have heq : C x*(xs.map C).prod*J-J*(U x*(xs.map U).prod) =
        C x*((xs.map C).prod*J-J*(xs.map U).prod)+
          (C x*J-J*U x)*(xs.map U).prod := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [heq]
    calc
      _ ≤ ‖C x*((xs.map C).prod*J-J*(xs.map U).prod)‖+
          ‖(C x*J-J*U x)*(xs.map U).prod‖ := norm_add_le _ _
      _ ≤ ‖(xs.map C).prod*J-J*(xs.map U).prod‖+‖C x*J-J*U x‖ := by
        apply add_le_add
        · exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) hCp)
        · exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) hUp)
      _ ≤ _ := by simpa only [add_comm] using! add_le_add hi (herr x (by simp))

/-- Chronological lists use the reverse matrix product. -/
def globalChronologicalMatrix {α : Type*} (xs : List α) (C : α → Matrix B B ℂ) :
    Matrix B B ℂ := (xs.reverse.map C).prod

theorem globalChronologicalMatrix_append {α : Type*} (xs ys : List α)
    (C : α → Matrix B B ℂ) :
    globalChronologicalMatrix (xs++ys) C=
      globalChronologicalMatrix ys C*globalChronologicalMatrix xs C := by
  simp [globalChronologicalMatrix]

theorem globalChronologicalMatrix_inverse {α : Type*} (xs : List α)
    (C : α → Matrix B B ℂ) :
    globalChronologicalMatrix xs.reverse (fun x => (C x)ᴴ)=
      (globalChronologicalMatrix xs C)ᴴ := by
  simp [globalChronologicalMatrix,Matrix.conjTranspose_list_prod,Function.comp_def]

theorem globalChronologicalMatrix_unitary {α : Type*} (xs : List α)
    (C : α → Matrix B B ℂ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup B ℂ) :
    globalChronologicalMatrix xs C ∈ Matrix.unitaryGroup B ℂ := by
  apply Submonoid.list_prod_mem
  intro V hV
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hV
  exact hC x (List.mem_reverse.mp hx)

theorem globalClean_chronological_error_sum {α : Type*} (xs : List α)
    (J : Matrix B A ℂ) (C : α → Matrix B B ℂ) (U : α → Matrix A A ℂ)
    (η : α → ℝ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup B ℂ)
    (hU : ∀ x ∈ xs, U x ∈ Matrix.unitaryGroup A ℂ)
    (herr : ∀ x ∈ xs, ‖C x*J-J*U x‖ ≤ η x) :
    ‖globalChronologicalMatrix xs C*J-J*globalChronologicalMatrix xs U‖ ≤
      (xs.map η).sum := by
  have h := globalClean_product_error_sum xs.reverse J C U η
    (fun x hx => hC x (List.mem_reverse.mp hx))
    (fun x hx => hU x (List.mem_reverse.mp hx))
    (fun x hx => herr x (List.mem_reverse.mp hx))
  simpa only [globalChronologicalMatrix,List.map_reverse,List.sum_reverse] using! h

theorem globalClean_chronological_target_error {α : Type*} (xs : List α)
    (J : Matrix B A ℂ) (hJ : ‖J‖ ≤ 1)
    (C : α → Matrix B B ℂ) (U : α → Matrix A A ℂ)
    (η : α → ℝ) (T : Matrix A A ℂ) (ε : ℝ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup B ℂ)
    (hU : ∀ x ∈ xs, U x ∈ Matrix.unitaryGroup A ℂ)
    (herr : ∀ x ∈ xs, ‖C x*J-J*U x‖ ≤ η x)
    (hideal : ‖globalChronologicalMatrix xs U-T‖ ≤ ε) :
    ‖globalChronologicalMatrix xs C*J-J*T‖ ≤ (xs.map η).sum+ε := by
  have hi := globalClean_chronological_error_sum xs J C U η hC hU herr
  have ht : ‖J*globalChronologicalMatrix xs U-J*T‖ ≤ ε := by
    rw [← Matrix.mul_sub]
    exact ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hJ)).trans hideal
  exact (norm_sub_le_norm_sub_add_norm_sub
    (globalChronologicalMatrix xs C*J) (J*globalChronologicalMatrix xs U) (J*T)).trans
      (add_le_add hi ht)
end Rectangular

/-- Consume full ambient errors using the actual multi-auxiliary embedding. -/
theorem globalClean_encoded_simulation_error {α : Type*} (xs : List α)
    (ι : I → P) (hι : Function.Injective ι)
    (C E : α → Matrix (P → Bool) (P → Bool) ℂ)
    (U : α → Matrix (I → Bool) (I → Bool) ℂ)
    (η : α → ℝ) (T : Matrix (I → Bool) (I → Bool) ℂ) (ε : ℝ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup (P → Bool) ℂ)
    (hU : ∀ x ∈ xs, U x ∈ Matrix.unitaryGroup (I → Bool) ℂ)
    (hintertwine : ∀ x ∈ xs, E x*globalCleanInput ι=globalCleanInput ι*U x)
    (herr : ∀ x ∈ xs, ‖C x-E x‖ ≤ η x)
    (hideal : ‖globalChronologicalMatrix xs U-T‖ ≤ ε) :
    ‖globalChronologicalMatrix xs C*globalCleanInput ι-globalCleanInput ι*T‖ ≤
      (xs.map η).sum+ε := by
  apply globalClean_chronological_target_error xs (globalCleanInput ι)
    (globalCleanInput_norm_le_one ι hι) C U η T ε hC hU
  · intro x hx
    exact globalClean_local_error (globalCleanInput ι) (globalCleanInput_norm_le_one ι hι)
      (C x) (E x) (U x) (η x) (hintertwine x hx) (herr x hx)
  · exact hideal

/-- The same selected physical word, adjointed as a whole, simulates the
adjoint of the original target with the same complete error budget. -/
theorem globalClean_encoded_inverse_simulation_error {α : Type*} (xs : List α)
    (ι : I → P) (hι : Function.Injective ι)
    (C E : α → Matrix (P → Bool) (P → Bool) ℂ)
    (U : α → Matrix (I → Bool) (I → Bool) ℂ)
    (η : α → ℝ) (T : Matrix (I → Bool) (I → Bool) ℂ) (ε : ℝ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup (P → Bool) ℂ)
    (hU : ∀ x ∈ xs, U x ∈ Matrix.unitaryGroup (I → Bool) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (I → Bool) ℂ)
    (hintertwine : ∀ x ∈ xs, E x*globalCleanInput ι=globalCleanInput ι*U x)
    (herr : ∀ x ∈ xs, ‖C x-E x‖ ≤ η x)
    (hideal : ‖globalChronologicalMatrix xs U-T‖ ≤ ε) :
    ‖(globalChronologicalMatrix xs C)ᴴ*globalCleanInput ι-globalCleanInput ι*Tᴴ‖ ≤
      (xs.map η).sum+ε :=
  globalClean_inverse_error (globalCleanInput ι) (globalChronologicalMatrix xs C) T
    ((xs.map η).sum+ε) (globalChronologicalMatrix_unitary xs C hC) hT
    (globalClean_encoded_simulation_error xs ι hι C E U η T ε hC hU hintertwine herr hideal)

/-- A concrete logical operation for checking the full register semantics. -/
def globalBitFlip {S : Type*} [DecidableEq S] (i : S) (x : S → Bool) : S → Bool :=
  fun j => if j=i then !(x j) else x j

theorem globalBitFlip_involutive {S : Type*} [DecidableEq S] (i : S) :
    Function.Involutive (globalBitFlip i) := by
  intro x
  funext j
  by_cases hj : j=i <;> simp [globalBitFlip,hj]

omit [Fintype P] in
theorem globalCleanBits_flip (ι : I → P) (hι : Function.Injective ι)
    (i : I) (x : I → Bool) :
    globalBitFlip (ι i) (globalCleanBits ι x)=globalCleanBits ι (globalBitFlip i x) := by
  funext p
  by_cases hp : ∃ j, ι j=p
  · obtain ⟨j,rfl⟩ := hp
    simp only [globalCleanBits_data ι hι,globalBitFlip]
    by_cases hj : j=i
    · subst j; simp
    · have hij : ι j ≠ ι i := fun h => hj (hι h)
      simp [hj,hij]
  · have hpi : p ≠ ι i := by intro h; exact hp ⟨i,h.symm⟩
    simp [globalBitFlip,hpi,globalCleanBits_aux ι x p hp,
      globalCleanBits_aux ι (globalBitFlip i x) p hp]

theorem globalCleanInput_flip_intertwine (ι : I → P) (hι : Function.Injective ι) (i : I) :
    permMatrix (globalBitFlip (ι i))*globalCleanInput ι =
      globalCleanInput ι*permMatrix (globalBitFlip i) := by
  ext p x
  simp [Matrix.mul_apply,permMatrix,globalCleanInput,mul_ite,globalCleanBits_flip ι hι]

/-- One data bit and two independent auxiliaries, with a non-phase data action.
This is exact register semantics, not a Gaussian-gate implementation claim. -/
theorem globalClean_two_auxiliary_flip :
    let ι : Fin 1 → Fin 3 := fun _ => 0
    (globalCleanInput ι)ᴴ*globalCleanInput ι=1 ∧
      permMatrix (globalBitFlip (0 : Fin 3))*globalCleanInput ι =
        globalCleanInput ι*permMatrix (globalBitFlip (0 : Fin 1)) ∧
      permMatrix (globalBitFlip (0 : Fin 3)) ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
  dsimp
  have hi : Function.Injective (fun _ : Fin 1 => (0 : Fin 3)) := by
    intro x y _
    exact Subsingleton.elim _ _
  exact ⟨globalCleanInput_isometry _ hi,globalCleanInput_flip_intertwine _ hi 0,
    permMatrix_unitary (globalBitFlip_involutive _)⟩

#print axioms globalCleanBits
#print axioms globalCleanBits_data
#print axioms globalCleanBits_aux
#print axioms globalCleanBits_injective
#print axioms globalCleanInput
#print axioms globalCleanInput_entry
#print axioms globalCleanInput_isometry
#print axioms globalCleanInput_norm
#print axioms globalCleanInput_norm_le_one
#print axioms globalClean_local_error
#print axioms globalClean_inverse_error
#print axioms globalClean_product_error_sum
#print axioms globalChronologicalMatrix
#print axioms globalChronologicalMatrix_append
#print axioms globalChronologicalMatrix_inverse
#print axioms globalChronologicalMatrix_unitary
#print axioms globalClean_chronological_error_sum
#print axioms globalClean_chronological_target_error
#print axioms globalClean_encoded_simulation_error
#print axioms globalClean_encoded_inverse_simulation_error
#print axioms globalBitFlip
#print axioms globalBitFlip_involutive
#print axioms globalCleanBits_flip
#print axioms globalCleanInput_flip_intertwine
#print axioms globalClean_two_auxiliary_flip
end TrotterLongRangeResearch
