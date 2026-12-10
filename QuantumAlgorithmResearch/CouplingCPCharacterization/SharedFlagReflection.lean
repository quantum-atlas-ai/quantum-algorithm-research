import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedSectorEncoding
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedHouseholder
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The ideal reflection and full reference error with coherent outer flag

Input and direction embeddings are both extended through the actual physical
sector encoder. The extra and reflection scratch remain initialized zero.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

theorem sharedFreshColumns_outer_zero (s r q : ℕ) :
    sharedBitZero (sharedOuterFlag s r q) * sharedFreshColumns s r q = sharedFreshColumns s r q := by
  apply sharedBitZero_fixed
  intro y a hy
  have ha := (sharedFresh_clean_iff s r q a.val).mp a.property (sharedOuterFlag s r q)
    (by dsimp [sharedOuterFlag]; omega)
  have hne : y ≠ a.val := fun h => hy (h ▸ ha)
  simp [sharedFreshColumns,workColumns,hne]

theorem sharedDirectionMatrix_outer_zero (s r q : ℕ) (v : List ℚ) :
    sharedBitZero (sharedOuterFlag s r q) * sharedDirectionMatrix s r q v = sharedDirectionMatrix s r q v := by
  apply sharedBitZero_fixed
  intro y a hy
  unfold sharedDirectionMatrix
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  have hj := sharedRegister_aux s r q a.val j (sharedOuterFlag s r q)
    (by dsimp [sharedOuterFlag]; unfold sharedPreparedCount; omega)
  have hne : y ≠ sharedRegister s r q a.val j := fun h => hy (h ▸ hj)
  simp [Qatlib.Foundations.PureStateMath.Ket,hne]

noncomputable def sharedFlagFrame (s r q : ℕ) :
    Matrix (Reg (sharedWidth s r q))
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool) ℂ :=
  sharedSectorCopy (sharedOuterFlag s r q) * (sharedFreshColumns s r q ⊗ₖ (1 : Matrix Bool Bool ℂ))

noncomputable def sharedFlagDirectionMatrix (s r q : ℕ) (v : List ℚ) :
    Matrix (Reg (sharedWidth s r q)) (Fin (2^s) × Bool) ℂ :=
  sharedSectorCopy (sharedOuterFlag s r q) * (sharedDirectionMatrix s r q v ⊗ₖ (1 : Matrix Bool Bool ℂ))

noncomputable def sharedFlagReflectionMatrix (s r q : ℕ) (v : List ℚ) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  sharedSectorCopy (sharedOuterFlag s r q) *
    (sharedDirectionReflectionMatrix s r q v ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
    (sharedSectorCopy (sharedOuterFlag s r q))ᴴ

theorem sharedFlagFrame_isometry (s r q : ℕ) :
    (sharedFlagFrame s r q)ᴴ * sharedFlagFrame s r q = 1 :=
  sharedSectorCopy_isometry _ _ (sharedFreshColumns_outer_zero s r q) (sharedFreshColumns_isometry s r q)

theorem sharedFlagDirectionMatrix_isometry (s r q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    (sharedFlagDirectionMatrix s r q v)ᴴ * sharedFlagDirectionMatrix s r q v = 1 :=
  sharedSectorCopy_isometry _ _ (sharedDirectionMatrix_outer_zero s r q v)
    (sharedDirectionMatrix_isometry s r q v hs hv)

theorem sharedFlagReflection_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
        sharedFlagReflectionMatrix s r q v) * sharedFlagFrame s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) := by
  have hu := sharedReflection_outside_spectator s r q v (sharedOuterFlag s r q) (le_refl _)
  have he := sharedSectorCopy_error (sharedOuterFlag s r q)
    (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v))
    (sharedDirectionReflectionMatrix s r q v) (sharedFreshColumns s r q) hu.1 hu.2
    (sharedFreshColumns_outer_zero s r q)
  change ‖((_ - sharedSectorCopy _ * (_ ⊗ₖ _) * (sharedSectorCopy _)ᴴ) *
    (sharedSectorCopy _ * (_ ⊗ₖ _))) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ _
  rw [he]
  refine (sharedSector_reference_norm _ _).trans ?_
  rw [sharedFreshColumns_mul]
  exact sharedReflection_direction_error (R := Bool × R) s r q hq v hs hv

theorem sharedFlagReflection_projector (s r q : ℕ) (v : List ℚ) :
    sharedFlagReflectionMatrix s r q v =
      1-(2 : ℂ) • (sharedFlagDirectionMatrix s r q v * (sharedFlagDirectionMatrix s r q v)ᴴ) := by
  let V := sharedDirectionMatrix s r q v
  let C := sharedSectorCopy (sharedOuterFlag s r q)
  have hk : (1-(2 : ℂ) • (V*Vᴴ) : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) ⊗ₖ
      (1 : Matrix Bool Bool ℂ) = 1-(2 : ℂ) • ((V*Vᴴ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
    have hsub : (1-(2 : ℂ) • (V*Vᴴ) : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) ⊗ₖ
        (1 : Matrix Bool Bool ℂ) =
        (1 : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ) -
          ((2 : ℂ) • (V*Vᴴ)) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
      ext ⟨i,b⟩ ⟨j,c⟩
      simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul]
    rw [hsub,Matrix.smul_kronecker]
    simp
  have hprod : (V*Vᴴ) ⊗ₖ (1 : Matrix Bool Bool ℂ) =
      (V ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  change C * ((1-(2 : ℂ) • (V*Vᴴ)) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * Cᴴ =
    1-(2 : ℂ) • ((C*(V ⊗ₖ (1 : Matrix Bool Bool ℂ))) * (C*(V ⊗ₖ (1 : Matrix Bool Bool ℂ)))ᴴ)
  rw [hk,hprod,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
    show C*Cᴴ=1 from sharedSectorCopy_coisometry _,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  simp only [Matrix.mul_assoc]

theorem sharedFlagReflection_unitary (s r q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    sharedFlagReflectionMatrix s r q v ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ := by
  rw [sharedFlagReflection_projector]
  exact sharedIsometryReflection_unitary _ (sharedFlagDirectionMatrix_isometry s r q v hs hv)

theorem sharedFlagFrame_entry (s r q : ℕ) (y : Reg (sharedWidth s r q))
    (a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) (b : Bool) :
    sharedFlagFrame s r q y (a,b) = Qatlib.Foundations.PureStateMath.Ket (Function.update a.val (sharedOuterFlag s r q) b) y := by
  have ha := (sharedFresh_clean_iff s r q a.val).mp a.property (sharedOuterFlag s r q)
    (by dsimp [sharedOuterFlag]; omega)
  rw [sharedFlagFrame,sharedSectorCopy_kronecker]
  change (if Function.update y (sharedOuterFlag s r q) false = a.val then 1 else 0) *
    (if y (sharedOuterFlag s r q) = b then 1 else 0) = _
  have heq := sharedSplit_eq_iff (sharedOuterFlag s r q) y a.val b ha
  simp only [sharedSplit,Prod.mk.injEq] at heq
  by_cases he : y = Function.update a.val (sharedOuterFlag s r q) b
  · have hh := heq.mpr he
    simp only [hh.1,hh.2,ite_true,mul_one,Qatlib.Foundations.PureStateMath.Ket,if_pos he]
  · have hh : ¬(Function.update y (sharedOuterFlag s r q) false = a.val ∧
        y (sharedOuterFlag s r q) = b) := fun h => he (heq.mp h)
    by_cases hy : Function.update y (sharedOuterFlag s r q) false = a.val
    · have hb : y (sharedOuterFlag s r q) ≠ b := fun hb => hh ⟨hy,hb⟩
      simp [hy,hb,Qatlib.Foundations.PureStateMath.Ket,he]
    · simp [hy,Qatlib.Foundations.PureStateMath.Ket,he]

theorem sharedFlagFrame_mul (s r q : ℕ)
    (M : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ)
    (y : Reg (sharedWidth s r q))
    (a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) (b : Bool) :
    (M * sharedFlagFrame s r q) y (a,b) = M y (Function.update a.val (sharedOuterFlag s r q) b) := by
  simp only [Matrix.mul_apply,sharedFlagFrame_entry,Qatlib.Foundations.PureStateMath.Ket]
  simp

theorem sharedFlagReflection_preservesOuter (s r q : ℕ) (v : List ℚ) :
    PreservesBit (sharedOuterFlag s r q) (sharedFlagReflectionMatrix s r q v) := by
  intro x y hxy
  rw [sharedFlagReflectionMatrix,sharedSectorCopy_sandwich]
  simp [hxy]

def sharedFlagFreshWork (s r q : ℕ) : List (Fin (sharedWidth s r q)) :=
  sharedReflectWork s r q ++ [sharedOuterExtra s r q]

theorem sharedFlagFresh_ne (s r q : ℕ) (w : Fin (sharedWidth s r q))
    (hw : w ∈ sharedReflectFlag s r q :: sharedFlagFreshWork s r q) :
    w ≠ sharedOuterFlag s r q := by
  intro he
  subst w
  simp only [sharedFlagFreshWork,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h
  · have hh := congrArg Fin.val h
    dsimp [sharedReflectFlag,sharedOuterFlag] at hh
    omega
  · have hh := ((sharedSegment_mem _ _).mp h).2
    dsimp [sharedOuterFlag] at hh
    omega
  · have hh := congrArg Fin.val h
    dsimp [sharedOuterFlag,sharedOuterExtra] at hh
    omega

theorem sharedFlagFresh_old (s r q : ℕ) (x : Reg (sharedWidth s r q)) :
    CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q) x ↔
      CleanWorkFrame (sharedReflectFlag s r q) (sharedFlagFreshWork s r q) x ∧ x (sharedOuterFlag s r q) = false := by
  simp only [CleanWorkFrame,sharedFreshWork,sharedFlagFreshWork,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,or_imp,forall_eq,forall_and]
  tauto

theorem sharedFlagFresh_update (s r q : ℕ) (x : Reg (sharedWidth s r q))
    (hx : CleanWorkFrame (sharedReflectFlag s r q) (sharedFlagFreshWork s r q) x) (b : Bool) :
    CleanWorkFrame (sharedReflectFlag s r q) (sharedFlagFreshWork s r q)
      (Function.update x (sharedOuterFlag s r q) b) := by
  constructor
  · rw [Function.update_of_ne (sharedFlagFresh_ne s r q _ (by simp))]
    exact hx.1
  · intro w hw
    rw [Function.update_of_ne (sharedFlagFresh_ne s r q w (by simp [hw]))]
    exact hx.2 w hw

theorem sharedFlagFrame_covers (s r q : ℕ) (x : Reg (sharedWidth s r q)) :
    CleanWorkFrame (sharedReflectFlag s r q) (sharedFlagFreshWork s r q) x ↔
      ∃ a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q), ∃ b : Bool,
        x = Function.update a.val (sharedOuterFlag s r q) b := by
  constructor
  · intro hx
    let a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) :=
      ⟨Function.update x (sharedOuterFlag s r q) false,
        (sharedFlagFresh_old s r q _).mpr ⟨sharedFlagFresh_update s r q x hx false,by simp⟩⟩
    refine ⟨a,x (sharedOuterFlag s r q),?_⟩
    simp [a,Function.update_eq_self]
  · rintro ⟨a,b,rfl⟩
    exact sharedFlagFresh_update s r q a.val ((sharedFlagFresh_old s r q a.val).mp a.property).1 b

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
