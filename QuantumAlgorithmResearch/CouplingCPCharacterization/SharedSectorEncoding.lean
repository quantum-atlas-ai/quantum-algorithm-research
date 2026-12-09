import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedSpectator
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # A physical spectator sector as a coherent Boolean factor

The clearing-and-recording matrix is a coisometry. Its reverse Gram is
the physical zero-bit projector, not the identity on the larger carrier.
Reference transport retains every physical output and empty references.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

def sharedSplit {N : ℕ} (w : Fin N) (x : Reg N) : Reg N × Bool :=
  (Function.update x w false, x w)

@[simp] theorem sharedJoin_split {N : ℕ} (w : Fin N) (x : Reg N) :
    Function.update (sharedSplit w x).1 w (sharedSplit w x).2 = x := by
  simp [sharedSplit,Function.update_eq_self]

theorem sharedSplit_injective {N : ℕ} (w : Fin N) : Function.Injective (sharedSplit w) := by
  intro x y h
  have hh := congrArg (fun z : Reg N × Bool => Function.update z.1 w z.2) h
  simpa only [sharedJoin_split] using hh

@[simp] theorem sharedSplit_update {N : ℕ} (w : Fin N) (x : Reg N) (b : Bool)
    (hx : x w = false) : sharedSplit w (Function.update x w b) = (x,b) := by
  simp [sharedSplit,← hx,Function.update_eq_self]

def sharedSectorCopy {N : ℕ} (w : Fin N) : Matrix (Reg N) (Reg N × Bool) ℂ :=
  fun y z => Qatlib.Foundations.PureStateMath.Ket (sharedSplit w y) z

theorem sharedSectorCopy_coisometry {N : ℕ} (w : Fin N) :
    sharedSectorCopy w * (sharedSectorCopy w)ᴴ = 1 := by
  ext x y
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,sharedSectorCopy,Qatlib.Foundations.PureStateMath.Ket,
    (sharedSplit_injective w).eq_iff,Matrix.one_apply,eq_comm]

theorem sharedSectorCopy_mul {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (w : Fin N) (M : Matrix (Reg N × Bool) J ℂ) (y : Reg N) (a : J) :
    (sharedSectorCopy w * M) y a = M (sharedSplit w y) a := by
  simp [Matrix.mul_apply,sharedSectorCopy,Qatlib.Foundations.PureStateMath.Ket]

theorem sharedSectorCopy_kronecker {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (w : Fin N) (M : Matrix (Reg N) J ℂ) (y : Reg N) (a : J × Bool) :
    (sharedSectorCopy w * (M ⊗ₖ (1 : Matrix Bool Bool ℂ))) y a =
      M (Function.update y w false) a.1 * (if y w = a.2 then 1 else 0) := by
  rw [sharedSectorCopy_mul]
  simp [Matrix.kroneckerMap_apply,Matrix.one_apply,sharedSplit]

def sharedBitZero {N : ℕ} (w : Fin N) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal (fun x => if x w = false then 1 else 0)

theorem sharedSplit_eq_iff {N : ℕ} (w : Fin N) (y z : Reg N) (b : Bool)
    (hz : z w = false) : sharedSplit w y = (z,b) ↔ y = Function.update z w b := by
  constructor
  · intro h
    have he := sharedJoin_split w y
    rw [h] at he
    exact he.symm
  · rintro rfl
    exact sharedSplit_update w z b hz

theorem sharedSectorCopy_gram {N : ℕ} (w : Fin N) :
    (sharedSectorCopy w)ᴴ * sharedSectorCopy w = sharedBitZero w ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  have hs (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = (if p then 1 else 0) := by
    split <;> simp
  ext ⟨z,b⟩ ⟨t,c⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,sharedSectorCopy,Qatlib.Foundations.PureStateMath.Ket]
  by_cases hz : z w = false
  · have heq (y : Reg N) : (z,b) = sharedSplit w y ↔ y = Function.update z w b := by
      rw [eq_comm,sharedSplit_eq_iff w y z b hz]
    simp_rw [heq]
    simp only [hs,ite_mul,one_mul,zero_mul]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [sharedSplit_update w z b hz]
    by_cases hzt : z = t <;> by_cases hbc : b = c <;>
      simp_all [sharedBitZero,Matrix.kroneckerMap_apply] <;> aesop
  · have hne (y : Reg N) : (z,b) ≠ sharedSplit w y := by
      intro h
      have hh := congrArg (fun p : Reg N × Bool => p.1 w) h
      simp [sharedSplit] at hh
      exact hz hh
    simp [hne,sharedBitZero,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,Matrix.one_apply,hz]

theorem sharedSectorCopy_range {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (w : Fin N) (M : Matrix (Reg N) J ℂ) (hM : sharedBitZero w * M = M) :
    ((sharedSectorCopy w)ᴴ * sharedSectorCopy w) * (M ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      M ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  rw [sharedSectorCopy_gram, ← Matrix.mul_kronecker_mul,hM,Matrix.one_mul]

theorem sharedSectorCopy_isometry {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (w : Fin N) (M : Matrix (Reg N) J ℂ) (hM : sharedBitZero w * M = M) (hG : Mᴴ*M=1) :
    (sharedSectorCopy w * (M ⊗ₖ (1 : Matrix Bool Bool ℂ)))ᴴ *
      (sharedSectorCopy w * (M ⊗ₖ (1 : Matrix Bool Bool ℂ))) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (M ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ *
        (((sharedSectorCopy w)ᴴ * sharedSectorCopy w) * (M ⊗ₖ (1 : Matrix Bool Bool ℂ))) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [sharedSectorCopy_range w M hM,Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hG,Matrix.one_mul]
      simp

def sharedSectorCopyRef {N : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (w : Fin N) :
    Matrix (Reg N × R) (Reg N × (Bool × R)) ℂ :=
  fun y z => Qatlib.Foundations.PureStateMath.Ket ((Function.update y.1 w false),(y.1 w,y.2)) z

theorem sharedSectorCopyRef_coisometry {N : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (w : Fin N) : sharedSectorCopyRef (R := R) w * (sharedSectorCopyRef (R := R) w)ᴴ = 1 := by
  have hi : Function.Injective (fun y : Reg N × R =>
      ((Function.update y.1 w false),(y.1 w,y.2))) := by
    intro x y h
    apply Prod.ext
    · have hs : sharedSplit w x.1 = sharedSplit w y.1 := by
        apply Prod.ext
        · exact congrArg (fun z : Reg N × (Bool × R) => z.1) h
        · exact congrArg (fun z : Reg N × (Bool × R) => z.2.1) h
      exact (sharedSplit_injective w) hs
    · exact congrArg (fun z => z.2.2) h
  ext x y
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,sharedSectorCopyRef,Qatlib.Foundations.PureStateMath.Ket,hi.eq_iff,Matrix.one_apply,eq_comm]

def sharedSectorAssociate {J R : Type*} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] :
    Matrix (J × (Bool × R)) ((J × Bool) × R) ℂ :=
  fun y x => Qatlib.Foundations.PureStateMath.Ket (x.1.1,(x.1.2,x.2)) y

theorem sharedSectorAssociate_isometry {J R : Type*} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] :
    (sharedSectorAssociate (J := J) (R := R))ᴴ * (sharedSectorAssociate (J := J) (R := R)) = 1 := by
  ext x y
  change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (x.1.1,(x.1.2,x.2))) (Qatlib.Foundations.PureStateMath.Ket (y.1.1,(y.1.2,y.2))) = _
  rw [inner_ket_ket]
  simp [Matrix.one_apply,Prod.ext_iff,and_assoc]

theorem sharedSector_reference_factor {N : ℕ} {J R : Type*} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (w : Fin N) (M : Matrix (Reg N) J ℂ) :
    (sharedSectorCopy w * (M ⊗ₖ (1 : Matrix Bool Bool ℂ))) ⊗ₖ (1 : Matrix R R ℂ) =
      sharedSectorCopyRef (R := R) w * (M ⊗ₖ (1 : Matrix (Bool × R) (Bool × R) ℂ)) * (sharedSectorAssociate (J := J) (R := R)) := by
  have hleft (A : Matrix (Reg N × (Bool × R)) (J × (Bool × R)) ℂ) (y : Reg N × R) (a : J × (Bool × R)) :
      (sharedSectorCopyRef (R := R) w * A) y a = A (Function.update y.1 w false,(y.1 w,y.2)) a := by
    simp [Matrix.mul_apply,sharedSectorCopyRef,Qatlib.Foundations.PureStateMath.Ket]
  have hright (A : Matrix (Reg N × R) (J × (Bool × R)) ℂ) (y : Reg N × R) (a : (J × Bool) × R) :
      (A * (sharedSectorAssociate (J := J) (R := R))) y a = A y (a.1.1,(a.1.2,a.2)) := by
    simp [Matrix.mul_apply,sharedSectorAssociate,Qatlib.Foundations.PureStateMath.Ket]
  ext ⟨y,α⟩ ⟨⟨a,b⟩,β⟩
  rw [hright,hleft]
  simp only [Matrix.kroneckerMap_apply,sharedSectorCopy_kronecker,Matrix.one_apply,Prod.mk.injEq]
  by_cases hb : y w = b <;> by_cases hr : α = β <;> simp [hb,hr]

theorem sharedIsometry_norm {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) (hM : Mᴴ*M=1) : ‖M‖ ≤ 1 := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self M
  rw [hM] at hn
  have ho := IsStarProjection.norm_le (1 : Matrix J J ℂ) (IsStarProjection.one _)
  nlinarith [norm_nonneg M]

theorem sharedSector_reference_norm {N : ℕ} {J R : Type*} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (w : Fin N) (M : Matrix (Reg N) J ℂ) :
    ‖(sharedSectorCopy w * (M ⊗ₖ (1 : Matrix Bool Bool ℂ))) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖M ⊗ₖ (1 : Matrix (Bool × R) (Bool × R) ℂ)‖ := by
  have hc := sharedIsometry_norm (sharedSectorCopyRef (R := R) w)ᴴ
    (by simpa using sharedSectorCopyRef_coisometry (R := R) w)
  rw [Matrix.l2_opNorm_conjTranspose] at hc
  have hp := sharedIsometry_norm (sharedSectorAssociate (J := J) (R := R)) sharedSectorAssociate_isometry
  rw [sharedSector_reference_factor]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)))

theorem sharedCovariant_update {N : ℕ} (w : Fin N) (U : Matrix (Reg N) (Reg N) ℂ)
    (hu : SharedCovariant w U) (x y : Reg N) (hx : x w = false) (hy : y w = false) (b : Bool) :
    U (Function.update y w b) (Function.update x w b) = U y x := by
  cases b
  · rw [show Function.update y w false = y by rw [← hy,Function.update_eq_self],
      show Function.update x w false = x by rw [← hx,Function.update_eq_self]]
  · simpa [sharedToggle,hx,hy] using hu x y

theorem sharedSectorCopy_intertwine {N : ℕ} (w : Fin N) (U : Matrix (Reg N) (Reg N) ℂ)
    (hb : PreservesBit w U) (hc : SharedCovariant w U) :
    U * sharedSectorCopy w = sharedSectorCopy w * (U ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
  ext y ⟨z,b⟩
  rw [sharedSectorCopy_kronecker]
  by_cases hz : z w = false
  · have heq (t : Reg N) : (z,b) = sharedSplit w t ↔ t = Function.update z w b := by
      rw [eq_comm,sharedSplit_eq_iff w t z b hz]
    simp only [Matrix.mul_apply,sharedSectorCopy,Qatlib.Foundations.PureStateMath.Ket]
    simp_rw [heq]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    by_cases hy : y w = b
    · simp only [if_pos hy]
      have ht := sharedCovariant_update w U hc z (Function.update y w false) hz (by simp) b
      simpa [← hy,Function.update_eq_self] using ht
    · simp only [if_neg hy]
      exact hb _ y (by simpa using hy)
  · have hne (t : Reg N) : (z,b) ≠ sharedSplit w t := by
      intro h
      have hh := congrArg (fun p : Reg N × Bool => p.1 w) h
      simp [sharedSplit] at hh
      exact hz hh
    simp only [Matrix.mul_apply,sharedSectorCopy,Qatlib.Foundations.PureStateMath.Ket]
    simp only [hne,if_false,mul_zero,Finset.sum_const_zero]
    by_cases hy : y w = b
    · simp only [if_pos hy,mul_one]
      exact (hb z (Function.update y w false) (by simpa using Ne.symm hz)).symm
    · simp [hy]

theorem sharedBitZero_fixed {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (w : Fin N) (M : Matrix (Reg N) J ℂ) (hM : ∀ y a, y w ≠ false → M y a = 0) :
    sharedBitZero w * M = M := by
  ext y a
  rw [sharedBitZero,Matrix.diagonal_mul]
  by_cases hy : y w = false
  · simp [hy]
  · simp [hy,hM y a hy]

theorem sharedSectorCopy_error {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (w : Fin N) (U H : Matrix (Reg N) (Reg N) ℂ) (A : Matrix (Reg N) J ℂ)
    (hb : PreservesBit w U) (hc : SharedCovariant w U) (hA : sharedBitZero w * A = A) :
    (U-sharedSectorCopy w * (H ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (sharedSectorCopy w)ᴴ) *
        (sharedSectorCopy w * (A ⊗ₖ (1 : Matrix Bool Bool ℂ))) =
      sharedSectorCopy w * (((U-H)*A) ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
  have hU : U * (sharedSectorCopy w * (A ⊗ₖ (1 : Matrix Bool Bool ℂ))) =
      sharedSectorCopy w * ((U*A) ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
    rw [← Matrix.mul_assoc,sharedSectorCopy_intertwine w U hb hc,Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hH : (sharedSectorCopy w * (H ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (sharedSectorCopy w)ᴴ) *
      (sharedSectorCopy w * (A ⊗ₖ (1 : Matrix Bool Bool ℂ))) =
      sharedSectorCopy w * ((H*A) ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
    calc
      _ = sharedSectorCopy w * (H ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
          (((sharedSectorCopy w)ᴴ * sharedSectorCopy w) * (A ⊗ₖ (1 : Matrix Bool Bool ℂ))) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [sharedSectorCopy_range w A hA,Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [Matrix.sub_mul,hU,hH,Matrix.sub_mul]
  have hk : (U*A-H*A) ⊗ₖ (1 : Matrix Bool Bool ℂ) =
      (U*A) ⊗ₖ (1 : Matrix Bool Bool ℂ) - (H*A) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
    ext ⟨i,b⟩ ⟨j,c⟩
    simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul]
  rw [hk,Matrix.mul_sub]

theorem sharedSectorCopy_sandwich {N : ℕ} (w : Fin N)
    (H : Matrix (Reg N) (Reg N) ℂ) (y x : Reg N) :
    (sharedSectorCopy w * (H ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (sharedSectorCopy w)ᴴ) y x =
      H (Function.update y w false) (Function.update x w false) * (if y w = x w then 1 else 0) := by
  have hr (M : Matrix (Reg N) (Reg N × Bool) ℂ) :
      (M * (sharedSectorCopy w)ᴴ) y x = M y (sharedSplit w x) := by
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,sharedSectorCopy,Qatlib.Foundations.PureStateMath.Ket]
  rw [hr,sharedSectorCopy_mul]
  simp [Matrix.kroneckerMap_apply,Matrix.one_apply,sharedSplit]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
