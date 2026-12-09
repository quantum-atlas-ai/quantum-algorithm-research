import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedHybrid
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The concrete shared input embeds into the numerical error frame

The columns are the actual outer input with system and all auxiliary bits
zero. The Gram identities and projector equations are derived from bits.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

theorem sharedRegister_outer_injective (s r q a b v w : ℕ) (ha : a < 2^s) (hb : b < 2^s)
    (he : sharedRegister s r q a v = sharedRegister s r q b w) : a = b := by
  apply (bounded_bits_iff a b s ha hb).mp
  intro i hi
  let wire : Fin (sharedWidth s r q) := ⟨i, by unfold sharedWidth; omega⟩
  have h := congrFun he wire
  simpa only [sharedRegister_outer s r q a v wire hi, sharedRegister_outer s r q b w wire hi] using h

def sharedInput (s r q : ℕ) : Matrix (Reg (sharedWidth s r q)) (Fin (2^s)) ℂ :=
  fun y a => Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val 0) y

def sharedFrameBasis (s r q outer value : ℕ) : WorkBasis (sharedLocal s r q) (sharedWork s r q) :=
  ⟨sharedRegister s r q outer value,
    sharedRegister_aux s r q outer value _ (by dsimp [sharedLocal]; omega),
    sharedRegister_work s r q outer value⟩

def sharedFrameInput (s r q : ℕ) :
    Matrix (WorkBasis (sharedLocal s r q) (sharedWork s r q)) (Fin (2^s)) ℂ :=
  fun x a => Qatlib.Foundations.PureStateMath.Ket (sharedFrameBasis s r q a.val 0) x

theorem sharedInput_isometry (s r q : ℕ) : (sharedInput s r q)ᴴ * sharedInput s r q = 1 := by
  have hi : Function.Injective (fun a : Fin (2^s) => sharedRegister s r q a.val 0) := by
    intro a b he
    exact Fin.ext (sharedRegister_outer_injective s r q a.val b.val 0 0 a.isLt b.isLt he)
  ext a b
  change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val 0)) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q b.val 0)) = _
  rw [inner_ket_ket]
  simp only [hi.eq_iff, Matrix.one_apply]

theorem sharedFrameInput_isometry (s r q : ℕ) :
    (sharedFrameInput s r q)ᴴ * sharedFrameInput s r q = 1 := by
  have hi : Function.Injective (fun a : Fin (2^s) => sharedFrameBasis s r q a.val 0) := by
    intro a b he
    exact Fin.ext (sharedRegister_outer_injective s r q a.val b.val 0 0 a.isLt b.isLt (congrArg Subtype.val he))
  ext a b
  change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (sharedFrameBasis s r q a.val 0)) (Qatlib.Foundations.PureStateMath.Ket (sharedFrameBasis s r q b.val 0)) = _
  rw [inner_ket_ket]
  simp only [hi.eq_iff, Matrix.one_apply]

theorem sharedRegister_label_zero (s r q outer value : ℕ) :
    FixedAngle.labelValue (sharedLabel s r q) (sharedRegister s r q outer value) = 0 := by
  apply (labelValue_zero_iff _ _).mpr
  intro i
  exact sharedRegister_aux _ _ _ _ _ _ (by dsimp [sharedLabel]; omega)

private theorem diagonal_columns {I J : Type*} [Fintype I] [DecidableEq I]
    (basis : J → I) (f : I → ℂ) (hf : ∀ a, f (basis a) = 1) :
    Matrix.diagonal f * Matrix.of (fun x a => Qatlib.Foundations.PureStateMath.Ket (basis a) x) = Matrix.of (fun x a => Qatlib.Foundations.PureStateMath.Ket (basis a) x) := by
  ext x a
  rw [Matrix.diagonal_mul]
  by_cases hx : x = basis a
  · subst x; simp [hf, Qatlib.Foundations.PureStateMath.Ket]
  · simp [Qatlib.Foundations.PureStateMath.Ket,hx]

theorem sharedFrameInput_selector (s r q : ℕ) :
    workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
      sharedFrameInput s r q = sharedFrameInput s r q := by
  apply diagonal_columns
  intro a
  simp only [sharedFrameBasis, sharedRegister_label_zero, ↓reduceIte]

theorem sharedFrameInput_extra (s r q : ℕ) :
    workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q) *
      sharedFrameInput s r q = sharedFrameInput s r q := by
  apply diagonal_columns
  intro a
  have he := sharedRegister_aux s r q a.val 0 (sharedExtra s r q) (by dsimp [sharedExtra]; omega)
  simp only [sharedFrameBasis, he, ↓reduceIte]

private theorem rectangular_ket {I J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) (j : J) (i : I) : M.mulVec (Qatlib.Foundations.PureStateMath.Ket j) i = M i j := by
  have hk : (Qatlib.Foundations.PureStateMath.Ket j : J → ℂ) = Pi.single j 1 := by
    funext x
    simp only [Qatlib.Foundations.PureStateMath.Ket, Pi.single_apply]
  rw [hk, Matrix.mulVec_single_one]
  rfl

theorem shared_error_input_factor (s r q : ℕ)
    (D : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) :
    (workColumns (sharedLocal s r q) (sharedWork s r q) D *
      workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
      workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)) *
      sharedFrameInput s r q = D * sharedInput s r q := by
  rw [Matrix.mul_assoc, sharedFrameInput_extra, Matrix.mul_assoc, sharedFrameInput_selector]
  ext y a
  change (workColumns _ _ D).mulVec (Qatlib.Foundations.PureStateMath.Ket (sharedFrameBasis s r q a.val 0)) y =
    D.mulVec (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val 0)) y
  rw [rectangular_ket, rectangular_ket]
  rfl

theorem sharedFrameInput_reference_norm {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ) :
    ‖sharedFrameInput s r q ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := by
  have hg : (sharedFrameInput s r q ⊗ₖ (1 : Matrix R R ℂ))ᴴ *
      (sharedFrameInput s r q ⊗ₖ (1 : Matrix R R ℂ)) = (1 : Matrix (Fin (2^s) × R) (Fin (2^s) × R) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      sharedFrameInput_isometry, Matrix.one_mul]
    simp
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (sharedFrameInput s r q ⊗ₖ (1 : Matrix R R ℂ))
  rw [hg] at hn
  have ho := IsStarProjection.norm_le (1 : Matrix (Fin (2^s) × R) (Fin (2^s) × R) ℂ) (IsStarProjection.one _)
  nlinarith [norm_nonneg (sharedFrameInput s r q ⊗ₖ (1 : Matrix R R ℂ))]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
