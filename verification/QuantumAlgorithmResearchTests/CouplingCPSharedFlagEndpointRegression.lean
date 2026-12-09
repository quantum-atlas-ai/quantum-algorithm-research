import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedFlagControlEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict physical sector encoding and full coherent-control reference error. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace Tests.CouplingCPSharedFlagEndpoint
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

example {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    finiteWordLegal (sharedWidth s r q) (sharedOuterReflectionWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) =
      sharedOuterReflectionBill s r q v ∧
    sharedOuterReflectionBill s r q v ≤ 17 * sharedReflectionBill s r q v ∧
    (sharedFlagFrame s r q)ᴴ * sharedFlagFrame s r q = 1 ∧
    (sharedFlagDirectionMatrix s r q v)ᴴ * sharedFlagDirectionMatrix s r q v = 1 ∧
    sharedFlagControlledReflectionMatrix s r q v ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) -
        sharedFlagControlledReflectionMatrix s r q v) * sharedFlagFrame s r q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤ 4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) ∧
    (∀ x y : Reg (sharedWidth s r q), x (sharedOuterExtra s r q) = false →
      y (sharedOuterExtra s r q) ≠ false →
      finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) y x = 0) := sharedFlagControlledReflection_endpoint s r q hq v hs hv

example {N : ℕ} (w : Fin N) : sharedSectorCopy w * (sharedSectorCopy w)ᴴ = 1 ∧
    (sharedSectorCopy w)ᴴ * sharedSectorCopy w = sharedBitZero w ⊗ₖ (1 : Matrix Bool Bool ℂ) :=
  ⟨sharedSectorCopy_coisometry w,sharedSectorCopy_gram w⟩

example (s r q : ℕ) (x : Reg (sharedWidth s r q)) :
    CleanWorkFrame (sharedReflectFlag s r q) (sharedFlagFreshWork s r q) x ↔
      ∃ a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q), ∃ b : Bool,
        x = Function.update a.val (sharedOuterFlag s r q) b := sharedFlagFrame_covers s r q x

example (s r q : ℕ) (y : Reg (sharedWidth s r q))
    (a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) (b : Bool) :
    sharedFlagFrame s r q y (a,b) = Qatlib.Foundations.PureStateMath.Ket (Function.update a.val (sharedOuterFlag s r q) b) y :=
  sharedFlagFrame_entry s r q y a b

example (s r q : ℕ) (v : List ℚ) : sharedFlagReflectionMatrix s r q v =
    1-(2 : ℂ) • (sharedFlagDirectionMatrix s r q v * (sharedFlagDirectionMatrix s r q v)ᴴ) :=
  sharedFlagReflection_projector s r q v

example {R : Type*} [Fintype R] [DecidableEq R] (s q : ℕ) (hq : 2 ≤ q) :
    ‖((finiteCodeWordMatrix (sharedWidth s 0 q) (sharedOuterReflectionWord s 0 q [-2]) -
        sharedFlagControlledReflectionMatrix s 0 q [-2]) * sharedFlagFrame s 0 q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ = 0 := by
  have h := sharedFlagControlledReflection_error (R := R) s 0 q hq [-2] (by norm_num)
    (by exact ⟨-2,by simp,by norm_num⟩)
  apply le_antisymm _ (norm_nonneg _)
  simpa using h

-- The singleton minus sign is an observable control-relative phase.
example (s q : ℕ) (a : Fin (2^s)) (b : Bool) :
    let x := Function.update (sharedRegister s 0 q a.val 0) (sharedOuterFlag s 0 q) b
    sharedFlagControlledReflectionMatrix s 0 q [-2] x x = if b then (-1 : ℂ) else 1 := by
  let z := sharedRegister s 0 q a.val 0
  have hz : z (sharedOuterFlag s 0 q) = false :=
    sharedRegister_aux s 0 q a.val 0 _ (by dsimp [sharedOuterFlag]; unfold sharedPreparedCount; omega)
  have h := congrFun (sharedDirectionReflection_basis_action s 0 q [-2] a ⟨0,by simp⟩) z
  rw [native_matrix_ket_entry] at h
  norm_num [directionNormSq,directionMass,Qatlib.Foundations.PureStateMath.Ket,z] at h
  cases b
  · simp [sharedFlagControlledReflectionMatrix]
  · dsimp only [sharedFlagControlledReflectionMatrix]
    simp only [Function.update_self,ite_true]
    change sharedFlagReflectionMatrix s 0 q [-2] (Function.update z (sharedOuterFlag s 0 q) true)
      (Function.update z (sharedOuterFlag s 0 q) true) = -1
    rw [sharedFlagReflectionMatrix,sharedSectorCopy_sandwich]
    simp only [Function.update_self,Function.update_idem,ite_true,mul_one]
    rw [show Function.update z (sharedOuterFlag s 0 q) false = z by rw [← hz,Function.update_eq_self]]
    exact h

example (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) -
        sharedFlagControlledReflectionMatrix s r q v) * sharedFlagFrame s r q) ⊗ₖ
          (1 : Matrix Empty Empty ℂ)‖ ≤ 4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) :=
  sharedFlagControlledReflection_error s r q hq v hs hv

-- Reverse Gram is not the identity on the larger physical-by-bit carrier.
example :
    let w : Fin 1 := ⟨0,by decide⟩
    let x : Reg 1 × Bool := (fun _ => true,false)
    ((sharedSectorCopy w)ᴴ * sharedSectorCopy w) x x = 0 ∧
      (1 : Matrix (Reg 1 × Bool) (Reg 1 × Bool) ℂ) x x = 1 := by
  dsimp only
  rw [sharedSectorCopy_gram]
  simp [sharedBitZero,Matrix.kroneckerMap_apply]

-- The previous target embeds only flag0 and is identity on flag1.
-- Together with the singleton target's -1 above this detects the old
-- invalid operation of dropping its input premise without lifting V.
example (s r q : ℕ) (v : List ℚ) (y : Reg (sharedWidth s r q))
    (hy : y (sharedOuterFlag s r q) = true) : sharedDirectionReflectionMatrix s r q v y y = 1 := by
  have hz (a : Fin (2^s)) : sharedDirectionMatrix s r q v y a = 0 := by
    have h := congrArg (fun M => M y a) (sharedDirectionMatrix_outer_zero s r q v)
    simp only [sharedBitZero,Matrix.diagonal_mul] at h
    change (if y (sharedOuterFlag s r q) = false then 1 else 0) * sharedDirectionMatrix s r q v y a =
      sharedDirectionMatrix s r q v y a at h
    simpa [hy] using h.symm
  simp [sharedDirectionReflectionMatrix,Matrix.mul_apply,hz]

end Tests.CouplingCPSharedFlagEndpoint
