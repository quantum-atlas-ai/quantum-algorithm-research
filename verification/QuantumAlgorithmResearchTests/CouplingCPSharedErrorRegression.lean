import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict actual preparation, normalized signed target and reference error.
No cleanup of actual intermediate or final auxiliary bits is a premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace Tests.CouplingCPSharedError
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

example {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ) (hq : 2 ≤ q)
    (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    finiteWordLegal (sharedWidth s r q) (sharedPreparationWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedPreparationWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedPreparationWord s r q v)) =
      sharedPreparationBill s r q v ∧
    sharedPreparationBill s r q v ≤ (2^r-1) *
      (2*(32*r+1)+17*(36*q*(32*q+1)+134*q+186)) + v.length * (2*(32*r+1)+4) ∧
    sharedWidth s r q ≤ s+4*r+4*q+7 ∧
    (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q)ᴴ *
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q) = 1 ∧
    (sharedDirectionMatrix s r q v)ᴴ * sharedDirectionMatrix s r q v = 1 ∧
    ‖(finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q -
        sharedDirectionMatrix s r q v) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ((2^r-1 : ℕ) : ℝ) * (12 / ((2^q : ℕ) : ℝ)) :=
  sharedPreparation_direction_endpoint s r q hq v hs hv

example {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ) (hq : 2 ≤ q)
    (v : List ℚ) (hs : v.length = 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖(finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q -
        sharedDirectionMatrix s r q v) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ((2^r-1 : ℕ) : ℝ) * (12 / ((2^q : ℕ) : ℝ)) :=
  sharedPreparation_direction_error s r q hq v hs.le hv

-- The target is a full physical normalized signed vector, independently
-- restated rather than an unspecified ideal-product or output certificate.
example (s r q : ℕ) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    sharedSignedIdeal v s r q * sharedInput s r q =
      (fun y a => (∑ j ∈ Finset.range (2^r),
        (((v[j]?.getD 0 : ℚ) : ℝ) / Real.sqrt ((v.map (fun x => (x*x : ℚ))).sum : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j)) y) := sharedSignedIdeal_mul_input s r q v hs hv

example (s r q : ℕ) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q)ᴴ *
        (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q) = 1 ∧
      (sharedDirectionMatrix s r q v)ᴴ * sharedDirectionMatrix s r q v = 1 :=
  ⟨sharedPreparation_input_isometry s r q v, sharedDirectionMatrix_isometry s r q v hs hv⟩

example (s r q : ℕ) : (sharedFrameInput s r q)ᴴ * sharedFrameInput s r q = 1 ∧
    workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
      sharedFrameInput s r q = sharedFrameInput s r q ∧
    workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q) *
      sharedFrameInput s r q = sharedFrameInput s r q :=
  ⟨sharedFrameInput_isometry s r q, sharedFrameInput_selector s r q, sharedFrameInput_extra s r q⟩

example (s r q : ℕ) (D : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) :
    (workColumns (sharedLocal s r q) (sharedWork s r q) D *
      workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
      workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)) *
      sharedFrameInput s r q = D * sharedInput s r q := shared_error_input_factor s r q D

example {q N : ℕ} (label : Fin q → Fin N) (flag c extra target : Fin N)
    (ws cs : List (Fin N)) (value : ℕ)
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (ht : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length) :
    workColumns flag ws
      (finiteCodeWordMatrix N (sharedLower (sharedTreeNode (1/2) target label flag c extra ws cs value)) -
        (if cs = [] then wireGate N target
          (realRotation (Real.sqrt (1/2 : ℝ)) (Real.sqrt (1/2 : ℝ))) else
          patternIdealMatrix c cs value ws target
            (realRotation (Real.sqrt (1/2 : ℝ)) (Real.sqrt (1/2 : ℝ))))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra = 0 :=
  sharedHalf_node_error_zero label flag c extra target ws cs value hd ht hw

-- Empty unsigned schedule, negative singleton and zero error budget.
example (s q : ℕ) (v : List ℚ) : sharedUnsignedWord s 0 q v = [] := rfl

example {R : Type*} [Fintype R] [DecidableEq R] (s q : ℕ) (hq : 2 ≤ q) :
    ‖(finiteCodeWordMatrix (sharedWidth s 0 q) (sharedPreparationWord s 0 q [-2]) * sharedInput s 0 q -
        sharedDirectionMatrix s 0 q [-2]) ⊗ₖ (1 : Matrix R R ℂ)‖ = 0 := by
  have h := sharedPreparation_direction_error (R := R) s 0 q hq [-2] (by norm_num)
    (by exact ⟨-2, by simp, by norm_num⟩)
  apply le_antisymm _ (norm_nonneg _)
  simpa using h

-- All physical rows and an empty finite reference are valid too.
example (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖(finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q -
        sharedDirectionMatrix s r q v) ⊗ₖ (1 : Matrix Empty Empty ℂ)‖ ≤
      ((2^r-1 : ℕ) : ℝ) * (12 / ((2^q : ℕ) : ℝ)) :=
  sharedPreparation_direction_error s r q hq v hs hv

end Tests.CouplingCPSharedError
