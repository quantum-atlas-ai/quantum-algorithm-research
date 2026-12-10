import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedOuterControl
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict complete-amplitude spectator and actual outer-control contracts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPSharedOuterControl
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical

-- The emitted reflection is independent of each allocated outer spectator,
-- even for arbitrary dirty reflection/preparation auxiliary inputs.
example (s r q : ℕ) (v : List ℚ) (w : Fin (sharedWidth s r q))
    (hw : (sharedOuterFlag s r q).val ≤ w.val) :
    (∀ x y : Reg (sharedWidth s r q), y w ≠ x w →
      finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) y x = 0) ∧
    (∀ x y : Reg (sharedWidth s r q),
      finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v)
          (sharedToggle w y) (sharedToggle w x) =
        finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) y x) :=
  sharedReflection_outside_spectator s r q v w hw

-- Both coherent branches, all output rows, only the necessary extra-zero input.
example (s r q : ℕ) (v : List ℚ) :
    finiteWordLegal (sharedWidth s r q) (sharedOuterReflectionWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) =
      ((sharedReflectionNativeAt s r q v).map sharedControlCost).sum ∧
    ((sharedReflectionNativeAt s r q v).map sharedControlCost).sum ≤
      17 * sharedReflectionBill s r q v ∧
    (∀ x y : Reg (sharedWidth s r q), x (sharedOuterExtra s r q) = false →
      finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) y x =
        if x (sharedOuterFlag s r q) then
          finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) y x
        else (1 : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) y x) ∧
    (∀ x y : Reg (sharedWidth s r q), x (sharedOuterExtra s r q) = false →
      y (sharedOuterExtra s r q) ≠ false →
      finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) y x = 0) :=
  sharedOuterReflection_endpoint s r q v

example (s r q : ℕ) (v : List ℚ) :
    sharedLower (sharedReflectionNativeAt s r q v) = sharedReflectionWord s r q v := rfl

-- Shifted actual layout, including the r=0 singleton case; the outer
-- flag and extra are excluded from every active body wire.
example : (sharedOuterFlag 0 0 2).val = 13 ∧
    (sharedOuterExtra 0 0 2).val = 14 ∧
    (sharedReflectionWires 0 0 2).map Fin.val = [7,0,1,2,3,4,5,6,8,9,10,11,12] := by decide +kernel

-- Bit preservation by itself permits a conditional minus phase.
example {N : ℕ} (w : Fin N) :
    PreservesBit w (finiteCodeWordMatrix N (nativeGateCode (.z w))) ∧
    ¬ SharedCovariant w (finiteCodeWordMatrix N (nativeGateCode (.z w))) := by
  constructor
  · intro x y hxy
    have hne : y ≠ x := fun h => hxy (congrFun h w)
    rw [← native_matrix_ket_entry (finiteCodeWordMatrix N (nativeGateCode (.z w))) x y]
    simp only [nativeGateCode,zCode_action,Pi.smul_apply,smul_eq_mul]
    simp [Qatlib.Foundations.PureStateMath.Ket,hne]
  · intro h
    let x : Reg N := fun _ => false
    have he := h x x
    rw [← native_matrix_ket_entry (finiteCodeWordMatrix N (nativeGateCode (.z w)))
        (sharedToggle w x) (sharedToggle w x),
      ← native_matrix_ket_entry (finiteCodeWordMatrix N (nativeGateCode (.z w))) x x] at he
    simp only [nativeGateCode,zCode_action,Pi.smul_apply,smul_eq_mul] at he
    norm_num [sharedToggle,x,Qatlib.Foundations.PureStateMath.Ket] at he

end Tests.CouplingCPSharedOuterControl
