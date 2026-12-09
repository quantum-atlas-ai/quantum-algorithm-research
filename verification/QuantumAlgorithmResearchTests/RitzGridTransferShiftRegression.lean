import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferShift
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferShiftResources
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped BigOperators
set_option autoImplicit false

private theorem check_q1_transfer_shift_layout :
  ∀ (n : ℕ) (a p : Bool) (x c : Reg n),
    q1TransferShiftBasis n a p x c (q1TransferShiftAWire n) = a ∧
    q1TransferShiftBasis n a p x c (q1TransferShiftPWire n) = p ∧
    (∀ i : Fin n, q1TransferShiftBasis n a p x c
      (q1TransferShiftDataWire n i) = x i) ∧
    (∀ i : Fin n, q1TransferShiftBasis n a p x c
      (q1TransferShiftBorrowWire n i) = c i)
 :=
  q1_transfer_shift_layout

private theorem check_q1_transfer_shift_resources :
  ∀ n : ℕ,
    reflectionLegal (q1TransferShiftSteps n) ∧
    (q1TransferShiftSteps n).length = (if n = 0 then 0 else 33*n-2) ∧
    QueryCount (reflectionCompile (q1TransferShiftSteps n)) = 0 ∧
    GateCount (reflectionCompile (q1TransferShiftSteps n)) =
      (q1TransferShiftSteps n).length ∧
    reflectionProgramMatrix (q1TransferShiftSteps n) ∈
      Matrix.unitaryGroup (Reg (q1TransferShiftWidth n)) ℂ
 :=
  q1_transfer_shift_resources

private theorem check_q1_transfer_shift_codes :
  ∀ n : ℕ,
    finiteWordLegal (q1TransferShiftWidth n) (q1TransferShiftCodes n) = true ∧
    finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftCodes n) =
      reflectionCompile (q1TransferShiftSteps n) ∧
    (q1TransferShiftCodes n).length = (if n = 0 then 0 else 33*n-2) ∧
    QueryCount (finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftCodes n)) = 0 ∧
    GateCount (finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftCodes n)) =
      (q1TransferShiftCodes n).length ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n)),
      finiteWordRun (q1TransferShiftWidth n) (q1TransferShiftCodes n) ψ =
        some (Run (1 : Matrix (Reg (q1TransferShiftWidth n))
          (Reg (q1TransferShiftWidth n)) ℂ)
          (reflectionCompile (q1TransferShiftSteps n)) ψ)) :=
  q1_transfer_shift_codes

-- The zero-bit data register still has both controls; its actual finite word
-- is empty, and the rejecting interpreter returns the original full state.
example : q1TransferShiftWidth 0 = 2 := rfl
example : q1TransferShiftCodes 0 = [] := rfl
example (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 2)) :
    finiteWordRun 2 (q1TransferShiftCodes 0) ψ = some ψ := by
  rfl

-- Concrete emitted tags test the special one-bit case and the first borrow
-- propagation/cleanup case without interpreting a macro Toffoli as one gate.
example : (q1TransferShiftCodes 1).length = 31 := by decide
example : (q1TransferShiftCodes 2).length = 64 := by decide
example : finiteWordLegal (q1TransferShiftWidth 1) (q1TransferShiftCodes 1) = true := by
  decide
example : finiteWordLegal (q1TransferShiftWidth 2) (q1TransferShiftCodes 2) = true := by
  decide

example (n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n))) :
    finiteWordRun (q1TransferShiftWidth n) (q1TransferShiftCodes n) ψ =
      some (Run (1 : Matrix (Reg (q1TransferShiftWidth n))
        (Reg (q1TransferShiftWidth n)) ℂ)
        (reflectionCompile (q1TransferShiftSteps n)) ψ) :=
  (q1_transfer_shift_codes n).2.2.2.2.2 ψ

private theorem check_q1_transfer_shift_basis :
  ∀ (n : ℕ) (a p : Bool) (x : Reg n),
    Run (1 : Matrix (Reg (q1TransferShiftWidth n))
      (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftSteps n))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n a p x)) =
    Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n a p (q1TransferShiftOutput n a p x))
 :=
  q1_transfer_shift_basis

private theorem check_q1_transfer_shift_value :
  ∀ (n : ℕ) (a p : Bool) (x : Reg n),
    booleanWordLSBValue n (q1TransferShiftOutput n a p x) =
      if a && p then (booleanWordLSBValue n x + 2^n - 1) % 2^n
      else booleanWordLSBValue n x
 :=
  q1_transfer_shift_value

private theorem check_q1_transfer_shift_coherent :
  ∀ (n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool × Reg n)),
    Run (1 : Matrix (Reg (q1TransferShiftWidth n))
      (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftSteps n)) (q1TransferShiftEmbed n ψ) =
    ∑ z : Bool × Bool × Reg n, ψ z • Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n z.1 z.2.1
      (q1TransferShiftOutput n z.1 z.2.1 z.2.2)) :=
  q1_transfer_shift_coherent

-- A false control preserves arbitrary data in the actual complete local word.
example (n : ℕ) (x : Reg n) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n))
      (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftSteps n))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n false true x)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n false true x) := by
  have h : q1TransferShiftOutput n false true x = x := by
    funext i
    simp [q1TransferShiftOutput, q1TransferShiftBorrow]
  simpa only [h] using
    q1_transfer_shift_basis n false true x

-- The all-zero wrap exercises every borrow stage and its reverse cleanup.
example :
    Run (1 : Matrix (Reg (q1TransferShiftWidth 3))
      (Reg (q1TransferShiftWidth 3)) ℂ)
      (reflectionCompile (q1TransferShiftSteps 3))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput 3 true true (fun _ => false))) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput 3 true true (fun _ => true)) := by
  have h : q1TransferShiftOutput 3 true true (fun _ => false) = (fun _ => true) := by
    decide
  simpa only [h] using q1_transfer_shift_basis 3 true true (fun _ => false)

-- 4 -> 3 catches reversed carry direction and incomplete high-bit cleanup.
example :
    Run (1 : Matrix (Reg (q1TransferShiftWidth 3))
      (Reg (q1TransferShiftWidth 3)) ℂ)
      (reflectionCompile (q1TransferShiftSteps 3))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput 3 true true (fun i => decide (i.val = 2)))) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput 3 true true (fun i => decide (i.val < 2))) := by
  have h : q1TransferShiftOutput 3 true true (fun i => decide (i.val = 2)) =
      (fun i => decide (i.val < 2)) := by decide
  simpa only [h] using q1_transfer_shift_basis 3 true true (fun i => decide (i.val = 2))

-- An arbitrary joint control/data vector retains its relative complex phases.
example (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool × Reg 2)) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth 2))
      (Reg (q1TransferShiftWidth 2)) ℂ)
      (reflectionCompile (q1TransferShiftSteps 2)) (q1TransferShiftEmbed 2 ψ) =
      ∑ z : Bool × Bool × Reg 2, ψ z • Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput 2 z.1 z.2.1
        (q1TransferShiftOutput 2 z.1 z.2.1 z.2.2)) :=
  q1_transfer_shift_coherent 2 ψ

#print axioms q1_transfer_shift_basis
#print axioms q1_transfer_shift_value
#print axioms q1_transfer_shift_coherent

#print axioms q1_transfer_shift_layout
#print axioms q1_transfer_shift_resources
#print axioms q1_transfer_shift_codes

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
