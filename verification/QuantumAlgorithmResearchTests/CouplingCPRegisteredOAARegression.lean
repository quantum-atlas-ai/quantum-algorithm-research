import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredOAA
import QuantumAlgorithmResearchTests.CouplingCPRegisteredArithmeticRegression
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual load/SELECT/unload and three-call OAA, full selector and target
columns, fixed-raw-input reference error and the same emitted word's bill.
The two parity fixtures exercise different actual decrement branches. -/
namespace Qatlib.CouplingCPRegisteredOAARegression
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredFrame
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
attribute [local irreducible] RegisteredArithmetic.arithmetic width full

-- Literal all-selector/target, all-physical-output equality; no output witness.
example (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    finiteCodeWordMatrix (width w b hb) (full w b hb)*columns w b hb x (fun _ => false)=
      finiteCodeWordMatrix (width w b hb)
        (Dyadic.rationalOAACode (probability w x) false false (selector w b hb) (flagSlot w b hb)
          (target w b hb) (work w b hb))*columns w b hb x (fun _ => false) := by
  exact actual_eq_static_columns w b hb x hv hu

-- Varying raw parameters and arbitrary complex selector/target vectors retain
-- exact action. This does not assert the unproved uniform parameter error.
example (w b : ℕ) (hb : 0<b) (T : Type) [Fintype T]
    (x : T → Reg (2*w)) (a : T → ℂ) (ψ : T → Qatlib.Foundations.PureStateMath.QState (Reg b × Bool))
    (hv : ∀ t, 0<booleanWordLSBValue w (booleanWordAdderRight w (x t)))
    (hu : ∀ t, booleanWordLSBValue w (booleanWordAdderLeft w (x t))≤
      booleanWordLSBValue w (booleanWordAdderRight w (x t))) :
    ApplyGate (finiteCodeWordMatrix (width w b hb) (full w b hb))
      (∑ t, a t • (columns w b hb (x t) (fun _ => false) *ᵥ ψ t)) =
      ∑ t, a t • (columns w b hb (x t) (fun _ => false) *ᵥ
        (smallOAA b (smallBlock b (probability w (x t))) *ᵥ ψ t)) := by
  exact full_coherent w b hb T x a ψ hv hu

private theorem five_pos : 0 < 5 := by decide

-- Nontrivial precision: 12/2^5=3/8, every physical output row and arbitrary R.
example {R : Type} [Fintype R] [DecidableEq R] (w : ℕ) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let p := probability w x
    ‖(((finiteCodeWordMatrix (width w 5 five_pos) (full w 5 five_pos)-
      wireGate (width w 5 five_pos) (target w 5 five_pos)
        (Dyadic.realRotation (Dyadic.signedRoot false (1-p)) (Dyadic.signedRoot false p)))*
        inputColumns w 5 five_pos x) ⊗ₖ (1 : Matrix R R ℂ))‖≤3/8 := by
  simpa only [show (12/((2^5 : ℕ) : ℝ))=(3/8 : ℝ) from by norm_num] using
    full_reference_error (R:=R) w 5 five_pos (by decide) x hv hu

example (w b : ℕ) (hb : 0<b) :
    (full w b hb).length=2*(load w b hb).length+3*(select w b hb).length+
      14*b+4*Dyadic.mcxCost b+18 ∧
    GateCount (finiteCodeCircuit (width w b hb) (full w b hb))=(full w b hb).length ∧
    QueryCount (finiteCodeCircuit (width w b hb) (full w b hb))=0 := by
  have h := full_resources w b hb
  exact ⟨h.2.2.2.1,h.2.2.1,h.2.1⟩

-- (1,5) decrements cosine; (4,5) has raw cosine0 and decrements sine.
def repairInput : Fin 2 → Reg 6 := ![
  ![true,false,false,true,false,true], ![false,false,true,true,false,true]]
def repairProb : Fin 2 → ℚ := ![1/5,4/5]
def repairNumeric : RegisteredArithmetic.Field 2 → Bool
  | .cosine j => booleanWordEncode 2 0 j
  | .sine j => booleanWordEncode 2 0 j
  | .boundary0 j => booleanWordEncode 3 2 j
  | .boundary1 j => booleanWordEncode 3 4 j
  | .scale j => booleanWordEncode 3 4 j

example (t : Fin 2) : (RegisteredArithmetic.arithmetic 3 2 (by decide)).value (repairInput t)=repairNumeric := by
  have hv : 0<booleanWordLSBValue 3 (booleanWordAdderRight 3 (repairInput t)) := by fin_cases t <;> decide
  have hu : booleanWordLSBValue 3 (booleanWordAdderLeft 3 (repairInput t))≤
      booleanWordLSBValue 3 (booleanWordAdderRight 3 (repairInput t)) := by fin_cases t <;> decide
  have hp : ((booleanWordLSBValue 3 (booleanWordAdderLeft 3 (repairInput t)) : ℚ)/
      (booleanWordLSBValue 3 (booleanWordAdderRight 3 (repairInput t)) : ℚ))=repairProb t := by
    fin_cases t <;> norm_num [repairInput,repairProb,boolean_word_lsb_value,
      booleanWordAdderLeft,booleanWordAdderRight,Fin.sum_univ_succ]
  have h := RegisteredArithmetic.value_expected 3 2 (by decide) (repairInput t) hv hu
  rw [hp] at h
  apply h.trans
  fin_cases t <;> funext f <;> cases f <;>
    norm_num [RegisteredArithmetic.expected,repairProb,repairNumeric,Dyadic.rationalPair,Dyadic.rootCount,
      Dyadic.signedCount,Dyadic.parityRepair,Dyadic.towardZero,Dyadic.rationalE0,Dyadic.rationalE1,
      Dyadic.rationalE2,Dyadic.countBin0,Dyadic.countBin1,Dyadic.countBin2,Dyadic.countSlack,Int.toNat]

-- End-to-end source-loaded SELECT for 1/2 and nonreduced2/6: all four labels,
-- both target columns, full phase, and all source output fields zero again.
def selectInput : Fin 2 → Reg 6 := ![
  CouplingCPRegisteredArithmeticRegression.inputs 2,
  CouplingCPRegisteredArithmeticRegression.inputs 3]
def selectProb : Fin 2 → ℚ := ![1/2,1/3]

example (r : Fin 2) (j : Fin 4) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width 3 2 (by decide)) (word 3 2 (by decide)))
      (Qatlib.Foundations.PureStateMath.Ket (pack 3 2 (by decide) (selectInput r) (fun _ => false) (booleanWordEncode 2 j.val) t)) =
      (if j.val=2 then (-1 : ℂ) else if j.val=3 ∧ t=true then -1 else 1) •
        Qatlib.Foundations.PureStateMath.Ket (pack 3 2 (by decide) (selectInput r) (fun _ => false) (booleanWordEncode 2 j.val)
          (t ^^ decide (j.val=3))) := by
  have hv : 0<booleanWordLSBValue 3 (booleanWordAdderRight 3 (selectInput r)) := by fin_cases r <;> decide
  have hu : booleanWordLSBValue 3 (booleanWordAdderLeft 3 (selectInput r))≤
      booleanWordLSBValue 3 (booleanWordAdderRight 3 (selectInput r)) := by fin_cases r <;> decide
  have hl : booleanWordLSBValue 3 (booleanWordAdderLeft 3 (selectInput r))=(![1,2] r : ℕ) := by
    fin_cases r <;> decide
  have hr : booleanWordLSBValue 3 (booleanWordAdderRight 3 (selectInput r))=(![2,6] r : ℕ) := by
    fin_cases r <;> decide
  have hp : probability 3 (selectInput r)=selectProb r := by
    unfold probability
    rw [hl,hr]
    fin_cases r <;> norm_num [selectProb]
  have hy : booleanWordLSBValue 2 (booleanWordEncode 2 j.val)=j.val := by
    rw [boolean_word_encode_value]
    exact Nat.mod_eq_of_lt j.isLt
  have he0 : Dyadic.rationalE0 (selectProb r) 2 false false=2 := by
    fin_cases r <;> norm_num [selectProb,Dyadic.rationalE0,Dyadic.rationalPair,Dyadic.rootCount,
      Dyadic.signedCount,Dyadic.parityRepair,Dyadic.towardZero,Dyadic.countBin0,Dyadic.countSlack,Int.toNat]
  have he1 : Dyadic.rationalE1 (selectProb r) 2 false false=3 := by
    fin_cases r <;> norm_num [selectProb,Dyadic.rationalE1,Dyadic.rationalPair,Dyadic.rootCount,
      Dyadic.signedCount,Dyadic.parityRepair,Dyadic.towardZero,Dyadic.countBin0,Dyadic.countBin1,Dyadic.countSlack,Int.toNat] <;> decide +revert
  have he2 : Dyadic.rationalE2 (selectProb r) 2 false false=4 := by
    fin_cases r <;> norm_num [selectProb,Dyadic.rationalE2,Dyadic.rationalPair,Dyadic.rootCount,
      Dyadic.signedCount,Dyadic.parityRepair,Dyadic.towardZero,Dyadic.countBin0,Dyadic.countBin1,Dyadic.countBin2,Dyadic.countSlack,Int.toNat] <;> decide +revert
  have h := basis 3 2 (by decide) (selectInput r) (booleanWordEncode 2 j.val) t hv hu
  dsimp only at h
  rw [hp,hy] at h
  simp only [Dyadic.selectKind,he0,he1,he2] at h
  fin_cases j <;> cases t <;> simpa [Dyadic.phaseSign] using h

end Qatlib.CouplingCPRegisteredOAARegression
