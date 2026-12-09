import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredArithmeticWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Strict consumers of the complete generated arithmetic, all returned fields,
phase-one XOR loading, coherent outside families and the same word's bill.
Small fixtures include endpoints and a nonreduced rational input. -/
namespace Qatlib.CouplingCPRegisteredArithmeticRegression
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredArithmetic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators

-- This literal consumer requires only legality of the original input words.
example (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤
      booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let p : ℚ := (booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)/
      (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ)
    (arithmetic w b hb).value x = fun f => match f with
      | .cosine j => booleanWordEncode b (Dyadic.rationalPair p b false false).1.toNat j
      | .sine j => booleanWordEncode b (Dyadic.rationalPair p b false false).2.toNat j
      | .boundary0 j => booleanWordEncode (b+1) (Dyadic.rationalE0 p b false false) j
      | .boundary1 j => booleanWordEncode (b+1) (Dyadic.rationalE1 p b false false) j
      | .scale j => booleanWordEncode (b+1) (Dyadic.rationalE2 p b false false) j := by
  exact value_expected w b hb x hv hu

-- Arbitrary output XOR state and complex reference/outside family; all scratch
-- bits restore. This does not project selectors or assume the computed output.
example (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (2*w+(arithmetic w b hb).nodes+outputWidth b) ↪ Fin L)
    (T : Type) [Fintype T] (bg : T → Reg L) (x : T → Reg (2*w))
    (y : T → Reg (outputWidth b)) (a : T → ℂ)
    (hv : ∀ t, 0<booleanWordLSBValue w (booleanWordAdderRight w (x t)))
    (hu : ∀ t, booleanWordLSBValue w (booleanWordAdderLeft w (x t))≤
      booleanWordLSBValue w (booleanWordAdderRight w (x t))) :
    ApplyGate (finiteCodeWordMatrix L (code w b hb e))
      (∑ t, a t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput (2*w) (arithmetic w b hb).nodes (outputWidth b) (x t) (y t)))) =
      ∑ t, a t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput (2*w) (arithmetic w b hb).nodes (outputWidth b) (x t)
          (fun j => y t j ^^ expected b ((booleanWordLSBValue w (booleanWordAdderLeft w (x t)) : ℚ)/
            (booleanWordLSBValue w (booleanWordAdderRight w (x t)) : ℚ)) (address b j)))) := by
  exact coherent w b hb e T bg x y a hv hu

example (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (2*w+(arithmetic w b hb).nodes+outputWidth b) ↪ Fin L) :
    finiteWordLegal L (code w b hb e)=true ∧
      QueryCount (finiteCodeCircuit L (code w b hb e))=0 ∧
      GateCount (finiteCodeCircuit L (code w b hb e))=(code w b hb e).length ∧
      (code w b hb e).length≤30*(256*b*(w+b+3)^2+10*w+65*b+65)+5*b+3 := by
  exact resources w b hb e

-- Original 3-bit inputs (u,v)=(0,1),(1,1),(1,2),(2,6).
-- The last input deliberately does not use the reduced rational numerator.
def inputs : Fin 4 → Reg 6 := ![
  ![false,false,false,true,false,false],
  ![true,false,false,true,false,false],
  ![true,false,false,false,true,false],
  ![false,true,false,false,true,true]]
def prob : Fin 4 → ℚ := ![0,1,1/2,1/3]
def numeric (t : Fin 4) : Field 2 → Bool
  | .cosine j => booleanWordEncode 2 (![2,0,1,1] t) j
  | .sine j => booleanWordEncode 2 (![0,2,1,1] t) j
  | .boundary0 j => booleanWordEncode 3 (![3,1,2,2] t) j
  | .boundary1 j => booleanWordEncode 3 (![4,2,3,3] t) j
  | .scale j => booleanWordEncode 3 4 j

-- All bits of all fields, including scale's high bit, not a successful corner.
example (t : Fin 4) : (arithmetic 3 2 (by decide)).value (inputs t)=numeric t := by
  have hv : 0<booleanWordLSBValue 3 (booleanWordAdderRight 3 (inputs t)) := by
    fin_cases t <;> decide
  have hu : booleanWordLSBValue 3 (booleanWordAdderLeft 3 (inputs t))≤
      booleanWordLSBValue 3 (booleanWordAdderRight 3 (inputs t)) := by
    fin_cases t <;> decide
  have hp : ((booleanWordLSBValue 3 (booleanWordAdderLeft 3 (inputs t)) : ℚ)/
      (booleanWordLSBValue 3 (booleanWordAdderRight 3 (inputs t)) : ℚ))=prob t := by
    fin_cases t <;> norm_num [inputs,prob,boolean_word_lsb_value,booleanWordAdderLeft,booleanWordAdderRight,Fin.sum_univ_succ]
  have h := value_expected 3 2 (by decide) (inputs t) hv hu
  rw [hp] at h
  apply h.trans
  fin_cases t <;> funext f <;> cases f <;>
    norm_num [expected,prob,numeric,Dyadic.rationalPair,Dyadic.rootCount,Dyadic.signedCount,
      Dyadic.parityRepair,Dyadic.towardZero,Dyadic.rationalE0,Dyadic.rationalE1,Dyadic.rationalE2,
      Dyadic.countBin0,Dyadic.countBin1,Dyadic.countBin2,Dyadic.countSlack,Int.toNat] <;> decide +revert

-- Rejected unscaled b-1 endpoint and the invalid zero-precision identity.
example : booleanRootApprox 1 1 1 ≠ Nat.sqrt (2^(2*2-2)*1/1) := by norm_num [booleanRootApprox]
example : booleanRootApprox 1 4 0 ≠ Nat.sqrt (2^(2*0-2)*1/1) := by decide

end Qatlib.CouplingCPRegisteredArithmeticRegression
