import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TaylorLoop
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1TaylorLoopProgram q1TaylorStepProgram

example (w v : ℕ) (hv : v≤w) (a : Reg (w+1)) :
    booleanWordLSBValue v (fun k => booleanSignedWordLow w v hv a k.castSucc)=
      booleanWordLSBValue w (fun k => a k.castSucc) % 2^v :=
  boolean_signed_word_low_magnitude w v hv a

#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_signed_word_low_magnitude

example (w v : ℕ) (hv : v≤w) (a : Reg (w+1))
    (hfit : (booleanWordSignedValue w (fun k => a k.castSucc) (a (Fin.last w))).natAbs.size≤v) :
    booleanWordSignedValue v (fun k => booleanSignedWordLow w v hv a k.castSucc)
      (booleanSignedWordLow w v hv a (Fin.last v))=
      booleanWordSignedValue w (fun k => a k.castSucc) (a (Fin.last w)) :=
  boolean_signed_word_low_value w v hv a hfit

#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_signed_word_low_value

example (w D n : ℕ) (x : Reg (2*(w+1))) (s : Fin 5) :
    q1TaylorLoopValue w D n x s=q1TaylorLoopExpected (q1TaylorLoopInput w x) D n s :=
  q1_taylor_loop_value w D n x s

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_loop_value

example (w D n : ℕ) (x : Reg (2*(w+1))) :
    let P := q1TaylorLoopProgram w D n
    booleanDAGValue P.graph x P.zero=false :=
  q1_taylor_loop_zero w D n x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_loop_zero

example (w D n : ℕ) :
    let W := q1TaylorLoopWidth w D n
    let C := q1TaylorLoopNodeBound w D n
    let P := q1TaylorLoopProgram w D n
    let gs := booleanDAGSteps P.graph P.output
    P.nodes≤C ∧ reflectionLegal gs ∧ gs.length≤30*C+5*(W+1) ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      2*(w+1)+P.nodes+5*(W+1)≤2*(w+1)+C+5*(W+1) :=
  q1_taylor_loop_resources w D n

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_loop_resources

example (w D n : ℕ) (x : Reg (2*(w+1))) (y : Reg (5*(q1TaylorLoopWidth w D n+1))) :
    let M := 2*(w+1)
    let O := 5*(q1TaylorLoopWidth w D n+1)
    let P := q1TaylorLoopProgram w D n
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1TaylorLoopResult w D n x k)) :=
  q1_taylor_loop_basis w D n x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_loop_basis

example (w D n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (2*(w+1)) × Reg (5*(q1TaylorLoopWidth w D n+1)))) :
    let M := 2*(w+1)
    let O := 5*(q1TaylorLoopWidth w D n+1)
    let P := q1TaylorLoopProgram w D n
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1TaylorLoopResult w D n xy.1 k)) :=
  q1_taylor_loop_coherent w D n ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_loop_coherent

private def input (w : ℕ) (a b : ℤ) : Reg (2*(w+1)) :=
  booleanWordAdderInput (w+1) (Fin.snoc (booleanWordEncode w a.natAbs) (decide (a<0)))
    (Fin.snoc (booleanWordEncode w b.natAbs) (decide (b<0)))
private def decode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun k => a k.castSucc) (a (Fin.last w))

-- Overflow changes the value by magnitude reduction, retaining the old sign.
example : decode 2 (booleanSignedWordLow 4 2 (by decide) (Fin.snoc (booleanWordEncode 4 13) true)) = -1 := by decide
example : decode 2 (booleanSignedWordLow 4 2 (by decide) (Fin.snoc (booleanWordEncode 4 13) false)) = 1 := by decide
example : decode 4 (booleanSignedWordLow 4 4 (by decide) (Fin.snoc (booleanWordEncode 4 13) true)) = -13 := by decide
example : decode 0 (booleanSignedWordLow 4 0 (by decide) (Fin.snoc (booleanWordEncode 4 0) true)) = 0 := by decide
example : booleanSignedWordLow 4 0 (by decide) (Fin.snoc (booleanWordEncode 4 0) true) (Fin.last 0)=true := by decide

example (w D : ℕ) (x : Reg (2*(w+1))) (s : Fin 5) :
    q1TaylorLoopValue w D 0 x s=(![1,0,0,0,1] : Fin 5 → ℤ) s := by
  rw [q1_taylor_loop_value]
  rfl
example (D n : ℕ) (s : Fin 5) :
    q1TaylorLoopValue 0 D n (fun _ => true) s=q1TaylorLoopExpected (0,0) D n s := by
  rw [q1_taylor_loop_value]
  have he : q1TaylorLoopInput 0 (fun _ => true)=(0,0) := by decide
  rw [he]
example (s : Fin 5) : q1TaylorLoopValue 3 3 2 (input 3 1 (-2)) s=(![-3,-4,24,-12,18] : Fin 5 → ℤ) s := by
  rw [q1_taylor_loop_value]
  fin_cases s <;> decide
example (s : Fin 5) : q1TaylorLoopValue 3 2 3 (input 3 0 3) s=(![0,-27,-6,72,48] : Fin 5 → ℤ) s := by
  rw [q1_taylor_loop_value]
  fin_cases s <;> decide
example (s : Fin 5) : q1TaylorLoopValue 2 1 3 (input 2 (-1) 1) s=(![2,2,0,0,6] : Fin 5 → ℤ) s := by
  rw [q1_taylor_loop_value]
  fin_cases s <;> decide
example (s : Fin 5) : q1TaylorLoopValue 2 0 2 (input 2 1 (-2)) s=(![-3,-4,0,0,0] : Fin 5 → ℤ) s := by
  rw [q1_taylor_loop_value]
  fin_cases s <;> decide
example (s : Fin 5) : q1TaylorLoopValue 0 2 3 (fun _ => true) s=(![0,0,48,0,48] : Fin 5 → ℤ) s := by
  rw [q1_taylor_loop_value]
  fin_cases s <;> decide
example : QueryCount (reflectionCompile (booleanDAGSteps (q1TaylorLoopProgram 0 0 0).graph
    (q1TaylorLoopProgram 0 0 0).output))=0 := (q1_taylor_loop_resources 0 0 0).2.2.2.1
example (w D n : ℕ) (x : Reg (2*(w+1))) :
    let M := 2*(w+1)
    let O := 5*(q1TaylorLoopWidth w D n+1)
    let P := q1TaylorLoopProgram w D n
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => true ^^ q1TaylorLoopResult w D n x k)) :=
  q1_taylor_loop_basis w D n x (fun _ => true)
