import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TaylorStep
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
attribute [local irreducible] q1TaylorStepProgram q1TaylorStepCoreProgram

example (w D j : ℕ) (x : Reg (7*(w+1))) (s : Fin 5) :
    q1TaylorStepValue w D j x s=q1TaylorStepExpected D j (q1TaylorStepInputValue w x) s :=
  q1_taylor_step_value w D j x s

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_step_value

example (w D j : ℕ) (x : Reg (7*(w+1))) :
    let P := q1TaylorStepProgram w D j
    booleanDAGValue P.graph x P.zero=false :=
  q1_taylor_step_zero w D j x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_step_zero

example (w D j : ℕ) :
    let E := q1TaylorStepOperandWidth w D j
    let U := q1TaylorStepWidth w D j
    let C := q1TaylorStepNodeBound w D j
    let P := q1TaylorStepProgram w D j
    let gs := booleanDAGSteps P.graph P.output
    E ≤ w+(q1TaylorStepScale D j).size+1 ∧ U ≤ 2*(w+(q1TaylorStepScale D j).size+1)+2 ∧
      P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+5*(U+1) ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      7*(w+1)+P.nodes+5*(U+1) ≤ 7*(w+1)+C+5*(U+1) :=
  q1_taylor_step_resources w D j

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_step_resources

example (w D j : ℕ) (x : Reg (7*(w+1))) (y : Reg (5*(q1TaylorStepWidth w D j+1))) :
    let M := 7*(w+1)
    let O := 5*(q1TaylorStepWidth w D j+1)
    let P := q1TaylorStepProgram w D j
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1TaylorStepResult w D j x k)) :=
  q1_taylor_step_basis w D j x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_step_basis

example (w D j : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (7*(w+1)) × Reg (5*(q1TaylorStepWidth w D j+1)))) :
    let M := 7*(w+1)
    let O := 5*(q1TaylorStepWidth w D j+1)
    let P := q1TaylorStepProgram w D j
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1TaylorStepResult w D j xy.1 k)) :=
  q1_taylor_step_coherent w D j ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_step_coherent

example (x : GaussianDyadicScalar) (D n j : ℕ) (hj : j<n) (s : Fin 5) :
    let W := gaussianExpLoopBits x D n
    q1TaylorStepValue W D j (q1TaylorStepRunInput W x D j) s=q1TaylorStepRunExpected x D j s :=
  q1_taylor_step_run x D n j hj s

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_step_run

-- Raw negative denominator and noncanonical physical words are total.
example (s : Fin 5) : q1TaylorStepValue 1 3 1 (fun _ => true) s =
    (![0,2,-12,-12,-6] : Fin 5 → ℤ) s := by
  rw [q1_taylor_step_value]
  fin_cases s <;> decide
-- Width zero has only sign bits, including physical negative zero.
example (s : Fin 5) : q1TaylorStepValue 0 7 3 (fun _ => true) s=0 := by
  rw [q1_taylor_step_value]
  fin_cases s <;> decide
example (s : Fin 5) : q1TaylorStepValue 0 0 0 (fun _ => false) s=0 := by
  rw [q1_taylor_step_value]
  fin_cases s <;> decide
-- The public consumer connects the whole original retained state.
example (s : Fin 5) :
    let x : GaussianDyadicScalar := (1,-2)
    let W := gaussianExpLoopBits x 3 2
    q1TaylorStepValue W 3 1 (q1TaylorStepRunInput W x 3 1) s =
      (![-3,-4,24,-12,18] : Fin 5 → ℤ) s := by
  dsimp only
  rw [q1_taylor_step_run (1,-2) 3 2 1 (by decide)]
  fin_cases s <;> decide
example (s : Fin 5) :
    let x : GaussianDyadicScalar := (0,3)
    let W := gaussianExpLoopBits x 2 3
    q1TaylorStepValue W 2 2 (q1TaylorStepRunInput W x 2 2) s =
      (![0,-27,-6,72,48] : Fin 5 → ℤ) s := by
  dsimp only
  rw [q1_taylor_step_run (0,3) 2 3 2 (by decide)]
  fin_cases s <;> decide
example (s : Fin 5) :
    let x : GaussianDyadicScalar := (-1,1)
    let W := gaussianExpLoopBits x 1 3
    q1TaylorStepValue W 1 2 (q1TaylorStepRunInput W x 1 2) s =
      (![2,2,0,0,6] : Fin 5 → ℤ) s := by
  dsimp only
  rw [q1_taylor_step_run (-1,1) 1 3 2 (by decide)]
  fin_cases s <;> decide
example (s : Fin 5) :
    let x : GaussianDyadicScalar := (1,-2)
    let W := gaussianExpLoopBits x 0 2
    q1TaylorStepValue W 0 1 (q1TaylorStepRunInput W x 0 1) s =
      (![-3,-4,0,0,0] : Fin 5 → ℤ) s := by
  dsimp only
  rw [q1_taylor_step_run (1,-2) 0 2 1 (by decide)]
  fin_cases s <;> decide
example : QueryCount (reflectionCompile (booleanDAGSteps (q1TaylorStepProgram 0 0 0).graph
    (q1TaylorStepProgram 0 0 0).output))=0 := (q1_taylor_step_resources 0 0 0).2.2.2.2.2.1
example (w D j : ℕ) (x : Reg (7*(w+1))) :
    let M := 7*(w+1)
    let O := 5*(q1TaylorStepWidth w D j+1)
    let P := q1TaylorStepProgram w D j
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => true ^^ q1TaylorStepResult w D j x k)) :=
  q1_taylor_step_basis w D j x (fun _ => true)
