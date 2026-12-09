import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FixedExpWord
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
attribute [local irreducible] q1FixedExpWordProgram q1TaylorLoopProgram q1FixedSquareExpr

example (r : GaussianIntegerFraction) (h : ℕ) (s : Fin 3) :
    booleanSignedExprEval (![r.numerator.1,r.numerator.2,(r.denominator:ℤ)] : Fin 3 → ℤ) (q1FixedSquareExpr h s)=
      (![ (gaussianIntegerSquareRun r h).value.numerator.1,(gaussianIntegerSquareRun r h).value.numerator.2,
        ((gaussianIntegerSquareRun r h).value.denominator:ℤ)] : Fin 3 → ℤ) s :=
  q1_fixed_square_expr_value r h s

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_fixed_square_expr_value

example (w a b : ℕ) (x : Reg (2*(w+1))) :
    q1FixedExpWordValue w a b x=(gaussianIntegerDyadicExp a (q1TaylorLoopInput w x) 8 b).1 :=
  q1_fixed_exp_word_value w a b x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_fixed_exp_word_value

example (w a b : ℕ) (x : Reg (2*(w+1))) :
    let P := q1FixedExpWordProgram w a b
    booleanDAGValue P.graph x P.zero=false :=
  q1_fixed_exp_word_zero w a b x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_fixed_exp_word_zero

example (w a b : ℕ) :
    let W := q1FixedExpLoopWidth w a b
    let U := q1FixedExpWordWidth w a b
    let V := q1FixedExpWidthBound w a b
    let C := q1FixedExpNodeBound w a b
    let P := q1FixedExpWordProgram w a b
    let gs := booleanDAGSteps P.graph P.output
    W=(b+75)*(2*w+a+8+(b+75).size)+1 ∧ U≤V ∧ P.nodes≤C ∧
      reflectionLegal gs ∧ gs.length≤30*C+V+1 ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ 2*(w+1)+P.nodes+(U+1)≤2*(w+1)+C+V+1 :=
  q1_fixed_exp_word_resources w a b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_fixed_exp_word_resources

example (w a b : ℕ) (x : Reg (2*(w+1))) (y : Reg (q1FixedExpWordWidth w a b+1)) :
    let M := 2*(w+1)
    let O := q1FixedExpWordWidth w a b+1
    let P := q1FixedExpWordProgram w a b
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1FixedExpWordResult w a b x k)) :=
  q1_fixed_exp_word_basis w a b x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_fixed_exp_word_basis

example (w a b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (2*(w+1)) × Reg (q1FixedExpWordWidth w a b+1))) :
    let M := 2*(w+1)
    let O := q1FixedExpWordWidth w a b+1
    let P := q1FixedExpWordProgram w a b
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1FixedExpWordResult w a b xy.1 k)) :=
  q1_fixed_exp_word_coherent w a b ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_fixed_exp_word_coherent

private theorem fraction_expr (r : GaussianIntegerFraction) (b : ℕ) :
    booleanSignedExprEval (![r.numerator.1,r.numerator.2,(r.denominator:ℤ)] : Fin 3 → ℤ) (q1FixedExpRealExpr b)=
      booleanSignedRatio ((2:ℤ)^b*(gaussianIntegerSquareRun r 5).value.numerator.1)
        ((gaussianIntegerSquareRun r 5).value.denominator:ℤ) := by
  change booleanSignedRatio
    ((2:ℤ)^b*booleanSignedExprEval (![r.numerator.1,r.numerator.2,(r.denominator:ℤ)] : Fin 3 → ℤ) (q1FixedSquareExpr 5 0))
    (booleanSignedExprEval (![r.numerator.1,r.numerator.2,(r.denominator:ℤ)] : Fin 3 → ℤ) (q1FixedSquareExpr 5 2))=_
  rw [q1_fixed_square_expr_value r 5 0,q1_fixed_square_expr_value r 5 2]
  rfl

example : booleanSignedExprEval (![1,1,2] : Fin 3 → ℤ) (q1FixedExpRealExpr 16)=1 := by
  exact (fraction_expr ⟨(1,1),2⟩ 16).trans (by decide)
example : booleanSignedExprEval (![-1,1,2] : Fin 3 → ℤ) (q1FixedExpRealExpr 16)=1 := by
  exact (fraction_expr ⟨(-1,1),2⟩ 16).trans (by decide)
example : booleanSignedExprEval (![1,1,0] : Fin 3 → ℤ) (q1FixedExpRealExpr 16)=0 := by
  exact (fraction_expr ⟨(1,1),0⟩ 16).trans (by decide)
example : booleanSignedExprEval (![1,0,1] : Fin 3 → ℤ) (q1FixedExpRealExpr 3)=8 := by
  exact (fraction_expr ⟨(1,0),1⟩ 3).trans (by decide)
example (w a b : ℕ) (x : Reg (2*(w+1))) :
    q1FixedExpWordValue w a b x=(gaussianDyadicExp a (q1TaylorLoopInput w x) 8 b).1 := by
  rw [q1_fixed_exp_word_value,gaussian_integer_dyadic_exp_eq]
example (a b : ℕ) : q1FixedExpWordValue 0 a b (fun _ => true)=(gaussianIntegerDyadicExp a (0,0) 8 b).1 := by
  rw [q1_fixed_exp_word_value]
  have he : q1TaylorLoopInput 0 (fun _ => true)=(0,0) := by decide
  rw [he]
example (a b : ℕ) : q1FixedExpWordValue 0 a b (fun _ => false)=(gaussianIntegerDyadicExp a (0,0) 8 b).1 := by
  rw [q1_fixed_exp_word_value]
  have he : q1TaylorLoopInput 0 (fun _ => false)=(0,0) := by decide
  rw [he]
example : q1FixedExpLoopWidth 0 0 0=1126 := by decide
example : q1FixedExpWidthBound 0 0 0=36065 := by decide
example : QueryCount (reflectionCompile (booleanDAGSteps (q1FixedExpWordProgram 0 0 0).graph
    (q1FixedExpWordProgram 0 0 0).output))=0 := (q1_fixed_exp_word_resources 0 0 0).2.2.2.2.2.1
example (w a b : ℕ) (x : Reg (2*(w+1))) :
    let M := 2*(w+1)
    let O := q1FixedExpWordWidth w a b+1
    let P := q1FixedExpWordProgram w a b
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => true ^^ q1FixedExpWordResult w a b x k)) :=
  q1_fixed_exp_word_basis w a b x (fun _ => true)
