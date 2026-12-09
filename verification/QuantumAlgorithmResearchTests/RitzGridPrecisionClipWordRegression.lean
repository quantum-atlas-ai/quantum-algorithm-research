import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PrecisionClipWord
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
attribute [local irreducible] q1PrecisionClipWordProgram q1PrecisionClipDivide q1PrecisionClipCompare
  booleanWordSignedDivProgram booleanWordMuxDAG

example (w q : ℕ) (x : Reg (w+1)) :
    q1PrecisionClipWordValue w q x=gaussianClampScalar q (gaussianShiftScalar (q+3) q (q1PrecisionClipInputValue w x)) :=
  q1_precision_clip_word_value w q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_precision_clip_word_value

example (w q : ℕ) (x : Reg (w+1)) :
    let P := q1PrecisionClipWordProgram w q
    booleanDAGValue P.graph x P.zero=false :=
  q1_precision_clip_word_zero w q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_precision_clip_word_zero

example (w q : ℕ) :
    let C := q1PrecisionClipNodeBound w q
    let P := q1PrecisionClipWordProgram w q
    let gs := booleanDAGSteps P.graph P.output
    P.nodes≤C ∧ reflectionLegal gs ∧ gs.length≤30*C+q+2 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      (w+1)+P.nodes+(q+2)≤(w+1)+C+q+2 :=
  q1_precision_clip_word_resources w q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_precision_clip_word_resources

example (w q : ℕ) (x : Reg (w+1)) (y : Reg (q+2)) :
    let M := w+1
    let O := q+2
    let P := q1PrecisionClipWordProgram w q
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1PrecisionClipWordResult w q x k)) :=
  q1_precision_clip_word_basis w q x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_precision_clip_word_basis

example (w q : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (w+1) × Reg (q+2))) :
    let M := w+1
    let O := q+2
    let P := q1PrecisionClipWordProgram w q
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1PrecisionClipWordResult w q xy.1 k)) :=
  q1_precision_clip_word_coherent w q ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_precision_clip_word_coherent

private def input (w : ℕ) (z : ℤ) : Reg (w+1) :=
  Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0))

example : q1PrecisionClipWordValue 6 1 (input 6 (-1))=(-1:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 1 (input 6 (-7))=(-1:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 1 (input 6 (-8))=(-1:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 1 (input 6 (-9))=(-2:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 1 (input 6 (7))=(0:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 1 (input 6 (8))=(1:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 1 (input 6 (31))=(2:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 1 (input 6 (-31))=(-2:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 0 (input 6 (31))=(1:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 0 (input 6 (-9))=(-1:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 6 5 (input 6 (31))=(3:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 4 8 (input 4 (8))=(1:ℤ) := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 0 0 (fun _ => true)=0 := by
  rw [q1_precision_clip_word_value]
  decide
example : q1PrecisionClipWordValue 0 5 (fun _ => false)=0 := by
  rw [q1_precision_clip_word_value]
  decide
example : QueryCount (reflectionCompile (booleanDAGSteps (q1PrecisionClipWordProgram 0 0).graph
    (q1PrecisionClipWordProgram 0 0).output))=0 := (q1_precision_clip_word_resources 0 0).2.2.2.1
example (w q : ℕ) (x : Reg (w+1)) :
    let M := w+1
    let O := q+2
    let P := q1PrecisionClipWordProgram w q
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => true ^^ q1PrecisionClipWordResult w q x k)) :=
  q1_precision_clip_word_basis w q x (fun _ => true)
