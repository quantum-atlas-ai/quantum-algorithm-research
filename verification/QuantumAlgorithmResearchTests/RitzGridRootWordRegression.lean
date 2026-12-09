import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RootWord
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Mathlib.LinearAlgebra.Matrix.Notation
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
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] booleanRootProgram booleanRootPrefix booleanRootRound booleanWordMulProgram

example (w k : ℕ) (x : Reg (2*w)) :
    let p := booleanRootPrefix w k
    booleanDAGValue p.graph x p.zero=false ∧ booleanDAGValue p.graph x p.one=true :=
  boolean_root_constants w k x

#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_root_constants

example (w k : ℕ) (x : Reg (2*w)) :
    booleanWordLSBValue k (booleanRootResult w k x) =
      booleanRootApprox (booleanWordLSBValue w (booleanWordAdderLeft w x))
        (booleanWordLSBValue w (booleanWordAdderRight w x)) k :=
  boolean_root_value w k x

#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_root_value

example (w k : ℕ) :
    let C := 2+128*k*(w+k+1)^2
    let p := booleanRootProgram w k
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+k ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ 2*w+p.nodes+k ≤ 2*w+C+k :=
  boolean_root_resources w k

#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_root_resources

example (w k : ℕ) (x : Reg (2*w)) (y : Reg k) :
    let p := booleanRootProgram w k
    Run (1 : Matrix (Reg (2*w+p.nodes+k)) (Reg (2*w+p.nodes+k)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (2*w) p.nodes k x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (2*w) p.nodes k x (fun j => y j ^^ booleanRootResult w k x j)) :=
  boolean_root_basis w k x y

#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_root_basis

example (w k : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (2*w) × Reg k)) :
    let p := booleanRootProgram w k
    Run (1 : Matrix (Reg (2*w+p.nodes+k)) (Reg (2*w+p.nodes+k)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed (2*w) p.nodes k ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (2*w) p.nodes k xy.1 (fun j => xy.2 j ^^ booleanRootResult w k xy.1 j)) :=
  boolean_root_coherent w k ψ

#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_root_coherent

example (w k : ℕ) (x : Reg (2*w)) :
    booleanWordLSBValue k (booleanRootResult w k x) =
      (q1RootScan (booleanWordLSBValue w (booleanWordAdderLeft w x))
        (booleanWordLSBValue w (booleanWordAdderRight w x)) k).lower :=
  q1_root_word_value w k x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_root_word_value

example : booleanWordLSBValue 0 (booleanRootResult 0 0
    (booleanWordAdderInput 0 (booleanWordEncode 0 0) (booleanWordEncode 0 0))) = 0 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 4 (booleanRootResult 0 4
    (booleanWordAdderInput 0 (booleanWordEncode 0 0) (booleanWordEncode 0 0))) = 15 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 0 (booleanRootResult 3 0
    (booleanWordAdderInput 3 (booleanWordEncode 3 2) (booleanWordEncode 3 4))) = 0 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 4 (booleanRootResult 3 4
    (booleanWordAdderInput 3 (booleanWordEncode 3 0) (booleanWordEncode 3 4))) = 0 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 4 (booleanRootResult 3 4
    (booleanWordAdderInput 3 (booleanWordEncode 3 2) (booleanWordEncode 3 0))) = 15 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 4 (booleanRootResult 3 4
    (booleanWordAdderInput 3 (booleanWordEncode 3 7) (booleanWordEncode 3 1))) = 15 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 4 (booleanRootResult 3 4
    (booleanWordAdderInput 3 (booleanWordEncode 3 4) (booleanWordEncode 3 4))) = 15 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 3 (booleanRootResult 3 3
    (booleanWordAdderInput 3 (booleanWordEncode 3 2) (booleanWordEncode 3 4))) = 5 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 3 (booleanRootResult 3 3
    (booleanWordAdderInput 3 (booleanWordEncode 3 1) (booleanWordEncode 3 4))) = 4 := by
  rw [boolean_root_value]
  decide

example : booleanWordLSBValue 4 (booleanRootResult 3 4
    (booleanWordAdderInput 3 (booleanWordEncode 3 2) (booleanWordEncode 3 3))) = 13 := by
  rw [boolean_root_value]
  decide

-- The old scan value is consumed only after the actual-circuit value theorem.
example : booleanWordLSBValue 3 (booleanRootResult 3 3
    (booleanWordAdderInput 3 (booleanWordEncode 3 2) (booleanWordEncode 3 4))) = 5 := by
  rw [q1_root_word_value]
  decide

private theorem lsb_word_inj (k : ℕ) (a b : Reg k)
    (h : booleanWordLSBValue k a=booleanWordLSBValue k b) : a=b := by
  have he : bitVecEquiv k (fun j => a (Fin.rev j))=bitVecEquiv k (fun j => b (Fin.rev j)) := Fin.ext h
  have hw := (bitVecEquiv k).injective he
  funext j
  simpa only [Fin.rev_rev] using congrFun hw (Fin.rev j)

-- 13 is stored low-bit first as [true, false, true, true].
example : booleanRootResult 3 4
    (booleanWordAdderInput 3 (booleanWordEncode 3 2) (booleanWordEncode 3 3)) =
    ![true,false,true,true] := by
  apply lsb_word_inj 4
  rw [boolean_root_value]
  decide

example : let C := 2+128*4*(3+4+1)^2
    let p := booleanRootProgram 3 4
    (booleanDAGSteps p.graph p.output).length ≤ 30*C+4 := (boolean_root_resources 3 4).2.2.1

example : QueryCount (reflectionCompile (booleanDAGSteps (booleanRootProgram 0 0).graph
    (booleanRootProgram 0 0).output))=0 := (boolean_root_resources 0 0).2.2.2.1
example : QueryCount (reflectionCompile (booleanDAGSteps (booleanRootProgram 3 4).graph
    (booleanRootProgram 3 4).output))=0 := (boolean_root_resources 3 4).2.2.2.1

-- A nonzero dirty output is XORed and every historical work node is cleaned.
example : let p := booleanRootProgram 3 4
    let x := booleanWordAdderInput 3 (booleanWordEncode 3 2) (booleanWordEncode 3 3)
    Run (1 : Matrix (Reg (6+p.nodes+4)) (Reg (6+p.nodes+4)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 6 p.nodes 4 x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 6 p.nodes 4 x (fun j => true ^^ booleanRootResult 3 4 x j)) :=
  boolean_root_basis 3 4 _ _
