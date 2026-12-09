import QuantumAlgorithmResearch.RitzQuantumAccess.Q1DyadicScalarWord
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
attribute [local irreducible] q1DyadicScalarWordProgram booleanWordMulProgram booleanWordSignedDivProgram booleanRootPrefix

example (w b k d : ℕ) (x : Reg (w+1)) :
    let p := q1DyadicScalarWordProgram w b k d
    booleanDAGValue p.graph x p.zero=false :=
  q1_dyadic_scalar_word_zero w b k d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_dyadic_scalar_word_zero

example (w b k d : ℕ) (x : Reg (w+1)) :
    let z := q1DyadicScalarInputValue w x
    ∀ s : Fin 3, q1DyadicScalarWordValue w b k d x s=
      (![q1DyadicTNumerator z b d,q1DyadicRNumerator z b k d,q1DyadicSNumerator z b d] : Fin 3 → ℤ) s :=
  q1_dyadic_scalar_word_value w b k d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_dyadic_scalar_word_value

example (w b k d : ℕ) :
    let s := w+b+k+d+1
    let U := q1DyadicScalarWordWidth w b k d
    let C := 4194304*s^3
    let p := q1DyadicScalarWordProgram w b k d
    let gs := booleanDAGSteps p.graph p.output
    U ≤ 32*s ∧ p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+3*(32*s+1) ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      w+1+p.nodes+3*(U+1) ≤ w+1+C+3*(32*s+1) :=
  q1_dyadic_scalar_word_resources w b k d

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_dyadic_scalar_word_resources

example (w b k d : ℕ) (x : Reg (w+1))
    (y : Reg (3*(q1DyadicScalarWordWidth w b k d+1))) :
    let O := 3*(q1DyadicScalarWordWidth w b k d+1)
    let p := q1DyadicScalarWordProgram w b k d
    Run (1 : Matrix (Reg (w+1+p.nodes+O)) (Reg (w+1+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) p.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) p.nodes O x (fun j => y j ^^ q1DyadicScalarWordResult w b k d x j)) :=
  q1_dyadic_scalar_word_basis w b k d x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_dyadic_scalar_word_basis

example (w b k d : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (w+1) × Reg (3*(q1DyadicScalarWordWidth w b k d+1)))) :
    let O := 3*(q1DyadicScalarWordWidth w b k d+1)
    let p := q1DyadicScalarWordProgram w b k d
    Run (1 : Matrix (Reg (w+1+p.nodes+O)) (Reg (w+1+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed (w+1) p.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) p.nodes O xy.1 (fun j => xy.2 j ^^ q1DyadicScalarWordResult w b k d xy.1 j)) :=
  q1_dyadic_scalar_word_coherent w b k d ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_dyadic_scalar_word_coherent

private def cosWord (w : ℕ) (z : ℤ) : Reg (w+1) :=
  Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0))

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 1) 0 = 0 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 1) 0]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 1) 1 = 1 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 1) 1]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 1) 2 = 12 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 1) 2]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-1)) 0 = 0 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-1)) 0]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-1)) 1 = (-2) := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-1)) 1]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-1)) 2 = 12 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-1)) 2]
  decide

example : q1DyadicScalarWordValue 2 0 0 0 (cosWord 2 1) 0 = 0 := by
  rw [q1_dyadic_scalar_word_value 2 0 0 0 (cosWord 2 1) 0]
  decide

example : q1DyadicScalarWordValue 2 0 0 0 (cosWord 2 1) 1 = 1 := by
  rw [q1_dyadic_scalar_word_value 2 0 0 0 (cosWord 2 1) 1]
  decide

example : q1DyadicScalarWordValue 2 0 0 0 (cosWord 2 1) 2 = 12 := by
  rw [q1_dyadic_scalar_word_value 2 0 0 0 (cosWord 2 1) 2]
  decide

example : q1DyadicScalarWordValue 2 0 0 0 (cosWord 2 (-1)) 0 = 0 := by
  rw [q1_dyadic_scalar_word_value 2 0 0 0 (cosWord 2 (-1)) 0]
  decide

example : q1DyadicScalarWordValue 2 0 0 0 (cosWord 2 (-1)) 1 = (-2) := by
  rw [q1_dyadic_scalar_word_value 2 0 0 0 (cosWord 2 (-1)) 1]
  decide

example : q1DyadicScalarWordValue 2 0 0 0 (cosWord 2 (-1)) 2 = 12 := by
  rw [q1_dyadic_scalar_word_value 2 0 0 0 (cosWord 2 (-1)) 2]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 3) 0 = (-2) := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 3) 0]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 3) 1 = 9 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 3) 1]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 3) 2 = 45 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 3) 2]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-3)) 0 = (-2) := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-3)) 0]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-3)) 1 = (-9) := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-3)) 1]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-3)) 2 = 45 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-3)) 2]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 2) 0 = (-1) := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 2) 0]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 2) 1 = 6 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 2) 1]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 2) 2 = 0 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 2) 2]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-2)) 0 = (-1) := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-2)) 0]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-2)) 1 = (-6) := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-2)) 1]
  decide

example : q1DyadicScalarWordValue 2 0 1 0 (cosWord 2 (-2)) 2 = 0 := by
  rw [q1_dyadic_scalar_word_value 2 0 1 0 (cosWord 2 (-2)) 2]
  decide

example : q1DyadicScalarWordValue 2 1 3 3 (cosWord 2 1) 0 = 12 := by
  rw [q1_dyadic_scalar_word_value 2 1 3 3 (cosWord 2 1) 0]
  decide

example : q1DyadicScalarWordValue 2 1 3 3 (cosWord 2 1) 1 = 6 := by
  rw [q1_dyadic_scalar_word_value 2 1 3 3 (cosWord 2 1) 1]
  decide

example : q1DyadicScalarWordValue 2 1 3 3 (cosWord 2 1) 2 = 38 := by
  rw [q1_dyadic_scalar_word_value 2 1 3 3 (cosWord 2 1) 2]
  decide

example : q1DyadicScalarWordValue 2 1 3 3 (cosWord 2 0) 0 = 24 := by
  rw [q1_dyadic_scalar_word_value 2 1 3 3 (cosWord 2 0) 0]
  decide

example : q1DyadicScalarWordValue 2 1 3 3 (cosWord 2 0) 1 = 0 := by
  rw [q1_dyadic_scalar_word_value 2 1 3 3 (cosWord 2 0) 1]
  decide

example : q1DyadicScalarWordValue 2 1 3 3 (cosWord 2 0) 2 = 24 := by
  rw [q1_dyadic_scalar_word_value 2 1 3 3 (cosWord 2 0) 2]
  decide

-- Independent physical negative zero, with no magnitude input bits.
example : q1DyadicScalarInputValue 0 (Fin.snoc (booleanWordEncode 0 0) true)=0 := by decide
example : q1DyadicScalarWordValue 0 0 0 0 (Fin.snoc (booleanWordEncode 0 0) true) 0 = 3 := by
  rw [q1_dyadic_scalar_word_value 0 0 0 0 (Fin.snoc (booleanWordEncode 0 0) true) 0]
  decide

example : q1DyadicScalarWordValue 0 0 0 0 (Fin.snoc (booleanWordEncode 0 0) true) 1 = 0 := by
  rw [q1_dyadic_scalar_word_value 0 0 0 0 (Fin.snoc (booleanWordEncode 0 0) true) 1]
  decide

example : q1DyadicScalarWordValue 0 0 0 0 (Fin.snoc (booleanWordEncode 0 0) true) 2 = 3 := by
  rw [q1_dyadic_scalar_word_value 0 0 0 0 (Fin.snoc (booleanWordEncode 0 0) true) 2]
  decide

example : q1DyadicScalarWordWidth 0 0 0 0=12 ∧ 3*(q1DyadicScalarWordWidth 0 0 0 0+1)=39 := by decide

example : QueryCount (reflectionCompile (booleanDAGSteps (q1DyadicScalarWordProgram 0 0 0 0).graph
    (q1DyadicScalarWordProgram 0 0 0 0).output))=0 := (q1_dyadic_scalar_word_resources 0 0 0 0).2.2.2.2.1
example : QueryCount (reflectionCompile (booleanDAGSteps (q1DyadicScalarWordProgram 2 1 3 3).graph
    (q1DyadicScalarWordProgram 2 1 3 3).output))=0 := (q1_dyadic_scalar_word_resources 2 1 3 3).2.2.2.2.1

example : let U := q1DyadicScalarWordWidth 2 1 3 3
    let p := q1DyadicScalarWordProgram 2 1 3 3
    let x := cosWord 2 (-1)
    Run (1 : Matrix (Reg (3+p.nodes+3*(U+1))) (Reg (3+p.nodes+3*(U+1))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 p.nodes (3*(U+1)) x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 p.nodes (3*(U+1)) x (fun j => true ^^ q1DyadicScalarWordResult 2 1 3 3 x j)) :=
  q1_dyadic_scalar_word_basis 2 1 3 3 _ _
