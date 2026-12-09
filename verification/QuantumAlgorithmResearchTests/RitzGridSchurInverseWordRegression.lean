import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurInverseWord
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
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
attribute [local irreducible] q1SchurInverseWordProgram q1SchurInverseWordsPrefix q1SchurInverseWordWidth

example (w q d : ℕ) (x : Reg (6*(w+1))) :
    let p := q1SchurInverseWordProgram w q d
    booleanDAGValue p.graph x p.zero=false :=
  q1_schur_inverse_word_zero w q d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_schur_inverse_word_zero

example (w q d : ℕ) (x : Reg (6*(w+1))) :
    let z := booleanSignedExprInputValue w x
    let R := q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q
    ∀ i j, q1SchurInverseWordValue w q d x i j =
      (q1IntegerSchurInverseScan R.denominator R.entries d).entries i j :=
  q1_schur_inverse_word_value w q d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_schur_inverse_word_value

example (w q d : ℕ) :
    let U := q1SchurInverseWordWidth w q d
    let C := 144128*(32*(w+q+d+1)+1)^2+1
    let p := q1SchurInverseWordProgram w q d
    let gs := booleanDAGSteps p.graph p.output
    U ≤ 32*(w+q+d+1) ∧ q1SchurInverseExprSize q d=2252 ∧
      p.nodes ≤ 144128*(U+1)^2+1 ∧ reflectionLegal gs ∧
      gs.length ≤ 30*C+9*(32*(w+q+d+1)+1) ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧
      6*(w+1)+p.nodes+9*(U+1) ≤ 6*(w+1)+C+9*(32*(w+q+d+1)+1) :=
  q1_schur_inverse_word_resources w q d

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_schur_inverse_word_resources

example (w q d : ℕ) (x : Reg (6*(w+1)))
    (y : Reg (9*(q1SchurInverseWordWidth w q d+1))) :
    let M := 6*(w+1)
    let O := 9*(q1SchurInverseWordWidth w q d+1)
    let p := q1SchurInverseWordProgram w q d
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O x (fun j => y j ^^ q1SchurInverseWordResult w q d x j)) :=
  q1_schur_inverse_word_basis w q d x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_schur_inverse_word_basis

example (w q d : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (6*(w+1)) × Reg (9*(q1SchurInverseWordWidth w q d+1)))) :
    let M := 6*(w+1)
    let O := 9*(q1SchurInverseWordWidth w q d+1)
    let p := q1SchurInverseWordProgram w q d
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O xy.1
        (fun j => xy.2 j ^^ q1SchurInverseWordResult w q d xy.1 j)) :=
  q1_schur_inverse_word_coherent w q d ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_schur_inverse_word_coherent

private def sixWords (w : ℕ) (z : Fin 6 → ℤ) : Reg (6*(w+1)) := fun h =>
  let i : Fin 6 := ⟨h.val/(w+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr h.isLt⟩
  let j : Fin (w+1) := ⟨h.val%(w+1),Nat.mod_lt _ (by omega)⟩
  (Fin.snoc (booleanWordEncode w (z i).natAbs) (decide (z i<0)) : Reg (w+1)) j

-- Actual six-word programs, including negative determinant and singular branches.

example (i j : Fin 3) : q1SchurInverseWordValue 3 0 3 (sixWords 3 ![1,1,0,0,3,3]) i j =
    (!![2,0,0;0,2,0;0,0,1] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  rw [q1_schur_inverse_word_value]
  fin_cases i <;> fin_cases j <;> decide

example (i j : Fin 3) : q1SchurInverseWordValue 3 0 3 (sixWords 3 ![1,1,0,0,-3,-3]) i j =
    (!![-4,0,0;0,-4,0;0,0,-2] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  rw [q1_schur_inverse_word_value]
  fin_cases i <;> fin_cases j <;> decide

example (i j : Fin 3) : q1SchurInverseWordValue 3 0 3 (sixWords 3 ![1,2,1,-1,3,4]) i j =
    (!![1,-1,-1;-1,1,0;-1,0,0] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  rw [q1_schur_inverse_word_value]
  fin_cases i <;> fin_cases j <;> decide

example (i j : Fin 3) : q1SchurInverseWordValue 3 0 6 (sixWords 3 ![1,2,1,-1,3,4]) i j =
    (!![11,-2,-2;-2,12,2;-2,2,7] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  rw [q1_schur_inverse_word_value]
  fin_cases i <;> fin_cases j <;> decide

example (i j : Fin 3) : q1SchurInverseWordValue 3 1 6 (sixWords 3 ![1,2,1,-1,3,4]) i j =
    (!![24,-2,-2;-2,25,3;-2,3,17] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  rw [q1_schur_inverse_word_value]
  fin_cases i <;> fin_cases j <;> decide

example (i j : Fin 3) : q1SchurInverseWordValue 1 0 3 (sixWords 1 ![1,-1,1,-1,0,0]) i j =
    (!![0,0,0;0,0,0;0,0,0] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  rw [q1_schur_inverse_word_value]
  fin_cases i <;> fin_cases j <;> decide

-- Every width-zero input word is a physical zero, with independent raw signs.
example (i j : Fin 3) : q1SchurInverseWordValue 0 0 0 (fun _ => true) i j = 0 := by
  rw [q1_schur_inverse_word_value]
  fin_cases i <;> fin_cases j <;> decide
example (i j : Fin 3) : q1SchurInverseWordValue 0 0 3 (fun k => decide (k.val%2=0)) i j = 0 := by
  rw [q1_schur_inverse_word_value]
  fin_cases i <;> fin_cases j <;> decide

-- Size is independent of both precision parameters and the actual inputs.
example (q d : ℕ) : q1SchurInverseExprSize q d=2252 :=
  (q1_schur_inverse_word_resources 0 q d).2.1
set_option maxRecDepth 10000 in
private theorem zero_width : q1SchurInverseWordWidth 0 0 0=18 := by decide +kernel
example : q1SchurInverseWordWidth 0 0 0=18 := zero_width
example : 9*(q1SchurInverseWordWidth 0 0 0+1)=171 := by rw [zero_width]
example : QueryCount (reflectionCompile (booleanDAGSteps (q1SchurInverseWordProgram 0 0 0).graph
    (q1SchurInverseWordProgram 0 0 0).output))=0 :=
  (q1_schur_inverse_word_resources 0 0 0).2.2.2.2.2.1

example (x : Reg 6) :
    let O := 9*(q1SchurInverseWordWidth 0 0 0+1)
    let p := q1SchurInverseWordProgram 0 0 0
    Run (1 : Matrix (Reg (6+p.nodes+O)) (Reg (6+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 6 p.nodes O x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 6 p.nodes O x (fun j => true ^^ q1SchurInverseWordResult 0 0 0 x j)) :=
  q1_schur_inverse_word_basis 0 0 0 x (fun _ => true)
