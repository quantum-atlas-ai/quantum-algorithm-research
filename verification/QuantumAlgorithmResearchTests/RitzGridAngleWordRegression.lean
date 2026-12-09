import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AngleWord
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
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
attribute [local irreducible] q1AngleWordProgram q1AngleWordMul booleanWordSignedMulProgram booleanWordSignedDivProgram

example (N n a p : ℕ) (x : Reg n) :
    q1AngleWordValue N n a p x=(q1AngleScan (gaussianIntegerPi p) N (booleanWordLSBValue n x) a).quotient :=
  q1_angle_word_value N n a p x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_word_value

example (N n a p : ℕ) (x : Reg n) :
    let P := q1AngleWordProgram N n a p
    booleanDAGValue P.graph x P.zero=false :=
  q1_angle_word_zero N n a p x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_word_zero

example (N n a p : ℕ) :
    let C := q1AngleWordNodeBound N n a p
    let R := q1AngleWordDivWidth N n a p
    let P := q1AngleWordProgram N n a p
    let gs := booleanDAGSteps P.graph P.output
    q1AngleWordMagnitudeWidth N n p ≤ 16*(p+8)^2+N.size+n+1 ∧
      P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+R+3 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      n+P.nodes+(R+3) ≤ n+C+R+3 :=
  q1_angle_word_resources N n a p

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_word_resources

example (N n a p : ℕ) (x : Reg n) (y : Reg (q1AngleWordDivWidth N n a p+3)) :
    let R := q1AngleWordDivWidth N n a p
    let P := q1AngleWordProgram N n a p
    Run (1 : Matrix (Reg (n+P.nodes+(R+3))) (Reg (n+P.nodes+(R+3))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (R+3) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (R+3) x (fun j => y j ^^ q1AngleWordResult N n a p x j)) :=
  q1_angle_word_basis N n a p x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_word_basis

example (N n a p : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (q1AngleWordDivWidth N n a p+3))) :
    let R := q1AngleWordDivWidth N n a p
    let P := q1AngleWordProgram N n a p
    Run (1 : Matrix (Reg (n+P.nodes+(R+3))) (Reg (n+P.nodes+(R+3))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed n P.nodes (R+3) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (R+3) xy.1 (fun j => xy.2 j ^^ q1AngleWordResult N n a p xy.1 j)) :=
  q1_angle_word_coherent N n a p ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_word_coherent

example (N : ℕ) (k : Fin N) (a p : ℕ) :
    q1AngleWordValue N N.size a p (booleanWordEncode N.size k.val)=
      (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient :=
  q1_angle_word_label N k a p

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_word_label

example : q1AngleWordValue 2 (2:ℕ).size 1 0 (booleanWordEncode (2:ℕ).size 1)=3 := by
  rw [q1_angle_word_label 2 ⟨1,by decide⟩ 1 0,(q1_angle_scan_value _ _ _ _).2.2]
  decide

example : q1AngleWordValue 4 (4:ℕ).size 0 0 (booleanWordEncode (4:ℕ).size 1)=0 := by
  rw [q1_angle_word_label 4 ⟨1,by decide⟩ 0 0,(q1_angle_scan_value _ _ _ _).2.2]
  decide

example : q1AngleWordValue 4 (4:ℕ).size 0 0 (booleanWordEncode (4:ℕ).size 3)=2 := by
  rw [q1_angle_word_label 4 ⟨3,by decide⟩ 0 0,(q1_angle_scan_value _ _ _ _).2.2]
  decide

example : q1AngleWordValue 4 (4:ℕ).size 1 0 (booleanWordEncode (4:ℕ).size 2)=3 := by
  rw [q1_angle_word_label 4 ⟨2,by decide⟩ 1 0,(q1_angle_scan_value _ _ _ _).2.2]
  decide

example (n a p : ℕ) (x : Reg n) : q1AngleWordValue 0 n a p x=0 := by
  rw [q1_angle_word_value,(q1_angle_scan_value _ _ _ _).2.2]
  simp
example (N a p : ℕ) (x : Reg 0) : q1AngleWordValue N 0 a p x=0 := by
  rw [q1_angle_word_value,(q1_angle_scan_value _ _ _ _).2.2]
  simp [boolean_word_lsb_value]
example : q1AngleWordValue 2 2 0 0 (booleanWordEncode 2 3)=4 := by
  rw [q1_angle_word_value,(q1_angle_scan_value _ _ _ _).2.2,boolean_word_encode_exact 2 3 (by decide)]
  decide
example : QueryCount (reflectionCompile (booleanDAGSteps (q1AngleWordProgram 0 0 0 0).graph
    (q1AngleWordProgram 0 0 0 0).output))=0 := (q1_angle_word_resources 0 0 0 0).2.2.2.2.1
example (N n a p : ℕ) (x : Reg n) :
    let R := q1AngleWordDivWidth N n a p
    let P := q1AngleWordProgram N n a p
    Run (1 : Matrix (Reg (n+P.nodes+(R+3))) (Reg (n+P.nodes+(R+3))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (R+3) x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (R+3) x (fun j => true ^^ q1AngleWordResult N n a p x j)) :=
  q1_angle_word_basis N n a p x (fun _ => true)
