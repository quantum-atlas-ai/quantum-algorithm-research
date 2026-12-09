import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BoundedAngleWord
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
attribute [local irreducible] q1BoundedAngleWordProgram q1AngleWordProgram

example (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    gaussianReducedAngle a (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient b =
      (2:ℤ)^(b+3)*(q1AngleScan (gaussianIntegerPi p) N k.val a).quotient/(2:ℤ)^a :=
  q1_angle_reduction_nowrap N k a p b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_reduction_nowrap

example (N n q : ℕ) (x : Reg n) :
    q1BoundedAngleWordValue N n q x=
      (8:ℤ)*(q1AngleScan (gaussianIntegerPi q) N (booleanWordLSBValue n x) q).quotient :=
  q1_bounded_angle_word_value N n q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_bounded_angle_word_value

example (N n q : ℕ) (x : Reg n) :
    let P := q1BoundedAngleWordProgram N n q
    booleanDAGValue P.graph x P.zero=false :=
  q1_bounded_angle_word_zero N n q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_bounded_angle_word_zero

example (N n q : ℕ) :
    let U := q1BoundedAngleWordWidth N n q
    let V := q1BoundedAngleWidthBound N n q
    let C := q1BoundedAngleNodeBound N n q
    let P := q1BoundedAngleWordProgram N n q
    let gs := booleanDAGSteps P.graph P.output
    U ≤ V ∧ P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+V+1 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      n+P.nodes+(U+1) ≤ n+C+V+1 :=
  q1_bounded_angle_word_resources N n q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_bounded_angle_word_resources

example (N n q : ℕ) (x : Reg n) (y : Reg (q1BoundedAngleWordWidth N n q+1)) :
    let U := q1BoundedAngleWordWidth N n q
    let P := q1BoundedAngleWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+(U+1))) (Reg (n+P.nodes+(U+1))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (U+1) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (U+1) x (fun j => y j ^^ q1BoundedAngleWordResult N n q x j)) :=
  q1_bounded_angle_word_basis N n q x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_bounded_angle_word_basis

example (N n q : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (q1BoundedAngleWordWidth N n q+1))) :
    let U := q1BoundedAngleWordWidth N n q
    let P := q1BoundedAngleWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+(U+1))) (Reg (n+P.nodes+(U+1))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed n P.nodes (U+1) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (U+1) xy.1 (fun j => xy.2 j ^^ q1BoundedAngleWordResult N n q xy.1 j)) :=
  q1_bounded_angle_word_coherent N n q ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_bounded_angle_word_coherent

example (N : ℕ) [NeZero N] (k : Fin N) (q : ℕ) :
    q1BoundedAngleWordValue N N.size q (booleanWordEncode N.size k.val)=
      gaussianReducedAngle q (q1AngleScan (gaussianIntegerPi q) N k.val q).quotient q :=
  q1_bounded_angle_word_label N k q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_bounded_angle_word_label

-- Physical grid values at several precisions.
example : q1BoundedAngleWordValue 1 (1:ℕ).size 0 (booleanWordEncode (1:ℕ).size 0)=0 := by
  rw [q1_bounded_angle_word_value,boolean_word_encode_exact _ _ (by decide),
    (q1_angle_scan_value _ _ _ _).2.2]
  decide
example : q1BoundedAngleWordValue 2 (2:ℕ).size 1 (booleanWordEncode (2:ℕ).size 1)=24 := by
  rw [q1_bounded_angle_word_value,boolean_word_encode_exact _ _ (by decide),
    (q1_angle_scan_value _ _ _ _).2.2]
  decide
example : q1BoundedAngleWordValue 4 (4:ℕ).size 0 (booleanWordEncode (4:ℕ).size 3)=16 := by
  rw [q1_bounded_angle_word_value,boolean_word_encode_exact _ _ (by decide),
    (q1_angle_scan_value _ _ _ _).2.2]
  decide
example : q1BoundedAngleWordValue 4 (4:ℕ).size 2 (booleanWordEncode (4:ℕ).size 3)=72 := by
  rw [q1_bounded_angle_word_value,boolean_word_encode_exact _ _ (by decide),
    (q1_angle_scan_value _ _ _ _).2.2]
  decide
-- Independent angle/output precisions use the original quotient exactly.
example : gaussianReducedAngle 1 (q1AngleScan (gaussianIntegerPi 0) 2 1 1).quotient 3=96 := by
  rw [q1_angle_reduction_nowrap 2 ⟨1,by decide⟩ 1 0 3,
    (q1_angle_scan_value _ _ _ _).2.2]
  decide
example (n q : ℕ) (x : Reg n) : q1BoundedAngleWordValue 0 n q x=0 := by
  rw [q1_bounded_angle_word_value,(q1_angle_scan_value _ _ _ _).2.2]
  simp
example (N q : ℕ) (x : Reg 0) : q1BoundedAngleWordValue N 0 q x=0 := by
  rw [q1_bounded_angle_word_value,(q1_angle_scan_value _ _ _ _).2.2]
  simp [boolean_word_lsb_value]
-- Off-grid raw k=3 with N=1 is deliberately outside the NoWrap consumer.
example : q1BoundedAngleWordValue 1 2 0 (booleanWordEncode 2 3)=72 := by
  rw [q1_bounded_angle_word_value,boolean_word_encode_exact _ _ (by decide),
    (q1_angle_scan_value _ _ _ _).2.2]
  decide
example : gaussianReducedAngle 0 9 0=21 := by decide
example : q1BoundedAngleWordValue 1 2 0 (booleanWordEncode 2 3) ≠ gaussianReducedAngle 0 9 0 := by
  rw [q1_bounded_angle_word_value,boolean_word_encode_exact _ _ (by decide),
    (q1_angle_scan_value _ _ _ _).2.2]
  decide
example : QueryCount (reflectionCompile (booleanDAGSteps (q1BoundedAngleWordProgram 0 0 0).graph
    (q1BoundedAngleWordProgram 0 0 0).output))=0 := (q1_bounded_angle_word_resources 0 0 0).2.2.2.2.1
example (N n q : ℕ) (x : Reg n) :
    let U := q1BoundedAngleWordWidth N n q
    let P := q1BoundedAngleWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+(U+1))) (Reg (n+P.nodes+(U+1))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (U+1) x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (U+1) x (fun j => true ^^ q1BoundedAngleWordResult N n q x j)) :=
  q1_bounded_angle_word_basis N n q x (fun _ => true)
