import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWord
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
attribute [local irreducible] q1CosWordProgram q1CosWordExp q1CosWordFinish
  q1CosWordNonzero q1CosWordControl q1BoundedAngleWordProgram q1FixedExpWordProgram
  q1PrecisionClipWordProgram booleanWordMuxDAG

example (N n q : ℕ) (x : Reg n) :
    q1CosWordValue N n q x=q1CosWordExpected N n q x :=
  q1_cos_word_value N n q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_word_value

example (N n q : ℕ) (x : Reg n) :
    let P := q1CosWordProgram N n q
    booleanDAGValue P.graph x P.zero=false :=
  q1_cos_word_zero N n q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_word_zero

example (N n q : ℕ) :
    let C := q1CosWordNodeBound N n q
    let P := q1CosWordProgram N n q
    let gs := booleanDAGSteps P.graph P.output
    q1CosWordAngleWidth N n q≤q1CosWordHeightBound N n q ∧
      q1CosWordExpWidth N n q≤q1CosWordExpBound N n q ∧ P.nodes≤C ∧
      reflectionLegal gs ∧ gs.length≤30*C+q+2 ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ n+P.nodes+(q+2)≤n+C+q+2 :=
  q1_cos_word_resources N n q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_word_resources

example (N n q : ℕ) (x : Reg n) (y : Reg (q+2)) :
    let O := q+2
    let P := q1CosWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x (fun k => y k ^^ q1CosWordResult N n q x k)) :=
  q1_cos_word_basis N n q x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_word_basis

example (N n q : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (q+2))) :
    let O := q+2
    let P := q1CosWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed n P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O xy.1 (fun k => xy.2 k ^^ q1CosWordResult N n q xy.1 k)) :=
  q1_cos_word_coherent N n q ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_word_coherent

example (N : ℕ) [NeZero N] (k : Fin N) (q : ℕ) :
    q1CosWordValue N N.size q (booleanWordEncode N.size k.val)=q1AngleCosineNumerator N k q q q :=
  q1_cos_word_label N k q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_word_label

private def nz (n : ℕ) (a b : Reg n) : Bool :=
  let p := q1CosWordNonzeroKernel n
  booleanDAGValue p.graph (booleanWordAdderInput n a b) (p.output 0)

example : nz 0 (fun _ => true) (fun _ => true)=false := by decide
example : nz 1 (fun _ => true) (booleanWordEncode 1 0)=false := by decide
example : nz 1 (fun _ => false) (booleanWordEncode 1 1)=true := by decide
example : nz 2 (fun _ => true) (booleanWordEncode 2 0)=false := by decide
example : nz 2 (fun _ => false) (booleanWordEncode 2 1)=true := by decide
example : nz 2 (fun _ => false) (booleanWordEncode 2 2)=true := by decide
example : nz 2 (fun _ => true) (booleanWordEncode 2 3)=true := by decide
example : nz 3 (fun _ => false) (booleanWordEncode 3 4)=true := by decide

example : let p := q1CosWordNonzeroKernel 2
    booleanDAGValue p.graph (fun _ => true) p.zero=false := by decide

example (N q : ℕ) (x : Reg 0) : q1CosWordValue N 0 q x=(2:ℤ)^q := by
  rw [q1_cos_word_value]
  have h : booleanWordLSBValue 0 x=0 := by rw [boolean_word_lsb_value]; simp
  simp only [q1CosWordExpected,h,ite_true]

example (q : ℕ) : q1CosWordValue 1 1 q (booleanWordEncode 1 0)=(2:ℤ)^q := by
  simpa only [q1AngleCosineNumerator,ite_true,Nat.size_one,Fin.coe_ofNat_eq_mod,Nat.reduceMod] using
    q1_cos_word_label 1 (0 : Fin 1) q
example : q1CosWordValue 4 3 0 (booleanWordEncode 3 0)=(1:ℤ) := by
  have h := q1_cos_word_label 4 (0 : Fin 4) 0
  rw [show Nat.size 4=3 by decide] at h
  simpa only [q1AngleCosineNumerator,ite_true,pow_zero,Fin.coe_ofNat_eq_mod,Nat.reduceMod] using h
example : q1CosWordValue 4 3 4 (booleanWordEncode 3 0)=(16:ℤ) := by
  have h := q1_cos_word_label 4 (0 : Fin 4) 4
  rw [show Nat.size 4=3 by decide] at h
  simpa only [q1AngleCosineNumerator,ite_true,show (2:ℤ)^4=16 by decide,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod] using h

example : QueryCount (reflectionCompile (booleanDAGSteps (q1CosWordProgram 0 0 0).graph
    (q1CosWordProgram 0 0 0).output))=0 := (q1_cos_word_resources 0 0 0).2.2.2.2.2.1

example (N n q : ℕ) (x : Reg n) :
    let O := q+2
    let P := q1CosWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x (fun k => true ^^ q1CosWordResult N n q x k)) :=
  q1_cos_word_basis N n q x (fun _ => true)
