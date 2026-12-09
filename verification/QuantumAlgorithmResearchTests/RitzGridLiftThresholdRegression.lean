import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftThreshold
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

example (n w q b d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    q1LiftThresholdResult n w q b d x =
      booleanTableThresholdResult n (q1LiftThresholdWordWidth w q d) b d
        (booleanTableThresholdInput n (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x)
          (q1LiftThresholdFrequency n w q d x) (q1LiftThresholdEntry n w q d x)) :=
  q1_lift_threshold_value n w q b d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_threshold_value

example (n w q b d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    booleanDAGValue (q1LiftThresholdProgram n w q b d).graph x (q1LiftThresholdProgram n w q b d).zero = false :=
  q1_lift_threshold_zero n w q b d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_threshold_zero

example (n w q b d : ℕ) :
    let v := q1LiftThresholdWordWidth w q d
    let V := booleanWordBilinearQuotientWidth v b d
    let p := q1LiftThresholdProgram n w q b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ 40*V^2+68*V+242*v^2+954*v+22*w^2+33*w+6*n+821 ∧ reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+2040*V+7260*v^2+28620*v+660*w^2+990*w+180*n+b+24636 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1LiftThresholdInputWidth n w q d+p.nodes+(b+6) ≤
        40*V^2+68*V+242*v^2+963*v+22*w^2+37*w+8*n+b+844 :=
  q1_lift_threshold_resources n w q b d

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_threshold_resources

example (n w q b d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) (y : Reg (b+6)) :
    let M := q1LiftThresholdInputWidth n w q d
    let p := q1LiftThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun j => y j ^^ q1LiftThresholdResult n w q b d x j)) :=
  q1_lift_threshold_basis n w q b d x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_threshold_basis

example (n w q b d : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1LiftThresholdInputWidth n w q d) × Reg (b+6))) :
    let M := q1LiftThresholdInputWidth n w q d
    let p := q1LiftThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes (b+6) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) xy.1 (fun j => xy.2 j ^^ q1LiftThresholdResult n w q b d xy.1 j)) :=
  q1_lift_threshold_coherent n w q b d ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_threshold_coherent

private def zeroDetailInput : Reg (q1LiftThresholdInputWidth 0 0 0 0) :=
  fun j => decide (j.val=23 ∨ j.val=25)
example : (bitVecEquiv 12 (q1LiftThresholdResult 0 0 0 6 0 zeroDetailInput)).val = 2053 := by
  rw [q1_lift_threshold_value]
  have he : q1LiftThresholdEntry 0 0 0 0 zeroDetailInput = q1FormedEntryBits (0,1) (0,1) := by decide
  have hf : q1LiftThresholdFrequency 0 0 0 0 zeroDetailInput = (fun _ => false) := by
    funext j
    exact Fin.elim0 j
  rw [he,hf,q1_raw_table_threshold_word]
  have hz : q1RawTableCorrection 0 (q1LiftThresholdWordWidth 0 0 0) 6 0 (q1LiftProducedTable 0 0 0 0 zeroDetailInput)
      (fun _ => false) (0,1) (0,1) = 5 := by decide
  rw [hz]
  simp only [q1RawTableThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

private def direction0 : Reg (q1LiftThresholdInputWidth 1 0 0 0) := fun j => decide (j.val=22)
example : (bitVecEquiv 6 (q1LiftThresholdResult 1 0 0 0 0 direction0)).val = 32 := by
  rw [q1_lift_threshold_value]
  have he : q1LiftThresholdEntry 1 0 0 0 direction0 = q1FormedEntryBits (0,0) (0,0) := by decide
  have hf : q1LiftThresholdFrequency 1 0 0 0 direction0 = ![true,false] := by decide
  rw [he,hf,q1_raw_table_threshold_word]
  have hz : q1RawTableCorrection 1 (q1LiftThresholdWordWidth 0 0 0) 0 0 (q1LiftProducedTable 1 0 0 0 direction0)
      ![true,false] (0,0) (0,0) = 0 := by decide +kernel
  rw [hz]
  simp only [q1RawTableThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

private def direction1 : Reg (q1LiftThresholdInputWidth 1 0 0 0) := fun j => decide (j.val=23 ∨ j.val=25 ∨ j.val=26)
example : (bitVecEquiv 6 (q1LiftThresholdResult 1 0 0 0 0 direction1)).val = 32 := by
  rw [q1_lift_threshold_value]
  have he : q1LiftThresholdEntry 1 0 0 0 direction1 = q1FormedEntryBits (0,1) (1,0) := by decide
  have hf : q1LiftThresholdFrequency 1 0 0 0 direction1 = ![false,true] := by decide
  rw [he,hf,q1_raw_table_threshold_word]
  have hz : q1RawTableCorrection 1 (q1LiftThresholdWordWidth 0 0 0) 0 0 (q1LiftProducedTable 1 0 0 0 direction1)
      ![false,true] (0,1) (1,0) = 0 := by decide +kernel
  rw [hz]
  simp only [q1RawTableThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

-- Padding keeps the real negative-zero sign and all low magnitude zeros.
example : q1RawTableWord 3 (q1LiftProducedTable 1 0 2 0 (fun _ => false)) 0 (Fin.last 3) = true := by decide +kernel
example : q1RawTableValue 3 (q1LiftProducedTable 1 0 2 0 (fun _ => false)) 0 = 0 := by decide +kernel
example : q1LiftThresholdInputWidth 0 0 0 0 = 26 := by decide
example : q1LiftThresholdInputWidth 1 0 2 0 = 46 := by decide
example : (q1LiftThresholdPrefix 0 0 0 0).nodes = 18 := by decide
example : QueryCount (reflectionCompile (booleanDAGSteps
    (q1LiftThresholdProgram 1 0 0 0 0).graph (q1LiftThresholdProgram 1 0 0 0 0).output))=0 :=
  (q1_lift_threshold_resources 1 0 0 0 0).2.2.2.1
