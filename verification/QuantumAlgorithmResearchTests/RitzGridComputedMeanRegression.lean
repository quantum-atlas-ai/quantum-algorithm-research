import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ClusterPatterns.AdaptiveEuler
open Qatlib.Concepts.Execution.WorkspaceCP

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators
set_option autoImplicit false

example (M m : ℕ) (p : BooleanDAGWord M m) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComputedMeanFrame p) :=
  q1_computed_mean_frame_isometry M m p

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_computed_mean_frame_isometry

example (M m : ℕ) (p : BooleanDAGWord M m) :
    (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p =
      Matrix.diagonal (fun x : Reg M => (q1ComparisonValue m (q1ComputedMeanWord p x) : ℂ)) :=
  q1_computed_mean_corner M m p

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_computed_mean_corner

example (M m : ℕ) (p : BooleanDAGWord M m) :
    let gs := q1ComputedMeanSteps p
    reflectionLegal gs ∧
      gs.length = 2*(booleanDAGSteps p.graph p.output).length+16*m^2+28*m+1 ∧
      gs.length ≤ 60*p.nodes+16*m^2+30*m+1 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ :=
  q1_computed_mean_resources M m p

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_computed_mean_resources


private def toy : BooleanDAGWord 1 2 :=
  ⟨2,((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil : BooleanDAG 1 0).snoc (.constant false)).snoc (.constant true),
    (fun j => if j.val=0 then ⟨0,by omega⟩ else ⟨2,by omega⟩),⟨1,by omega⟩⟩
private theorem toy_word (x : Reg 1) : q1ComputedMeanWord toy x = ![x 0,true] := by
  funext j
  fin_cases j <;> rfl

example : q1ComputedMeanWires toy = 12 := by decide
example : (q1ComputedMeanArithInject toy) (3 : Fin 5) =
    (q1ComputedMeanCompareInject toy) (0 : Fin 9) := by rfl
example : (q1ComputedMeanArithInject toy) (4 : Fin 5) =
    (q1ComputedMeanCompareInject toy) (1 : Fin 9) := by rfl
example : (q1ComputedMeanCompareInject toy) (2 : Fin 9) = (5 : Fin 12) := by rfl

example : ((q1ComputedMeanFrame toy)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps toy) *
    q1ComputedMeanFrame toy) (fun _ => false) (fun _ => false) = -(1/2 : ℂ) := by
  rw [q1_computed_mean_corner,Matrix.diagonal_apply,ite_eq_left rfl,toy_word]
  norm_num [q1ComparisonValue,bitVecEquiv_val_msb,Fin.sum_univ_succ,boolEquivFin2]
example : ((q1ComputedMeanFrame toy)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps toy) *
    q1ComputedMeanFrame toy) (fun _ => true) (fun _ => true) = (1/2 : ℂ) := by
  rw [q1_computed_mean_corner,Matrix.diagonal_apply,ite_eq_left rfl,toy_word]
  norm_num [q1ComparisonValue,bitVecEquiv_val_msb,Fin.sum_univ_succ,boolEquivFin2]
example : ((q1ComputedMeanFrame toy)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps toy) *
    q1ComputedMeanFrame toy) (fun _ => false) (fun _ => true) = 0 := by
  rw [q1_computed_mean_corner,Matrix.diagonal_apply,ite_eq_right (by decide)]

example : (q1ComputedMeanSteps toy).length = 129 := by
  rw [(q1_computed_mean_resources 1 2 toy).2.1]
  rfl

private def emptyWord : BooleanDAGWord 0 0 :=
  ⟨1,(Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil : BooleanDAG 0 0).snoc (.constant false),(fun i => Fin.elim0 i),⟨0,by omega⟩⟩
example : (q1ComputedMeanSteps emptyWord).length = 1 := by
  rw [(q1_computed_mean_resources 0 0 emptyWord).2.1]
  rfl
example (x : Reg 0) : ((q1ComputedMeanFrame emptyWord)ᴴ *
    reflectionProgramMatrix (q1ComputedMeanSteps emptyWord) *q1ComputedMeanFrame emptyWord) x x = -1 := by
  rw [q1_computed_mean_corner,Matrix.diagonal_apply,ite_eq_left rfl]
  norm_num [q1ComparisonValue,bitVecEquiv_val_msb]
