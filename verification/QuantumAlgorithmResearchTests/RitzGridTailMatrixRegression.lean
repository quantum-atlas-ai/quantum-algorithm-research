import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftThreshold
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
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
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

example (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TailMatrixFrame M m p s) :=
  q1_tail_matrix_isometry M m p s

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_tail_matrix_isometry

example (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    (q1TailMatrixFrame M m p s)ᴴ * reflectionProgramMatrix (q1TailMatrixSteps M m p) * q1TailMatrixFrame M m p s =
      (fun i k => q1TailMatrixSignal M m p s i k/4) :=
  q1_tail_matrix_corner M m p s

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_tail_matrix_corner

example (M m : ℕ) (p : BooleanDAGWord (M+4) m) :
    let gs := q1TailMatrixSteps M m p
    reflectionLegal gs ∧ gs.length=(q1ComputedMeanSteps p).length+10 ∧
      gs.length=2*(booleanDAGSteps p.graph p.output).length+16*m^2+28*m+11 ∧
      gs.length ≤ 60*p.nodes+16*m^2+30*m+11 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p=M+4+p.nodes+(4*m+1) ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ :=
  q1_tail_matrix_resources M m p

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_tail_matrix_resources

example (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1TailMatrixSignal M m p s)
      (reflectionProgramMatrix (q1TailMatrixSteps M m p))
      (q1TailMatrixFrame M m p s) (q1TailMatrixFrame M m p s) 4 0 :=
  q1_tail_matrix_block_encoding M m p s

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_tail_matrix_block_encoding

private def emptyWord : BooleanDAGWord 4 0 := ⟨0,.nil,(fun j => Fin.elim0 j),0⟩
private def inputWord : BooleanDAGWord 6 1 := ⟨0,.nil,(fun _ => 2),0⟩
private def dirty : Reg 2 := ![true,true]
private theorem input_word (s : Reg 2) (i k : Fin 2 × Fin 2) :
    q1ComputedMeanWord inputWord (q1TailInput 2 s (q1FormedEntryBits i k)) = ![q1FormedEntryBits i k 0] := by
  funext j
  fin_cases j
  rfl

-- The metadata zero points at a true dirty-prefix bit; the program does not use it.
example : booleanDAGValue inputWord.graph (q1TailInput 2 dirty (fun _ => false)) inputWord.zero = true := by rfl
example : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TailMatrixFrame 2 1 inputWord dirty) :=
  q1_tail_matrix_isometry 2 1 inputWord dirty

example : ((q1TailMatrixFrame 2 1 inputWord dirty)ᴴ * reflectionProgramMatrix (q1TailMatrixSteps 2 1 inputWord) *
    q1TailMatrixFrame 2 1 inputWord dirty) (0,0) (1,0) = -(1/4:ℂ) := by
  rw [q1_tail_matrix_corner]
  change q1TailMatrixSignal 2 1 inputWord dirty (0,0) (1,0)/4 = _
  rw [q1TailMatrixSignal,input_word]
  norm_num [q1FormedEntryBits,q1ComparisonValue,bitVecEquiv_val_msb,Fin.sum_univ_succ,boolEquivFin2]
example : ((q1TailMatrixFrame 2 1 inputWord dirty)ᴴ * reflectionProgramMatrix (q1TailMatrixSteps 2 1 inputWord) *
    q1TailMatrixFrame 2 1 inputWord dirty) (1,0) (0,0) = 0 := by
  rw [q1_tail_matrix_corner]
  change q1TailMatrixSignal 2 1 inputWord dirty (1,0) (0,0)/4 = _
  rw [q1TailMatrixSignal,input_word]
  norm_num [q1FormedEntryBits,q1ComparisonValue,bitVecEquiv_val_msb,Fin.sum_univ_succ,boolEquivFin2]

example : (q1TailMatrixSteps 2 1 inputWord).length = 57 := by
  rw [(q1_tail_matrix_resources 2 1 inputWord).2.2.1]
  rfl
example : q1ComputedMeanWires inputWord = 11 := by decide
example : QueryCount (reflectionCompile (q1TailMatrixSteps 2 1 inputWord))=0 :=
  (q1_tail_matrix_resources 2 1 inputWord).2.2.2.2.1

example : (q1TailMatrixSteps 0 0 emptyWord).length = 11 := by
  rw [(q1_tail_matrix_resources 0 0 emptyWord).2.2.1]
  rfl
example : q1ComputedMeanWires emptyWord = 5 := by decide
example : ((q1TailMatrixFrame 0 0 emptyWord (fun _ => false))ᴴ * reflectionProgramMatrix (q1TailMatrixSteps 0 0 emptyWord) *
    q1TailMatrixFrame 0 0 emptyWord (fun _ => false)) (0,1) (1,0) = -(1/4:ℂ) := by
  rw [q1_tail_matrix_corner]
  change q1TailMatrixSignal 0 0 emptyWord (fun _ => false) (0,1) (1,0)/4 = _
  norm_num [q1TailMatrixSignal,q1ComparisonValue,bitVecEquiv_val_msb]

-- The real lift-production/threshold graph is an actual consumer of the matrix interface.
example (n w q b d : ℕ)
    (s : Reg (4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+2*n)) :
    let M := 4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+2*n
    let p := q1LiftThresholdProgram n w q b d
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1TailMatrixSignal M (b+6) p s)
      (reflectionProgramMatrix (q1TailMatrixSteps M (b+6) p))
      (q1TailMatrixFrame M (b+6) p s) (q1TailMatrixFrame M (b+6) p s) 4 0 :=
  q1_tail_matrix_block_encoding _ _ _ s

example (n w q b d : ℕ)
    (s : Reg (4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+2*n)) (i k : Fin 2 × Fin 2) :
    let M := 4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+2*n
    let x := q1TailInput M s (q1FormedEntryBits i k)
    q1TailMatrixSignal M (b+6) (q1LiftThresholdProgram n w q b d) s i k =
      (q1ComparisonValue (b+6) (booleanTableThresholdResult n (q1LiftThresholdWordWidth w q d) b d
        (booleanTableThresholdInput n (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x)
          (q1LiftThresholdFrequency n w q d x) (q1LiftThresholdEntry n w q d x))) : ℂ) := by
  dsimp only
  change (q1ComparisonValue (b+6) (q1LiftThresholdResult n w q b d _) : ℂ) = _
  rw [q1_lift_threshold_value]
