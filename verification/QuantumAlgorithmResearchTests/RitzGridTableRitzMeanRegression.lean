import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableThreshold
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators
set_option autoImplicit false

example (n w : ℕ) (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanTableSelectedInput n w (booleanTableThresholdInput n w
      (q1FormingTableInput w K L W) f (q1FormedEntryBits i k)) =
      booleanWordCoarseInput n w (q1FormedQuotientInput w K L W i k) f (q1FormedEntryBits i k) :=
  q1_table_selected_input n w K L W f i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_table_selected_input

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1AllTableThresholdWord N j l B d b i k =
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) :=
  q1_all_table_threshold_word N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_table_threshold_word

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let p := booleanTableThresholdProgram N.size (q1AngleFormingWidth N B d) b d
    let x := q1AllTableThresholdInput N j l B d i k
    ((q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p) x x =
      ((((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) :=
  q1_all_table_computed_mean N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_table_computed_mean

example (N B d b : ℕ) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanTableThresholdProgram N.size w b d
    let gs := q1ComputedMeanSteps p
    reflectionLegal gs ∧
      gs.length ≤ 2400*V^2+4080*V+14520*w^2+57240*w+360*N.size+16*(b+6)^2+30*b+48361 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      q1ComputedMeanWires p ≤ 40*V^2+68*V+242*w^2+976*w+8*N.size+4*b+854 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComputedMeanFrame p) :=
  q1_all_table_computed_mean_resources N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_table_computed_mean_resources


private def suppliedL : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun i =>
  if i=(0,0) then ![1,-2,3] else if i=(0,1) then ![-4,5,0]
  else if i=(1,0) then ![6,-7,8] else ![0,-1,-2]
private def suppliedW : Matrix (Fin 3) (Fin 3) ℤ := !![1,3,-2; -4,0,5; 6,-7,8]

example : booleanTableSelectedInput 1 0 (booleanTableThresholdInput 1 0
    (q1FormingTableInput 0 (-3) suppliedL suppliedW) ![true,false] (q1FormedEntryBits (1,0) (0,1))) =
    booleanWordCoarseInput 1 0 (q1FormedQuotientInput 0 (-3) suppliedL suppliedW (1,0) (0,1))
      ![true,false] (q1FormedEntryBits (1,0) (0,1)) := q1_table_selected_input 1 0 (-3) suppliedL suppliedW _ _ _
example : booleanTableSelectedInput 0 4 (booleanTableThresholdInput 0 4
    (q1FormingTableInput 4 0 suppliedL suppliedW) (fun _ => false) (q1FormedEntryBits (0,1) (1,0))) =
    booleanWordCoarseInput 0 4 (q1FormedQuotientInput 4 0 suppliedL suppliedW (0,1) (1,0))
      (fun _ => false) (q1FormedEntryBits (0,1) (1,0)) := q1_table_selected_input 0 4 0 suppliedL suppliedW _ _ _

-- At w0 the original magnitude is empty; the actually selected sign remains.
example : booleanTableSelectedInput 1 0 (booleanTableThresholdInput 1 0
    (q1FormingTableInput 0 (-3) suppliedL suppliedW) ![true,false] (q1FormedEntryBits (0,1) (1,0))) (0 : Fin 22) = true := by
  rw [q1_table_selected_input]
  decide

private noncomputable def actualCorner (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) : ℂ :=
  let p := booleanTableThresholdProgram N.size (q1AngleFormingWidth N B d) b d
  let x := q1AllTableThresholdInput N j l B d i k
  ((q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p) x x
private theorem actual_value (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    actualCorner N j l B d b i k =
      ((((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) :=
  q1_all_table_computed_mean N j l B d b i k

example : actualCorner 1 0 0 0 0 0 (1,1) (1,1) = (0/(32) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (1,1) (1,1) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (0,0) (0,0) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,0) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (0,0) (0,1) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,1) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (0,0) (1,0) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,0) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (0,0) (1,1) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,1) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (0,1) (0,0) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,0) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (0,1) (0,1) = (5/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,1) = 5 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (0,1) (1,0) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,0) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (0,1) (1,1) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,1) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (1,0) (0,0) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,0) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (1,0) (0,1) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,1) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (1,0) (1,0) = (5/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,0) = 5 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (1,0) (1,1) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,1) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (1,1) (0,0) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,0) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (1,1) (0,1) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,1) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (1,1) (1,0) = (0/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,0) = 0 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 6 (1,1) (1,1) = (2/(2048) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,1) = 2 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 7 (0,1) (0,1) = (10/(4096) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (0,1) (0,1) = 10 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 7 (1,0) (1,0) = (10/(4096) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (1,0) (1,0) = 10 := by decide
  rw [hz]
  norm_num

example : actualCorner 1 0 0 0 0 7 (1,1) (1,1) = (5/(4096) : ℂ) := by
  rw [actual_value]
  have hz : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (1,1) (1,1) = 5 := by decide
  rw [hz]
  norm_num

example : (bitVecEquiv 12 (q1AllTableThresholdWord 1 0 0 0 0 6 (0,1) (0,1))).val = 2053 := by
  rw [q1_all_table_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide
example : q1AllTableThresholdWord 4 0 2 0 1 0 (0,1) (1,0) =
    q1SignedThresholdWord 0 ((q1AngleRetainedAllRitzCorrectionScan 4 0 2 0 1 0).entries (0,1) (1,0)) :=
  q1_all_table_threshold_word 4 0 2 0 1 0 (0,1) (1,0)
example : q1AllTableThresholdWord 4 2 0 0 1 6 (1,1) (0,1) =
    q1SignedThresholdWord 6 ((q1AngleRetainedAllRitzCorrectionScan 4 2 0 0 1 6).entries (1,1) (0,1)) :=
  q1_all_table_threshold_word 4 2 0 0 1 6 (1,1) (0,1)
example (N B d b : ℕ) : QueryCount (reflectionCompile (q1ComputedMeanSteps
    (booleanTableThresholdProgram N.size (q1AngleFormingWidth N B d) b d))) = 0 :=
  (q1_all_table_computed_mean_resources N B d b).2.2.1
