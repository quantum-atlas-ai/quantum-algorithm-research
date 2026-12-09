import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedRitzMean
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData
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

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let p := booleanWordThresholdProgram N.size (q1AngleFormingWidth N B d) b d
    let x := q1AllFormedQuotientInput N j l B d i k
    ((q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p) x x =
      ((((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) :=
  q1_all_retained_computed_mean N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_retained_computed_mean

example (N B d b : ℕ) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordThresholdProgram N.size w b d
    let gs := q1ComputedMeanSteps p
    reflectionLegal gs ∧
      gs.length ≤ 2400*V^2+4080*V+14520*w^2+54000*w+360*N.size+16*(b+6)^2+30*b+45121 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      q1ComputedMeanWires p ≤ 40*V^2+68*V+242*w^2+916*w+8*N.size+4*b+794 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComputedMeanFrame p) :=
  q1_all_retained_computed_mean_resources N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_retained_computed_mean_resources


private noncomputable def actualCorner (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) : ℂ :=
  let p := booleanWordThresholdProgram N.size (q1AngleFormingWidth N B d) b d
  let x := q1AllFormedQuotientInput N j l B d i k
  ((q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p) x x
private theorem actual_value (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    actualCorner N j l B d b i k =
      ((((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) :=
  q1_all_retained_computed_mean N j l B d b i k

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

example : actualCorner 4 0 2 0 1 0 (0,1) (1,0) =
    ((((q1AngleRetainedAllRitzCorrectionScan 4 0 2 0 1 0).entries (0,1) (1,0) : ℝ)/32 : ℝ) : ℂ) := by
  simpa using actual_value 4 0 2 0 1 0 (0,1) (1,0)
example : actualCorner 4 2 0 0 1 6 (1,1) (0,1) =
    ((((q1AngleRetainedAllRitzCorrectionScan 4 2 0 0 1 6).entries (1,1) (0,1) : ℝ)/2048 : ℝ) : ℂ) := by
  simpa only [show (32*(2:ℝ)^6)=(2048:ℝ) by norm_num] using
    actual_value 4 2 0 0 1 6 (1,1) (0,1)

example (N B d b : ℕ) :
    QueryCount (reflectionCompile (q1ComputedMeanSteps
      (booleanWordThresholdProgram N.size (q1AngleFormingWidth N B d) b d))) = 0 :=
  (q1_all_retained_computed_mean_resources N B d b).2.2.1
