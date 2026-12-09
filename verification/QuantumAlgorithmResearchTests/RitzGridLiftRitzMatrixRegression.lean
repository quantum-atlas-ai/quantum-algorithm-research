import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftRitzMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1LiftThresholdResult N.size (q1LiftRitzScalarWidth N B) (q1LiftRitzPrecision N B) b d
      (q1LiftRitzInput N j l B d i k) =
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) :=
  q1_lift_ritz_threshold_word N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_ritz_threshold_word

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1LiftRitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b) *
      q1LiftRitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) :=
  q1_lift_ritz_matrix_corner N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_ritz_matrix_corner

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b))
      (q1LiftRitzMatrixFrame N j l B d b) (q1LiftRitzMatrixFrame N j l B d b) 128 0 :=
  q1_lift_ritz_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_ritz_matrix_block_encoding

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b))
      (q1LiftRitzMatrixFrame N j l B d b) (q1LiftRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N) 0 :=
  q1_lift_ritz_scaled_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_ritz_scaled_matrix_block_encoding

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b))
      (q1LiftRitzMatrixFrame N j l B d b) (q1LiftRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) :=
  q1_lift_ritz_approximate_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_ritz_approximate_matrix_block_encoding

example (N B d b : ℕ) :
    let q := q1LiftRitzPrecision N B
    let w := q1LiftRitzScalarWidth N B
    let v := q1LiftThresholdWordWidth w q d
    let V := booleanWordBilinearQuotientWidth v b d
    let p := q1LiftRitzProgram N B d b
    let gs := q1LiftRitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=2*(booleanDAGSteps p.graph p.output).length+16*(b+6)^2+28*(b+6)+11 ∧
      gs.length ≤ 2400*V^2+4080*V+14520*v^2+57240*v+1320*w^2+1980*w+360*N.size+16*(b+6)^2+30*b+49451 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 40*V^2+68*V+242*v^2+963*v+22*w^2+37*w+8*N.size+4*b+863 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ :=
  q1_lift_ritz_matrix_resources N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_ritz_matrix_resources

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 0) * q1LiftRitzMatrixFrame 1 0 0 0 0 0)
      (0,0) (0,0) = (0:ℂ)/(128*2^0) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (0,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (0,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 0) * q1LiftRitzMatrixFrame 1 0 0 0 0 0)
      (0,1) (0,1) = (0:ℂ)/(128*2^0) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (0,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (0,1) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 0) * q1LiftRitzMatrixFrame 1 0 0 0 0 0)
      (0,1) (1,0) = (0:ℂ)/(128*2^0) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (0,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (0,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 0) * q1LiftRitzMatrixFrame 1 0 0 0 0 0)
      (1,0) (1,0) = (0:ℂ)/(128*2^0) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (1,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (1,0) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 0) * q1LiftRitzMatrixFrame 1 0 0 0 0 0)
      (1,1) (1,1) = (0:ℂ)/(128*2^0) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (1,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (1,1) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (0,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (0,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (1,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (1,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (0,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (0,1) = (5:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,1) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (1,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (1,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (0,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (0,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (1,0) = (5:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,0) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (1,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (0,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (0,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (1,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6) * q1LiftRitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (1,1) = (2:ℂ)/(128*2^6) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,1) = 2 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 7) * q1LiftRitzMatrixFrame 1 0 0 0 0 7)
      (0,0) (0,0) = (0:ℂ)/(128*2^7) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (0,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (0,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 7) * q1LiftRitzMatrixFrame 1 0 0 0 0 7)
      (0,1) (0,1) = (10:ℂ)/(128*2^7) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (0,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (0,1) (0,1) = 10 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 7) * q1LiftRitzMatrixFrame 1 0 0 0 0 7)
      (0,1) (1,0) = (0:ℂ)/(128*2^7) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (0,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (0,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 7) * q1LiftRitzMatrixFrame 1 0 0 0 0 7)
      (1,0) (1,0) = (10:ℂ)/(128*2^7) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (1,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (1,0) (1,0) = 10 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1LiftRitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 7) * q1LiftRitzMatrixFrame 1 0 0 0 0 7)
      (1,1) (1,1) = (5:ℂ)/(128*2^7) := by
  rw [q1_lift_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (1,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (1,1) (1,1) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : 128*q1RitzMeshScale 1 = 32 := by norm_num [q1RitzMeshScale]
example : 128*q1RitzMeshScale 4 = 2 := by norm_num [q1RitzMeshScale]
example : 128*q1RitzMeshScale 8 = (1/2:ℝ) := by norm_num [q1RitzMeshScale]

example : Qatlib.Concepts.BlockEncoding.BlockEncoding
    (q1RitzMeshScale 1 • q1RoundedRitzMatrix 1 0 0 0 0 6)
    (reflectionProgramMatrix (q1LiftRitzMatrixSteps 1 0 0 6))
    (q1LiftRitzMatrixFrame 1 0 0 0 0 6) (q1LiftRitzMatrixFrame 1 0 0 0 0 6) 32 0 := by
  have h := q1_lift_ritz_scaled_matrix_block_encoding 1 0 0 0 0 6
  have hk : 128*q1RitzMeshScale 1 = 32 := by norm_num [q1RitzMeshScale]
  simpa only [hk] using h

example : Qatlib.Concepts.BlockEncoding.BlockEncoding
    (q1RitzMeshScale 4 • q1SymbolRitzCorrection (q1AliasCos 4 0) (q1AliasCos 4 2))
    (reflectionProgramMatrix (q1LiftRitzMatrixSteps 4 0 1 0))
    (q1LiftRitzMatrixFrame 4 0 2 0 1 0) (q1LiftRitzMatrixFrame 4 0 2 0 1 0)
    (128*q1RitzMeshScale 4) (q1RitzMeshScale 4*(16/(2:ℝ)^0+15/(2:ℝ)^1+4/(2:ℝ)^0)) :=
  q1_lift_ritz_approximate_matrix_block_encoding 4 0 2 0 1 0

example : Qatlib.Concepts.BlockEncoding.BlockEncoding
    (q1RitzMeshScale 4 • q1SymbolRitzCorrection (q1AliasCos 4 2) (q1AliasCos 4 0))
    (reflectionProgramMatrix (q1LiftRitzMatrixSteps 4 0 1 6))
    (q1LiftRitzMatrixFrame 4 2 0 0 1 6) (q1LiftRitzMatrixFrame 4 2 0 0 1 6)
    (128*q1RitzMeshScale 4) (q1RitzMeshScale 4*(16/(2:ℝ)^0+15/(2:ℝ)^1+4/(2:ℝ)^6)) :=
  q1_lift_ritz_approximate_matrix_block_encoding 4 2 0 0 1 6

example : QueryCount (reflectionCompile (q1LiftRitzMatrixSteps 4 0 1 6))=0 :=
  (q1_lift_ritz_matrix_resources 4 0 1 6).2.2.2.1
example : QueryCount (reflectionCompile (q1LiftRitzMatrixSteps 0 0 0 0))=0 :=
  (q1_lift_ritz_matrix_resources 0 0 0 0).2.2.2.1

-- The actual MSB-first result has value 2048 + 5.
example : (bitVecEquiv 12 (q1LiftThresholdResult (1:ℕ).size (q1LiftRitzScalarWidth 1 0)
    (q1LiftRitzPrecision 1 0) 6 0 (q1LiftRitzInput 1 0 0 0 0 (0,1) (0,1)))).val = 2053 := by
  rw [q1_lift_ritz_threshold_word 1 0 0 0 0 6 (0,1) (0,1)]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : q1LiftThresholdResult 3 (q1LiftRitzScalarWidth 4 0) (q1LiftRitzPrecision 4 0) 0 1
    (q1LiftRitzInput 4 0 2 0 1 (0,1) (1,0)) =
    q1SignedThresholdWord 0 ((q1AngleRetainedAllRitzCorrectionScan 4 0 2 0 1 0).entries (0,1) (1,0)) :=
  q1_lift_ritz_threshold_word 4 0 2 0 1 0 (0,1) (1,0)
example : q1LiftThresholdResult 3 (q1LiftRitzScalarWidth 4 0) (q1LiftRitzPrecision 4 0) 6 1
    (q1LiftRitzInput 4 2 0 0 1 (1,1) (0,1)) =
    q1SignedThresholdWord 6 ((q1AngleRetainedAllRitzCorrectionScan 4 2 0 0 1 6).entries (1,1) (0,1)) :=
  q1_lift_ritz_threshold_word 4 2 0 0 1 6 (1,1) (0,1)

-- Four signed scalar words, W9 and frequency, followed by four entry bits.
example : q1LiftRitzPrecision 1 0 = 9 ∧ q1LiftRitzScalarWidth 1 0 = 11 ∧
    q1LiftRitzPrefixWidth 1 0 0 + 4 = 351 := by decide
example : q1LiftRitzPrecision 4 0 = 13 ∧ q1LiftRitzScalarWidth 4 0 = 15 ∧
    q1LiftRitzPrefixWidth 4 0 1 + 4 = 479 := by decide

-- Distinct labels use the same unitary with their own input frames.
example (N : ℕ) [NeZero N] (j l j' l' : Fin N) (B d b : ℕ) :
    let U := reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b)
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b) U
      (q1LiftRitzMatrixFrame N j l B d b) (q1LiftRitzMatrixFrame N j l B d b) 128 0 ∧
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j' l' B d b) U
      (q1LiftRitzMatrixFrame N j' l' B d b) (q1LiftRitzMatrixFrame N j' l' B d b) 128 0 :=
  ⟨q1_lift_ritz_matrix_block_encoding N j l B d b,
    q1_lift_ritz_matrix_block_encoding N j' l' B d b⟩
