import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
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

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1RitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1RitzMatrixSteps N B d b) *
      q1RitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) :=
  q1_ritz_matrix_corner N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_ritz_matrix_corner

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1RitzMatrixSteps N B d b))
      (q1RitzMatrixFrame N j l B d b) (q1RitzMatrixFrame N j l B d b) 128 0 :=
  q1_ritz_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_ritz_matrix_block_encoding

example (N : ℕ) [NeZero N] :
    0 < q1RitzMeshScale N ∧ 128*q1RitzMeshScale N = 32/(N:ℝ)^2 :=
  q1_ritz_mesh_normalization N

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_ritz_mesh_normalization

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1RitzMatrixSteps N B d b))
      (q1RitzMatrixFrame N j l B d b) (q1RitzMatrixFrame N j l B d b)
      (128*q1RitzMeshScale N) 0 :=
  q1_ritz_scaled_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_ritz_scaled_matrix_block_encoding

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding
      (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1RitzMatrixSteps N B d b))
      (q1RitzMatrixFrame N j l B d b) (q1RitzMatrixFrame N j l B d b)
      (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) :=
  q1_ritz_approximate_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_ritz_approximate_matrix_block_encoding

example (N B d b : ℕ) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanTableThresholdProgram N.size w b d
    let gs := q1RitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=(q1ComputedMeanSteps p).length+10 ∧
      gs.length ≤ 2400*V^2+4080*V+14520*w^2+57240*w+360*N.size+16*(b+6)^2+30*b+48371 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1RitzMatrixWires N B d b ≤ 40*V^2+68*V+242*w^2+976*w+8*N.size+4*b+854 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1RitzMatrixWires N B d b)) ℂ :=
  q1_ritz_matrix_resources N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_ritz_matrix_resources

example : ((q1RitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 0) * q1RitzMatrixFrame 1 0 0 0 0 0)
      (0,0) (0,0) = (0:ℂ)/(128*2^0) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (0,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (0,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 0) * q1RitzMatrixFrame 1 0 0 0 0 0)
      (0,1) (0,1) = (0:ℂ)/(128*2^0) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (0,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (0,1) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 0) * q1RitzMatrixFrame 1 0 0 0 0 0)
      (0,1) (1,0) = (0:ℂ)/(128*2^0) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (0,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (0,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 0) * q1RitzMatrixFrame 1 0 0 0 0 0)
      (1,0) (1,0) = (0:ℂ)/(128*2^0) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (1,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (1,0) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 0)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 0) * q1RitzMatrixFrame 1 0 0 0 0 0)
      (1,1) (1,1) = (0:ℂ)/(128*2^0) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 0 (1,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 0).entries (1,1) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (0,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (0,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (1,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (1,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (0,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (0,1) = (5:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,1) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (1,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (1,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (0,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (0,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (1,0) = (5:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,0) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (1,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (0,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (0,1) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (1,0) = (0:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6) * q1RitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (1,1) = (2:ℂ)/(128*2^6) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,1) = 2 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 7) * q1RitzMatrixFrame 1 0 0 0 0 7)
      (0,0) (0,0) = (0:ℂ)/(128*2^7) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (0,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (0,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 7) * q1RitzMatrixFrame 1 0 0 0 0 7)
      (0,1) (0,1) = (10:ℂ)/(128*2^7) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (0,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (0,1) (0,1) = 10 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 7) * q1RitzMatrixFrame 1 0 0 0 0 7)
      (0,1) (1,0) = (0:ℂ)/(128*2^7) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (0,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (0,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 7) * q1RitzMatrixFrame 1 0 0 0 0 7)
      (1,0) (1,0) = (10:ℂ)/(128*2^7) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (1,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (1,0) (1,0) = 10 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1RitzMatrixFrame 1 0 0 0 0 7)ᴴ *
    reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 7) * q1RitzMatrixFrame 1 0 0 0 0 7)
      (1,1) (1,1) = (5:ℂ)/(128*2^7) := by
  rw [q1_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 7 (1,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 7).entries (1,1) (1,1) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : 128*q1RitzMeshScale 1 = 32 := by norm_num [q1RitzMeshScale]
example : 128*q1RitzMeshScale 4 = 2 := by norm_num [q1RitzMeshScale]
example : 128*q1RitzMeshScale 8 = (1/2:ℝ) := by norm_num [q1RitzMeshScale]

example : Qatlib.Concepts.BlockEncoding.BlockEncoding
    (q1RitzMeshScale 1 • q1RoundedRitzMatrix 1 0 0 0 0 6)
    (reflectionProgramMatrix (q1RitzMatrixSteps 1 0 0 6))
    (q1RitzMatrixFrame 1 0 0 0 0 6) (q1RitzMatrixFrame 1 0 0 0 0 6) 32 0 := by
  have h := q1_ritz_scaled_matrix_block_encoding 1 0 0 0 0 6
  have hk : 128*q1RitzMeshScale 1 = 32 := by norm_num [q1RitzMeshScale]
  simpa only [hk] using h

example : Qatlib.Concepts.BlockEncoding.BlockEncoding
    (q1RitzMeshScale 4 • q1SymbolRitzCorrection (q1AliasCos 4 0) (q1AliasCos 4 2))
    (reflectionProgramMatrix (q1RitzMatrixSteps 4 0 1 0))
    (q1RitzMatrixFrame 4 0 2 0 1 0) (q1RitzMatrixFrame 4 0 2 0 1 0)
    (128*q1RitzMeshScale 4) (q1RitzMeshScale 4*(16/(2:ℝ)^0+15/(2:ℝ)^1+4/(2:ℝ)^0)) :=
  q1_ritz_approximate_matrix_block_encoding 4 0 2 0 1 0

example : Qatlib.Concepts.BlockEncoding.BlockEncoding
    (q1RitzMeshScale 4 • q1SymbolRitzCorrection (q1AliasCos 4 2) (q1AliasCos 4 0))
    (reflectionProgramMatrix (q1RitzMatrixSteps 4 0 1 6))
    (q1RitzMatrixFrame 4 2 0 0 1 6) (q1RitzMatrixFrame 4 2 0 0 1 6)
    (128*q1RitzMeshScale 4) (q1RitzMeshScale 4*(16/(2:ℝ)^0+15/(2:ℝ)^1+4/(2:ℝ)^6)) :=
  q1_ritz_approximate_matrix_block_encoding 4 2 0 0 1 6

example : QueryCount (reflectionCompile (q1RitzMatrixSteps 4 0 1 6))=0 :=
  (q1_ritz_matrix_resources 4 0 1 6).2.2.2.1
example : QueryCount (reflectionCompile (q1RitzMatrixSteps 0 0 0 0))=0 :=
  (q1_ritz_matrix_resources 0 0 0 0).2.2.2.1
