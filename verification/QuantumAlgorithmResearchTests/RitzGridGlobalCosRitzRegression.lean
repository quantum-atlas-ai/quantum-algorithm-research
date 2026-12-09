import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalCosRitz
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0
  q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram q1SchurInverseWordProgram

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1CosRitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b) *
      q1CosRitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) :=
  q1_cos_ritz_matrix_corner N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_ritz_matrix_corner

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1CosRitzMatrixFrame N j l B d b) (q1CosRitzMatrixFrame N j l B d b) 128 0 :=
  q1_cos_ritz_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_ritz_matrix_block_encoding

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1CosRitzMatrixFrame N j l B d b) (q1CosRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N) 0 :=
  q1_cos_ritz_scaled_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_ritz_scaled_matrix_block_encoding

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1CosRitzMatrixFrame N j l B d b) (q1CosRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) :=
  q1_cos_ritz_approximate_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_ritz_approximate_matrix_block_encoding

example (N B d b : ℕ) :
    let w := q1CosRitzCosWidth N B
    let C := q1CosRitzMatrixNodeBound N B d b
    let p := q1CosRitzProgram N B d b
    let gs := q1CosRitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=2*(booleanDAGSteps p.graph p.output).length+16*(b+6)^2+28*(b+6)+11 ∧
      gs.length ≤ 60*C+16*(b+6)^2+30*(b+6)+11 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 2*(w+1)+2*N.size+4+C+4*(b+6)+1 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ :=
  q1_cos_ritz_matrix_resources N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_ritz_matrix_resources

example (N : ℕ) [NeZero N] (B : ℕ) :
    Function.Injective (fun k : Fin N × Fin N => q1CosRitzPrefix N k.1 k.2 B) :=
  q1_cos_ritz_prefix_injective N B

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_ritz_prefix_injective

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    (q1GlobalCosRitzFrame N B d b)ᴴ * reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b) *
      q1GlobalCosRitzFrame N B d b = (fun i k => q1RoundedAliasRitzMatrix N B d b i k/128) :=
  q1_global_cos_ritz_corner N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_cos_ritz_corner

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1GlobalCosRitzFrame N B d b) (q1GlobalCosRitzFrame N B d b) 128 0 :=
  q1_global_cos_ritz_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_cos_ritz_block_encoding

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1GlobalCosRitzFrame N B d b) (q1GlobalCosRitzFrame N B d b) (128*q1RitzMeshScale N) 0 :=
  q1_global_cos_ritz_scaled_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_cos_ritz_scaled_block_encoding

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1AliasBlockCorrection N)
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1GlobalCosRitzFrame N B d b) (q1GlobalCosRitzFrame N B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) :=
  q1_global_cos_ritz_approximate_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_cos_ritz_approximate_block_encoding

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (0,0) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (0,1) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (1,0) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (0,0) (1,1) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,0) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (0,0) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (0,1) = (5:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,1) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (1,0) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (0,1) (1,1) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (0,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (0,0) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (0,1) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (1,0) = (5:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,0) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (1,0) (1,1) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,0) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (0,0) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (0,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (0,1) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (0,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (1,0) = (0:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (1,0)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1CosRitzMatrixFrame 1 0 0 0 0 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 1 0 0 6) * q1CosRitzMatrixFrame 1 0 0 0 0 6)
      (1,1) (1,1) = (2:ℂ)/8192 := by
  rw [q1_cos_ritz_matrix_corner]
  change q1RoundedRitzMatrix 1 0 0 0 0 6 (1,1) (1,1)/128 = _
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,1) = 2 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : Function.Injective (fun k : Fin 4 × Fin 4 => q1CosRitzPrefix 4 k.1 k.2 0) :=
  q1_cos_ritz_prefix_injective 4 0
example : q1CosRitzPrefix 4 0 2 0 ≠ q1CosRitzPrefix 4 2 0 0 := by
  intro h
  have hf := @q1_cos_ritz_prefix_injective 4 _ 0 ((0,2):Fin 4 × Fin 4) (2,0) h
  have he : (0:Fin 4)=2 := congrArg Prod.fst hf
  have hv := congrArg Fin.val he
  norm_num at hv

example : ((q1GlobalCosRitzFrame 4 0 1 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 4 0 1 6) * q1GlobalCosRitzFrame 4 0 1 6)
      ((0,1),(0,2)) ((1,0),(2,0))=0 := by
  rw [q1_global_cos_ritz_corner]
  simp [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply]
example : ((q1GlobalCosRitzFrame 4 0 1 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 4 0 1 6) * q1GlobalCosRitzFrame 4 0 1 6)
      ((1,0),(2,0)) ((0,1),(0,2))=0 := by
  rw [q1_global_cos_ritz_corner]
  simp [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply]
example : ((q1GlobalCosRitzFrame 4 0 1 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 4 0 1 6) * q1GlobalCosRitzFrame 4 0 1 6)
      ((0,1),(0,2)) ((1,0),(0,2))=q1RoundedRitzMatrix 4 0 2 0 1 6 (0,1) (1,0)/128 := by
  rw [q1_global_cos_ritz_corner]
  simp [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply]
example : ((q1GlobalCosRitzFrame 4 0 1 6)ᴴ *
    reflectionProgramMatrix (q1CosRitzMatrixSteps 4 0 1 6) * q1GlobalCosRitzFrame 4 0 1 6)
      ((1,1),(2,0)) ((0,1),(2,0))=q1RoundedRitzMatrix 4 2 0 0 1 6 (1,1) (0,1)/128 := by
  rw [q1_global_cos_ritz_corner]
  simp [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply]

example : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1GlobalCosRitzFrame 4 0 1 6) :=
  (q1_global_cos_ritz_block_encoding 4 0 1 6).left_isometry
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale 4 • q1AliasBlockCorrection 4)
    (reflectionProgramMatrix (q1CosRitzMatrixSteps 4 0 1 6))
    (q1GlobalCosRitzFrame 4 0 1 6) (q1GlobalCosRitzFrame 4 0 1 6) (128*q1RitzMeshScale 4)
    (q1RitzMeshScale 4*(16/(2:ℝ)^0+15/(2:ℝ)^1+4/(2:ℝ)^6)) :=
  q1_global_cos_ritz_approximate_block_encoding 4 0 1 6

example : QueryCount (reflectionCompile (q1CosRitzMatrixSteps 4 0 1 6))=0 :=
  (q1_cos_ritz_matrix_resources 4 0 1 6).2.2.2.1
example : QueryCount (reflectionCompile (q1CosRitzMatrixSteps 0 0 0 0))=0 :=
  (q1_cos_ritz_matrix_resources 0 0 0 0).2.2.2.1
example : q1CosRitzPrefixWidth 1 0+4=28 ∧ q1CosRitzPrefixWidth 4 0+4=40 := by decide
example : 128*q1RitzMeshScale 1=32 ∧ 128*q1RitzMeshScale 4=2 ∧ 128*q1RitzMeshScale 8=1/2 := by
  norm_num [q1RitzMeshScale]

example (N : ℕ) [NeZero N] (j l j' l' : Fin N) (B d b : ℕ) :
    let U := reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b)
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b) U
      (q1CosRitzMatrixFrame N j l B d b) (q1CosRitzMatrixFrame N j l B d b) 128 0 ∧
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j' l' B d b) U
      (q1CosRitzMatrixFrame N j' l' B d b) (q1CosRitzMatrixFrame N j' l' B d b) 128 0 :=
  ⟨q1_cos_ritz_matrix_block_encoding N j l B d b,q1_cos_ritz_matrix_block_encoding N j' l' B d b⟩
