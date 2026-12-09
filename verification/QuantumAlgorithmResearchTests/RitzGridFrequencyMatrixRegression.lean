import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalFrequencyRitz
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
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
attribute [local irreducible] q1FrequencyRitzMatrixProgram q1FrequencyRitzThresholdProgram

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1FrequencyRitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b) *
      q1FrequencyRitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) :=
  q1_frequency_ritz_matrix_corner N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_matrix_corner

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1FrequencyRitzMatrixFrame N j l B d b) (q1FrequencyRitzMatrixFrame N j l B d b) 128 0 :=
  q1_frequency_ritz_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_matrix_block_encoding

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1FrequencyRitzMatrixFrame N j l B d b) (q1FrequencyRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N) 0 :=
  q1_frequency_ritz_scaled_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_scaled_matrix_block_encoding

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1FrequencyRitzMatrixFrame N j l B d b) (q1FrequencyRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) :=
  q1_frequency_ritz_approximate_matrix_block_encoding N j l B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_approximate_matrix_block_encoding

example (N B d b : ℕ) :
    let C := q1FrequencyRitzMatrixNodeBound N B d b
    let p := q1FrequencyRitzMatrixProgram N B d b
    let gs := q1FrequencyRitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=2*(booleanDAGSteps p.graph p.output).length+16*(b+6)^2+28*(b+6)+11 ∧
      gs.length ≤ 60*C+16*(b+6)^2+30*(b+6)+11 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 2*N.size+4+C+4*(b+6)+1 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ :=
  q1_frequency_ritz_matrix_resources N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_matrix_resources

example (N : ℕ) :
    Function.Injective (fun k : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N k.1 k.2) :=
  q1_frequency_ritz_matrix_prefix_injective N

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_matrix_prefix_injective

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    (q1GlobalFrequencyRitzFrame N B d b)ᴴ * reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b) *
      q1GlobalFrequencyRitzFrame N B d b = (fun i k => q1RoundedAliasRitzMatrix N B d b i k/128) :=
  q1_global_frequency_ritz_corner N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_frequency_ritz_corner

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1GlobalFrequencyRitzFrame N B d b) (q1GlobalFrequencyRitzFrame N B d b) 128 0 :=
  q1_global_frequency_ritz_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_frequency_ritz_block_encoding

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1GlobalFrequencyRitzFrame N B d b) (q1GlobalFrequencyRitzFrame N B d b) (128*q1RitzMeshScale N) 0 :=
  q1_global_frequency_ritz_scaled_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_frequency_ritz_scaled_block_encoding

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1AliasBlockCorrection N)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1GlobalFrequencyRitzFrame N B d b) (q1GlobalFrequencyRitzFrame N B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) :=
  q1_global_frequency_ritz_approximate_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_frequency_ritz_approximate_block_encoding

example : (2*(1:ℕ).size)=2 := by decide
example : (2*(4:ℕ).size)=6 := by decide
example : (2*(1:ℕ).size+4)=6 := by decide
example : (2*(4:ℕ).size+4)=10 := by decide

example : q1FrequencyRitzMatrixPrefix 4 1 2=
    booleanWordAdderInput 3 (booleanWordEncode 3 1) (booleanWordEncode 3 2) := by decide
example : Function.Injective (fun k : Fin 0 × Fin 0 => q1FrequencyRitzMatrixPrefix 0 k.1 k.2) :=
  q1_frequency_ritz_matrix_prefix_injective 0

example : 128*q1RitzMeshScale 1=(32:ℝ) := by norm_num [q1RitzMeshScale]
example : 128*q1RitzMeshScale 4=(2:ℝ) := by norm_num [q1RitzMeshScale]
example : 128*q1RitzMeshScale 8=(1/2:ℝ) := by norm_num [q1RitzMeshScale]

example (N : ℕ) [NeZero N] (B d b : ℕ) (i k : Fin 2 × Fin 2) (a c : Fin N × Fin N) (h : a ≠ c) :
    ((q1GlobalFrequencyRitzFrame N B d b)ᴴ * reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b) *
      q1GlobalFrequencyRitzFrame N B d b) (i,a) (k,c)=0 := by
  rw [q1_global_frequency_ritz_corner]
  simp [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,h]

example (N B d b : ℕ) : QueryCount (reflectionCompile (q1FrequencyRitzMatrixSteps N B d b))=0 :=
  (q1_frequency_ritz_matrix_resources N B d b).2.2.2.1
