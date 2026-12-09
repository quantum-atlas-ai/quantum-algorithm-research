import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalScalarRitz
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

example {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) (hs : Function.Injective s) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TailFamilyFrame M m p s) :=
  q1_tail_family_isometry M m p s hs

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_tail_family_isometry

example {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) (hs : Function.Injective s) :
    (q1TailFamilyFrame M m p s)ᴴ * reflectionProgramMatrix (q1TailMatrixSteps M m p) *
      q1TailFamilyFrame M m p s =
      (fun i k => (Matrix.blockDiagonal fun a => q1TailMatrixSignal M m p (s a)) i k/4) :=
  q1_tail_family_corner M m p s hs

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_tail_family_corner

example {A : Type*} [Fintype A] [DecidableEq A]
    (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : A → Reg M) (hs : Function.Injective s) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (Matrix.blockDiagonal fun a => q1TailMatrixSignal M m p (s a))
      (reflectionProgramMatrix (q1TailMatrixSteps M m p))
      (q1TailFamilyFrame M m p s) (q1TailFamilyFrame M m p s) 4 0 :=
  q1_tail_family_block_encoding M m p s hs

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_tail_family_block_encoding

example (N : ℕ) [NeZero N] (B : ℕ) :
    Function.Injective (fun k : Fin N × Fin N => q1ScalarRitzAnglePrefix N k.1 k.2 B) :=
  q1_scalar_ritz_prefix_injective N B

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_scalar_ritz_prefix_injective

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    (q1GlobalScalarRitzFrame N B d b)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b) *
      q1GlobalScalarRitzFrame N B d b = (fun i k => q1RoundedAliasRitzMatrix N B d b i k/128) :=
  q1_global_scalar_ritz_corner N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_scalar_ritz_corner

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1GlobalScalarRitzFrame N B d b) (q1GlobalScalarRitzFrame N B d b) 128 0 :=
  q1_global_scalar_ritz_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_scalar_ritz_block_encoding

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1GlobalScalarRitzFrame N B d b) (q1GlobalScalarRitzFrame N B d b) (128*q1RitzMeshScale N) 0 :=
  q1_global_scalar_ritz_scaled_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_scalar_ritz_scaled_block_encoding

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1AliasBlockCorrection N)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1GlobalScalarRitzFrame N B d b) (q1GlobalScalarRitzFrame N B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) :=
  q1_global_scalar_ritz_approximate_block_encoding N B d b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_global_scalar_ritz_approximate_block_encoding

-- Empty and singleton prefix families use exactly the same actual program.
example (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Fin 0 → Reg M) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TailFamilyFrame M m p s) :=
  q1_tail_family_isometry M m p s (by intro a; exact Fin.elim0 a)

example (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (Matrix.blockDiagonal fun _ : Fin 1 => q1TailMatrixSignal M m p s)
      (reflectionProgramMatrix (q1TailMatrixSteps M m p))
      (q1TailFamilyFrame M m p (fun _ : Fin 1 => s)) (q1TailFamilyFrame M m p (fun _ : Fin 1 => s)) 4 0 :=
  q1_tail_family_block_encoding M m p _ (by intro a b _; exact Subsingleton.elim a b)

private def familyBit (k : Fin 2) : Reg 1 := fun _ => decide (k=1)
private theorem familyBit_inj : Function.Injective familyBit := by
  intro a b h
  have hb := congrFun h 0
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

example (m : ℕ) (p : BooleanDAGWord 5 m) (i k : Fin 2 × Fin 2) :
    ((q1TailFamilyFrame 1 m p familyBit)ᴴ * reflectionProgramMatrix (q1TailMatrixSteps 1 m p) *
      q1TailFamilyFrame 1 m p familyBit) (i,0) (k,1) = 0 := by
  rw [q1_tail_family_corner 1 m p familyBit familyBit_inj]
  simp [Matrix.blockDiagonal_apply]

-- The same one-unitary frame includes all frequencies and has zero cross-label entries.
example (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1GlobalScalarRitzFrame N B d b) :=
  (q1_global_scalar_ritz_block_encoding N B d b).left_isometry

example (N : ℕ) [NeZero N] (B d b : ℕ) (i k : Fin 2 × Fin 2)
    (a c : Fin N × Fin N) (hac : a ≠ c) :
    ((q1GlobalScalarRitzFrame N B d b)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b) *
      q1GlobalScalarRitzFrame N B d b) (i,a) (k,c) = 0 := by
  rw [q1_global_scalar_ritz_corner]
  simp [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,hac]

example : ((q1GlobalScalarRitzFrame 4 0 1 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 4 0 1 6) *
    q1GlobalScalarRitzFrame 4 0 1 6) ((0,1),(0,2)) ((1,0),(2,0)) = 0 := by
  rw [q1_global_scalar_ritz_corner]
  simp [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply]

example : ((q1GlobalScalarRitzFrame 4 0 1 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 4 0 1 6) *
    q1GlobalScalarRitzFrame 4 0 1 6) ((1,1),(2,0)) ((0,1),(0,2)) = 0 := by
  rw [q1_global_scalar_ritz_corner]
  simp [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((0,0),(0,0)) ((0,0),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((0,0),(0,0)) ((0,1),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((0,0),(0,0)) ((1,0),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((0,0),(0,0)) ((1,1),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,0) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((0,1),(0,0)) ((0,0),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((0,1),(0,0)) ((0,1),(0,0)) = (5:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (0,1) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((0,1),(0,0)) ((1,0),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((0,1),(0,0)) ((1,1),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (0,1) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((1,0),(0,0)) ((0,0),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((1,0),(0,0)) ((0,1),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((1,0),(0,0)) ((1,0),(0,0)) = (5:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,0) = 5 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((1,0),(0,0)) ((1,1),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,0) (1,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((1,1),(0,0)) ((0,0),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((1,1),(0,0)) ((0,1),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (0,1) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((1,1),(0,0)) ((1,0),(0,0)) = (0:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,0) = 0 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : ((q1GlobalScalarRitzFrame 1 0 0 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6) *
    q1GlobalScalarRitzFrame 1 0 0 6) ((1,1),(0,0)) ((1,1),(0,0)) = (2:ℂ)/(128*2^6) := by
  rw [q1_global_scalar_ritz_corner]
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply,ite_true]
  have hv : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 6).entries (1,1) (1,1) = 2 := by decide
  norm_num [q1RoundedRitzMatrix,hv]

example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale 1 • q1AliasBlockCorrection 1)
    (reflectionProgramMatrix (q1ScalarRitzMatrixSteps 1 0 0 6))
    (q1GlobalScalarRitzFrame 1 0 0 6) (q1GlobalScalarRitzFrame 1 0 0 6) 32
    (q1RitzMeshScale 1*(16/(2:ℝ)^0+15/(2:ℝ)^0+4/(2:ℝ)^6)) := by
  have h := q1_global_scalar_ritz_approximate_block_encoding 1 0 0 6
  have hk : 128*q1RitzMeshScale 1 = 32 := by norm_num [q1RitzMeshScale]
  simpa only [hk] using h

example : 128*q1RitzMeshScale 4 = 2 := by norm_num [q1RitzMeshScale]
example : 128*q1RitzMeshScale 8 = (1/2:ℝ) := by norm_num [q1RitzMeshScale]

-- No family-controlled gates or extra wires: resources remain those of the exact G76 list.
example (N B d b : ℕ) :
    (q1ScalarRitzMatrixSteps N B d b).length ≤ 60*q1ScalarRitzMatrixNodeBound N B d b+
      16*(b+6)^2+30*(b+6)+11 := (q1_scalar_ritz_matrix_resources N B d b).2.2.1
example : QueryCount (reflectionCompile (q1ScalarRitzMatrixSteps 4 0 1 6))=0 :=
  (q1_scalar_ritz_matrix_resources 4 0 1 6).2.2.2.1
example : QueryCount (reflectionCompile (q1ScalarRitzMatrixSteps 0 0 0 0))=0 :=
  (q1_scalar_ritz_matrix_resources 0 0 0 0).2.2.2.1
example : q1ScalarRitzPrefixWidth 1 0+4=90 ∧ q1ScalarRitzPrefixWidth 4 0+4=118 := by decide

-- Same-frequency entries retain the alias-first coordinate order in both directions.
example : ((q1GlobalScalarRitzFrame 4 0 1 0)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 4 0 1 0) *
    q1GlobalScalarRitzFrame 4 0 1 0) ((0,1),(0,2)) ((1,0),(0,2)) =
    q1RoundedRitzMatrix 4 0 2 0 1 0 (0,1) (1,0)/128 := by
  rw [q1_global_scalar_ritz_corner]
  rfl
example : ((q1GlobalScalarRitzFrame 4 0 1 6)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps 4 0 1 6) *
    q1GlobalScalarRitzFrame 4 0 1 6) ((1,1),(2,0)) ((0,1),(2,0)) =
    q1RoundedRitzMatrix 4 2 0 0 1 6 (1,1) (0,1)/128 := by
  rw [q1_global_scalar_ritz_corner]
  rfl

example : q1ScalarRitzAnglePrefix 4 0 2 0 ≠ q1ScalarRitzAnglePrefix 4 2 0 0 := by
  intro h
  have he := @q1_scalar_ritz_prefix_injective 4 _ 0 ((0,2) : Fin 4 × Fin 4) (2,0) h
  have hn : ((0,2):Fin 4 × Fin 4) ≠ (2,0) := by decide
  exact hn he
