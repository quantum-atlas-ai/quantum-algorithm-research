import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccess
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding

/-! Independent consumers of the all-positive-N original rational frequency
family. These are not literal fine-label packing, mass-bank composition or
new asymptotic resource certificates. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.AllNFrequency
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalDirectEntryProgram q1NodalDirectEntryFullProgram
  q1CosWordProgram

private theorem complete_all_sizes_type :
    ∀ (N : ℕ) [NeZero N] (p : ℕ),
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily N)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps N p))
      (q1NodalDirectFrequencyFrame N p) (q1NodalDirectFrequencyFrame N p)
      128 (1/(2:ℝ)^p) :=
  q1_nodal_direct_frequency_block_encoding_all_sizes

/-- Preserve the old public type and the same dyadic word. -/
private theorem complete_dyadic_type :
    ∀ n p : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily (2^n))
      (reflectionProgramMatrix (q1NodalDirectAccessFrequencySteps n p))
      (q1NodalDirectAccessFamilyFrame n p) (q1NodalDirectAccessFamilyFrame n p)
      128 (1/(2:ℝ)^p) :=
  q1_nodal_direct_frequency_block_encoding

example (n p : ℕ) :
    q1NodalDirectFrequencySteps (2^n) p=q1NodalDirectAccessFrequencySteps n p ∧
      q1NodalDirectFrequencyFrame (2^n) p=q1NodalDirectAccessFamilyFrame n p :=
  ⟨rfl,rfl⟩

/-- This matrix error has no factor depending on the number of frequencies. -/
example (N : ℕ) [NeZero N] (p : ℕ) :
    ‖q1NodalRationalRitzFamily N-(128:ℝ) •
      Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectFrequencyFrame N p)
        (reflectionProgramMatrix (q1NodalDirectFrequencySteps N p))
        (q1NodalDirectFrequencyFrame N p)‖≤1/(2:ℝ)^p :=
  (q1_nodal_direct_frequency_block_encoding_all_sizes N p).error_le

example (N : ℕ) [NeZero N] (p : ℕ) :
    (q1NodalDirectFrequencyFrame N p)ᴴ*q1NodalDirectFrequencyFrame N p=
      (1 : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ) :=
  (q1_nodal_direct_frequency_block_encoding_all_sizes N p).left_isometry

/-- Non-dyadic grids and precision zero use the actual existing entry program. -/
example (p : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily 3)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps 3 p))
      (q1NodalDirectFrequencyFrame 3 p) (q1NodalDirectFrequencyFrame 3 p)
      128 (1/(2:ℝ)^p) :=
  q1_nodal_direct_frequency_block_encoding_all_sizes 3 p

example :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily 5)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps 5 0))
      (q1NodalDirectFrequencyFrame 5 0) (q1NodalDirectFrequencyFrame 5 0)
      128 1 := by
  simpa only [pow_zero,div_one] using
    q1_nodal_direct_frequency_block_encoding_all_sizes 5 0

example (p : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily 5)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps 5 p))
      (q1NodalDirectFrequencyFrame 5 p) (q1NodalDirectFrequencyFrame 5 p)
      128 (1/(2:ℝ)^p) :=
  q1_nodal_direct_frequency_block_encoding_all_sizes 5 p

private theorem zero_block_one (k : Fin 1 × Fin 1) :
    q1NodalRationalRitzBlock 1 k=q1NodalRitzZeroBlock2D := by
  have hk : k=(0,0) := Subsingleton.elim _ _
  rw [hk]
  simp [q1NodalRationalRitzBlock]

/-- At N=1 the emitted word still accesses the full four-alias zero-coarse
block, whose three nonconstant details must not be discarded. -/
example (p : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding
      (Matrix.blockDiagonal (fun _ : Fin 1 × Fin 1 => q1NodalRitzZeroBlock2D))
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps 1 p))
      (q1NodalDirectFrequencyFrame 1 p) (q1NodalDirectFrequencyFrame 1 p)
      128 (1/(2:ℝ)^p) := by
  have hz : q1NodalRationalRitzBlock 1=
      (fun _ : Fin 1 × Fin 1 => q1NodalRitzZeroBlock2D) := funext zero_block_one
  simpa only [q1NodalRationalRitzFamily,hz] using
    q1_nodal_direct_frequency_block_encoding_all_sizes 1 p

example :
    q1NodalRationalRitzFamily 1 ((0,0),(0,0)) ((0,0),(0,0))=0 ∧
    q1NodalRationalRitzFamily 1 ((0,1),(0,0)) ((0,1),(0,0))=(1/4:ℂ) ∧
    q1NodalRationalRitzFamily 1 ((1,0),(0,0)) ((1,0),(0,0))=(1/4:ℂ) ∧
    q1NodalRationalRitzFamily 1 ((1,1),(0,0)) ((1,1),(0,0))=(3/8:ℂ) := by
  norm_num [q1NodalRationalRitzFamily,q1NodalRationalRitzBlock,
    q1NodalRitzZeroBlock2D,Matrix.blockDiagonal_apply]

/-- Off-frequency corners vanish exactly in the actual word, independently
of entry-approximation error or the size of the frequency set. -/
example (p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectFrequencyFrame 3 p)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps 3 p))
      (q1NodalDirectFrequencyFrame 3 p)
      ((0,0),(0,1)) ((1,0),(1,0))=0 := by
  have hc := q1_tail_family_corner (A := Fin 3 × Fin 3)
    (2*(3:ℕ).size) (q1NodalDirectEntryThresholdBits p) (q1NodalDirectEntryProgram 3 p)
    (fun k : Fin 3 × Fin 3 => q1FrequencyRitzMatrixPrefix 3 k.1 k.2)
    (q1_frequency_ritz_matrix_prefix_injective 3)
  have he := congrArg (fun A : Matrix (Q1AliasCoords 3) (Q1AliasCoords 3) ℂ =>
    A ((0,0),(0,1)) ((1,0),(1,0))) hc
  simpa [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1NodalDirectFrequencyFrame,q1NodalDirectFrequencySteps,
    Matrix.blockDiagonal_apply] using he

#print axioms q1_nodal_direct_frequency_block_encoding_all_sizes
#print axioms q1_nodal_direct_frequency_block_encoding
#print axioms q1_nodal_direct_entry_signal_error
#print axioms q1_tail_family_corner
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.AllNFrequency
