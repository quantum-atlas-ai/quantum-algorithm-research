import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalFrequencyRitzData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalScalarRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamily
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-! One frequency-only circuit gives the whole Ritz family with its original spectral error. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1FrequencyRitzMatrixProgram q1FrequencyRitzThresholdProgram
  q1AngleRetainedRitzCorrectionScan q1AngleRetainedAllRitzCorrectionScan
private abbrev fgM (N : ℕ) := 2*N.size
private def fgF (N : ℕ) (j l : Fin N) : Reg (2*N.size) :=
  booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)

theorem q1_frequency_ritz_matrix_prefix_injective (N : ℕ) :
    Function.Injective (fun k : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N k.1 k.2) := by
  intro k l h
  have hf : fgF N k.1 k.2=fgF N l.1 l.2 := h
  have hj : booleanWordEncode N.size k.1.val=booleanWordEncode N.size l.1.val := by
    funext t
    have ht := congrFun hf ⟨t.val,by have := t.isLt; omega⟩
    simpa only [fgF,booleanWordAdderInput,dif_pos t.isLt] using ht
  have hk : booleanWordEncode N.size k.2.val=booleanWordEncode N.size l.2.val := by
    funext t
    have hn : ¬N.size+t.val < N.size := by omega
    have ht := congrFun hf ⟨N.size+t.val,by have := t.isLt; omega⟩
    simpa only [fgF,booleanWordAdderInput,dif_neg hn,Nat.add_sub_cancel_left] using ht
  have h0 := congrArg (booleanWordLSBValue N.size) hj
  have h1 := congrArg (booleanWordLSBValue N.size) hk
  rw [boolean_word_encode_exact _ _ (Nat.size_le_size (Nat.le_of_lt k.1.isLt)),
    boolean_word_encode_exact _ _ (Nat.size_le_size (Nat.le_of_lt l.1.isLt))] at h0
  rw [boolean_word_encode_exact _ _ (Nat.size_le_size (Nat.le_of_lt k.2.isLt)),
    boolean_word_encode_exact _ _ (Nat.size_le_size (Nat.le_of_lt l.2.isLt))] at h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private theorem fg_signal (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1TailMatrixSignal (fgM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b) (q1FrequencyRitzMatrixPrefix N j l) i k=
      q1RoundedRitzMatrix N j l B d b i k/32 := by
  unfold q1TailMatrixSignal q1FrequencyRitzMatrixProgram
  change (q1ComparisonValue (b+6) (q1FrequencyRitzThresholdResult N N.size (q1ScalarRitzPrecision N B) b d
    (q1FrequencyRitzInput N j l i k)) : ℂ)=_
  rw [q1_frequency_ritz_threshold_word]
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  rw [(q1_signed_threshold_mean b _ hz).1]
  simp only [q1RoundedRitzMatrix]
  push_cast
  ring
theorem q1_global_frequency_ritz_corner (N : ℕ) [NeZero N] (B d b : ℕ) :
    (q1GlobalFrequencyRitzFrame N B d b)ᴴ * reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b) *
      q1GlobalFrequencyRitzFrame N B d b = (fun i k => q1RoundedAliasRitzMatrix N B d b i k/128) := by
  change (q1TailFamilyFrame (fgM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b)
      (fun a : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N a.1 a.2))ᴴ *
    reflectionProgramMatrix (q1TailMatrixSteps (fgM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b)) *
    q1TailFamilyFrame (fgM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b)
      (fun a : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N a.1 a.2) = _
  rw [q1_tail_family_corner _ _ _ _ (q1_frequency_ritz_matrix_prefix_injective N)]
  ext ⟨i,a⟩ ⟨k,c⟩
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply]
  by_cases h : a=c
  · subst c
    simp only [ite_true]
    rw [fg_signal]
    ring
  · simp [h]

private theorem fg_encoded (N : ℕ) [NeZero N] (B d b : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1GlobalFrequencyRitzFrame N B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b)) (q1GlobalFrequencyRitzFrame N B d b) =
      q1RoundedAliasRitzMatrix N B d b := by
  rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_global_frequency_ritz_corner]
  ext i k
  simp
  ring

theorem q1_global_frequency_ritz_block_encoding (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1GlobalFrequencyRitzFrame N B d b) (q1GlobalFrequencyRitzFrame N B d b) 128 0 := by
  have ht := q1_tail_family_block_encoding (fgM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b)
    (fun a : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N a.1 a.2) (q1_frequency_ritz_matrix_prefix_injective N)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,le_rfl,?_⟩
  rw [fg_encoded,sub_self,norm_zero]

theorem q1_global_frequency_ritz_scaled_block_encoding (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1GlobalFrequencyRitzFrame N B d b) (q1GlobalFrequencyRitzFrame N B d b) (128*q1RitzMeshScale N) 0 := by
  have ht := q1_global_frequency_ritz_block_encoding N B d b
  have hk := (q1_ritz_mesh_normalization N).1
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,mul_pos (by norm_num) hk,le_rfl,?_⟩
  rw [mul_comm (128:ℝ),mul_smul,fg_encoded,sub_self,norm_zero]

theorem q1_global_frequency_ritz_approximate_block_encoding (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1AliasBlockCorrection N)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1GlobalFrequencyRitzFrame N B d b) (q1GlobalFrequencyRitzFrame N B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) := by
  have ht := q1_global_frequency_ritz_scaled_block_encoding N B d b
  have ho := q1_global_scalar_ritz_approximate_block_encoding N B d b
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,ht.normalization_pos,ho.error_nonneg,?_⟩
  have hc : Qatlib.Concepts.Execution.WorkspaceCP.compress (q1GlobalFrequencyRitzFrame N B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b)) (q1GlobalFrequencyRitzFrame N B d b) =
      Qatlib.Concepts.Execution.WorkspaceCP.compress (q1GlobalScalarRitzFrame N B d b)
        (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b)) (q1GlobalScalarRitzFrame N B d b) := by
    rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_global_frequency_ritz_corner,q1_global_scalar_ritz_corner]
  rw [hc]
  exact ho.error_le

end QuantumAlgorithmResearch.RitzQuantumAccess
