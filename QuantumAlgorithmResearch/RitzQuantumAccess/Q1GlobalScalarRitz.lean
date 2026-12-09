import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalScalarRitzData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamily
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzMatrix
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# The same physical scalar circuit realizes the complete alias Ritz family

Actual frequency bits make the raw-prefix family injective. Spectral error
is bounded by each block's vector energy, without a number-of-blocks factor.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator
  q1AngleRetainedRitzCorrectionScan q1AngleRetainedAllRitzCorrectionScan
  q1ScalarRitzThresholdProgram q1SchurInverseWordProgram q1SchurInverseWordWidth
private abbrev gmQ (N B : ℕ) := q1ScalarRitzPrecision N B
private abbrev gmW (N B : ℕ) := q1ScalarRitzScalarWidth N B
private abbrev gmM (N B : ℕ) := q1ScalarRitzPrefixWidth N B
private def gmF (N : ℕ) (j l : Fin N) : Reg (2*N.size) :=
  booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
private theorem gm_frequency_at (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (t : Fin (2*N.size)) :
    q1ScalarRitzAnglePrefix N j l B
      ⟨6*(gmW N B+1)+t.val,by have := t.isLt; change _ < 6*(gmW N B+1)+2*N.size; omega⟩ = gmF N j l t := by
  have hn : ¬6*(gmW N B+1)+t.val < 6*(gmW N B+1) := by omega
  simp only [q1ScalarRitzAnglePrefix,dif_neg hn,Nat.add_sub_cancel_left]
  rfl

theorem q1_scalar_ritz_prefix_injective (N : ℕ) [NeZero N] (B : ℕ) :
    Function.Injective (fun k : Fin N × Fin N => q1ScalarRitzAnglePrefix N k.1 k.2 B) := by
  intro k l h
  have hf : gmF N k.1 k.2=gmF N l.1 l.2 := by
    funext t
    exact (gm_frequency_at N k.1 k.2 B t).symm.trans
      ((congrFun h ⟨6*(gmW N B+1)+t.val,by have := t.isLt; change _ < 6*(gmW N B+1)+2*N.size; omega⟩).trans
        (gm_frequency_at N l.1 l.2 B t))
  have hj : booleanWordEncode N.size k.1.val=booleanWordEncode N.size l.1.val := by
    funext t
    have ht := congrFun hf ⟨t.val,by have := t.isLt; omega⟩
    simpa only [gmF,booleanWordAdderInput,dif_pos t.isLt] using ht
  have hk : booleanWordEncode N.size k.2.val=booleanWordEncode N.size l.2.val := by
    funext t
    have hn : ¬N.size+t.val < N.size := by omega
    have ht := congrFun hf ⟨N.size+t.val,by have := t.isLt; omega⟩
    simpa only [gmF,booleanWordAdderInput,dif_neg hn,Nat.add_sub_cancel_left] using ht
  have h0 := congrArg (booleanWordLSBValue N.size) hj
  have h1 := congrArg (booleanWordLSBValue N.size) hk
  rw [boolean_word_encode_exact _ _ (Nat.size_le_size (Nat.le_of_lt k.1.isLt)),
    boolean_word_encode_exact _ _ (Nat.size_le_size (Nat.le_of_lt l.1.isLt))] at h0
  rw [boolean_word_encode_exact _ _ (Nat.size_le_size (Nat.le_of_lt k.2.isLt)),
    boolean_word_encode_exact _ _ (Nat.size_le_size (Nat.le_of_lt l.2.isLt))] at h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private theorem gm_signal (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1TailMatrixSignal (gmM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b) (q1ScalarRitzAnglePrefix N j l B) i k =
      q1RoundedRitzMatrix N j l B d b i k/32 := by
  unfold q1TailMatrixSignal
  change (q1ComparisonValue (b+6) (q1ScalarRitzThresholdResult N.size (gmW N B) (gmQ N B) b d (q1ScalarRitzInput N j l B i k)) : ℂ) = _
  rw [q1_scalar_ritz_threshold_word]
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  rw [(q1_signed_threshold_mean b _ hz).1]
  simp only [q1RoundedRitzMatrix]
  push_cast
  ring

theorem q1_global_scalar_ritz_corner (N : ℕ) [NeZero N] (B d b : ℕ) :
    (q1GlobalScalarRitzFrame N B d b)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b) *
      q1GlobalScalarRitzFrame N B d b = (fun i k => q1RoundedAliasRitzMatrix N B d b i k/128) := by
  change (q1TailFamilyFrame (gmM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b)
      (fun a : Fin N × Fin N => q1ScalarRitzAnglePrefix N a.1 a.2 B))ᴴ *
    reflectionProgramMatrix (q1TailMatrixSteps (gmM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b)) *
    q1TailFamilyFrame (gmM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b)
      (fun a : Fin N × Fin N => q1ScalarRitzAnglePrefix N a.1 a.2 B) = _
  rw [q1_tail_family_corner _ _ _ _ (q1_scalar_ritz_prefix_injective N B)]
  ext ⟨i,a⟩ ⟨k,c⟩
  simp only [q1RoundedAliasRitzMatrix,Matrix.blockDiagonal_apply]
  by_cases h : a=c
  · subst c
    simp only [ite_true]
    rw [gm_signal]
    ring
  · simp [h]

private theorem gm_encoded (N : ℕ) [NeZero N] (B d b : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1GlobalScalarRitzFrame N B d b)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b)) (q1GlobalScalarRitzFrame N B d b) =
      q1RoundedAliasRitzMatrix N B d b := by
  rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_global_scalar_ritz_corner]
  ext i k
  simp
  ring

theorem q1_global_scalar_ritz_block_encoding (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1GlobalScalarRitzFrame N B d b) (q1GlobalScalarRitzFrame N B d b) 128 0 := by
  have ht := q1_tail_family_block_encoding (gmM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b)
    (fun a : Fin N × Fin N => q1ScalarRitzAnglePrefix N a.1 a.2 B) (q1_scalar_ritz_prefix_injective N B)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,le_rfl,?_⟩
  rw [gm_encoded,sub_self,norm_zero]

theorem q1_global_scalar_ritz_scaled_block_encoding (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedAliasRitzMatrix N B d b)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1GlobalScalarRitzFrame N B d b) (q1GlobalScalarRitzFrame N B d b) (128*q1RitzMeshScale N) 0 := by
  have ht := q1_global_scalar_ritz_block_encoding N B d b
  have hk := (q1_ritz_mesh_normalization N).1
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,mul_pos (by norm_num) hk,le_rfl,?_⟩
  rw [mul_comm (128:ℝ),mul_smul,gm_encoded,sub_self,norm_zero]

private theorem gm_block_diagonal_slice {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (v : Qatlib.Foundations.PureStateMath.QState (A × K)) (a : A) (k : K) :
    (Matrix.blockDiagonal B *ᵥ v) (a,k) =
      (B k *ᵥ (fun b => v (b,k))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp [ite_mul]

private theorem gm_block_diagonal_norm_le {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖Matrix.blockDiagonal B‖ ≤ C := by
  refine l2_opNorm_le_of_mulVec_le hC (Matrix.blockDiagonal B) fun v => ?_
  have hs : (∑ r, ‖(Matrix.blockDiagonal B *ᵥ v) r‖ ^ 2) ≤
      C ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hb := (l2_norm_mulVec_fromVec_le (B k) (fun a => v (a,k))).trans
      (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq] at hsq
    simpa only [gm_block_diagonal_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq, ← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hs

theorem q1_global_scalar_ritz_approximate_block_encoding (N : ℕ) [NeZero N] (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1AliasBlockCorrection N)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1GlobalScalarRitzFrame N B d b) (q1GlobalScalarRitzFrame N B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b))
 := by
  have ht := q1_global_scalar_ritz_scaled_block_encoding N B d b
  have hk := (q1_ritz_mesh_normalization N).1
  have hε : 0 ≤ 16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b := by positivity
  have he : ‖q1RoundedAliasRitzMatrix N B d b-q1AliasBlockCorrection N‖ ≤
      16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b := by
    unfold q1RoundedAliasRitzMatrix q1AliasBlockCorrection
    rw [←Matrix.blockDiagonal_sub]
    apply gm_block_diagonal_norm_le _ _ hε
    intro a
    have ha := (q1_angle_retained_pipeline N a.1 a.2 B d b (0,0) (0,0)).2.2.2.1
    exact ha
  have hdiff : ‖q1RitzMeshScale N • q1AliasBlockCorrection N-
      q1RitzMeshScale N • q1RoundedAliasRitzMatrix N B d b‖ ≤
      q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b) := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hk.le,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left he hk.le
  have hδ : 0 ≤ q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b) := by positivity
  simpa only [zero_add] using ht.perturb hδ hdiff

end QuantumAlgorithmResearch.RitzQuantumAccess
