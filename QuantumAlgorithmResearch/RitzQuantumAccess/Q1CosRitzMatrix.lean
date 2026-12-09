import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosRitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosRitzThreshold
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrix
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

/-! The graph consuming two cosine words realizes the original Ritz block with paid gates. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0
  q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram q1SchurInverseWordProgram q1SchurInverseWordWidth
  q1AngleRetainedRitzCorrectionScan q1AngleRetainedAllRitzCorrectionScan

private abbrev cmQ (N B : ℕ) := q1ScalarRitzPrecision N B
private abbrev cmW (N B : ℕ) := q1CosRitzCosWidth N B
private abbrev cmM (N B : ℕ) := q1CosRitzPrefixWidth N B
private theorem cm_signal (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1TailMatrixSignal (cmM N B) (b+6) (q1CosRitzProgram N B d b) (q1CosRitzPrefix N j l B) i k =
      q1RoundedRitzMatrix N j l B d b i k/32 := by
  unfold q1TailMatrixSignal
  change (q1ComparisonValue (b+6) (q1CosScalarThresholdResult N.size (cmW N B) (cmQ N B) b d (q1CosRitzInput N j l B i k)) : ℂ) = _
  rw [q1_cos_ritz_threshold_word]
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  rw [(q1_signed_threshold_mean b _ hz).1]
  simp only [q1RoundedRitzMatrix]
  push_cast
  ring

theorem q1_cos_ritz_matrix_corner (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1CosRitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b) *
      q1CosRitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) := by
  change (q1TailMatrixFrame (cmM N B) (b+6) (q1CosRitzProgram N B d b) (q1CosRitzPrefix N j l B))ᴴ *
    reflectionProgramMatrix (q1TailMatrixSteps (cmM N B) (b+6) (q1CosRitzProgram N B d b)) *
    q1TailMatrixFrame (cmM N B) (b+6) (q1CosRitzProgram N B d b) (q1CosRitzPrefix N j l B) = _
  rw [q1_tail_matrix_corner]
  ext i k
  change q1TailMatrixSignal (cmM N B) (b+6) (q1CosRitzProgram N B d b) (q1CosRitzPrefix N j l B) i k/4 = _
  rw [cm_signal]
  ring

private theorem cm_encoded (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1CosRitzMatrixFrame N j l B d b)
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b)) (q1CosRitzMatrixFrame N j l B d b) =
      q1RoundedRitzMatrix N j l B d b := by
  rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_cos_ritz_matrix_corner]
  ext i k
  simp
  ring

theorem q1_cos_ritz_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1CosRitzMatrixFrame N j l B d b) (q1CosRitzMatrixFrame N j l B d b) 128 0 := by
  have ht := q1_tail_matrix_block_encoding (cmM N B) (b+6) (q1CosRitzProgram N B d b) (q1CosRitzPrefix N j l B)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,le_rfl,?_⟩
  rw [cm_encoded,sub_self,norm_zero]

theorem q1_cos_ritz_scaled_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1CosRitzMatrixFrame N j l B d b) (q1CosRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N) 0 := by
  have ht := q1_cos_ritz_matrix_block_encoding N j l B d b
  have hk := (q1_ritz_mesh_normalization N).1
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,mul_pos (by norm_num) hk,le_rfl,?_⟩
  rw [mul_comm (128:ℝ),mul_smul,cm_encoded,sub_self,norm_zero]

theorem q1_cos_ritz_approximate_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1CosRitzMatrixSteps N B d b))
      (q1CosRitzMatrixFrame N j l B d b) (q1CosRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) := by
  have ht := q1_cos_ritz_scaled_matrix_block_encoding N j l B d b
  have hk := (q1_ritz_mesh_normalization N).1
  have he := (q1_angle_retained_pipeline N j l B d b (0,0) (0,0)).2.2.2.1
  change ‖q1RoundedRitzMatrix N j l B d b-q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)‖ ≤ _ at he
  have hdiff : ‖q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)-
      q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b‖ ≤
      q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b) := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hk.le,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left he hk.le
  have hδ : 0 ≤ q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b) := by positivity
  simpa only [zero_add] using ht.perturb hδ hdiff

theorem q1_cos_ritz_matrix_resources (N B d b : ℕ) :
    let w := q1CosRitzCosWidth N B
    let C := q1CosRitzMatrixNodeBound N B d b
    let p := q1CosRitzProgram N B d b
    let gs := q1CosRitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=2*(booleanDAGSteps p.graph p.output).length+16*(b+6)^2+28*(b+6)+11 ∧
      gs.length ≤ 60*C+16*(b+6)^2+30*(b+6)+11 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 2*(w+1)+2*N.size+4+C+4*(b+6)+1 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ
 := by
  let w := cmW N B
  let C := q1CosRitzMatrixNodeBound N B d b
  let p := q1CosRitzProgram N B d b
  have ht := q1_tail_matrix_resources (cmM N B) (b+6) p
  have hn := (q1_cos_scalar_threshold_resources N.size w (cmQ N B) b d).1
  change p.nodes ≤ C at hn
  refine ⟨ht.1,ht.2.2.1,?_,ht.2.2.2.2.1,ht.2.2.2.2.2.1,?_,ht.2.2.2.2.2.2.2⟩
  · have hf := ht.2.2.2.1
    change (q1CosRitzMatrixSteps N B d b).length ≤ 60*p.nodes+16*(b+6)^2+30*(b+6)+11 at hf
    exact hf.trans (by omega)
  · have hs := ht.2.2.2.2.2.2.1
    change q1ComputedMeanWires p=cmM N B+4+p.nodes+4*(b+6)+1 at hs
    change q1ComputedMeanWires p ≤ 2*(w+1)+2*N.size+4+C+4*(b+6)+1
    rw [hs]
    change 2*(w+1)+2*N.size+4+p.nodes+4*(b+6)+1 ≤ _
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
