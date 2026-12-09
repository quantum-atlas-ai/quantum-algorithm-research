import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzThreshold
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

/-! The same frequency-only producer gives the original Ritz block and all costs. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1FrequencyRitzMatrixProgram q1FrequencyRitzThresholdProgram
  q1AngleRetainedRitzCorrectionScan q1AngleRetainedAllRitzCorrectionScan
private abbrev fmM (N : ℕ) := 2*N.size
private theorem fm_signal (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1TailMatrixSignal (fmM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b) (q1FrequencyRitzMatrixPrefix N j l) i k=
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
theorem q1_frequency_ritz_matrix_corner (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1FrequencyRitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b) *
      q1FrequencyRitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) := by
  change (q1TailMatrixFrame (fmM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b) (q1FrequencyRitzMatrixPrefix N j l))ᴴ *
    reflectionProgramMatrix (q1TailMatrixSteps (fmM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b)) *
    q1TailMatrixFrame (fmM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b) (q1FrequencyRitzMatrixPrefix N j l) = _
  rw [q1_tail_matrix_corner]
  ext i k
  change q1TailMatrixSignal (fmM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b) (q1FrequencyRitzMatrixPrefix N j l) i k/4 = _
  rw [fm_signal]
  ring

private theorem fm_encoded (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1FrequencyRitzMatrixFrame N j l B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b)) (q1FrequencyRitzMatrixFrame N j l B d b) =
      q1RoundedRitzMatrix N j l B d b := by
  rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_frequency_ritz_matrix_corner]
  ext i k
  simp
  ring

theorem q1_frequency_ritz_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1FrequencyRitzMatrixFrame N j l B d b) (q1FrequencyRitzMatrixFrame N j l B d b) 128 0 := by
  have ht := q1_tail_matrix_block_encoding (fmM N) (b+6) (q1FrequencyRitzMatrixProgram N B d b) (q1FrequencyRitzMatrixPrefix N j l)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,le_rfl,?_⟩
  rw [fm_encoded,sub_self,norm_zero]

theorem q1_frequency_ritz_scaled_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1FrequencyRitzMatrixFrame N j l B d b) (q1FrequencyRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N) 0 := by
  have ht := q1_frequency_ritz_matrix_block_encoding N j l B d b
  have hk := (q1_ritz_mesh_normalization N).1
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,mul_pos (by norm_num) hk,le_rfl,?_⟩
  rw [mul_comm (128:ℝ),mul_smul,fm_encoded,sub_self,norm_zero]

theorem q1_frequency_ritz_approximate_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1FrequencyRitzMatrixSteps N B d b))
      (q1FrequencyRitzMatrixFrame N j l B d b) (q1FrequencyRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) := by
  have ht := q1_frequency_ritz_scaled_matrix_block_encoding N j l B d b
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

theorem q1_frequency_ritz_matrix_resources (N B d b : ℕ) :
    let C := q1FrequencyRitzMatrixNodeBound N B d b
    let p := q1FrequencyRitzMatrixProgram N B d b
    let gs := q1FrequencyRitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=2*(booleanDAGSteps p.graph p.output).length+16*(b+6)^2+28*(b+6)+11 ∧
      gs.length ≤ 60*C+16*(b+6)^2+30*(b+6)+11 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 2*N.size+4+C+4*(b+6)+1 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ := by
  let C := q1FrequencyRitzMatrixNodeBound N B d b
  let p := q1FrequencyRitzMatrixProgram N B d b
  have ht := q1_tail_matrix_resources (2*N.size) (b+6) p
  have hn : p.nodes ≤ C := by
    dsimp only [p,C]
    unfold q1FrequencyRitzMatrixProgram q1FrequencyRitzMatrixNodeBound
    exact (q1_frequency_ritz_threshold_resources N N.size (q1ScalarRitzPrecision N B) b d).1
  refine ⟨ht.1,ht.2.2.1,?_,ht.2.2.2.2.1,ht.2.2.2.2.2.1,?_,ht.2.2.2.2.2.2.2⟩
  · have hf := ht.2.2.2.1
    change (q1FrequencyRitzMatrixSteps N B d b).length ≤ 60*p.nodes+16*(b+6)^2+30*(b+6)+11 at hf
    exact hf.trans (by omega)
  · have hs : q1ComputedMeanWires p=2*N.size+4+p.nodes+4*(b+6)+1 := ht.2.2.2.2.2.2.1
    rw [hs]
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
