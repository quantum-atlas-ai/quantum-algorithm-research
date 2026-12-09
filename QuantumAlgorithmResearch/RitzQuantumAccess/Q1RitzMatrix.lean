import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RetainedRitzPipeline
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-!
# The actual supplied-table Ritz block with mesh normalization and norm error

The same concrete gate list realizes every entry. Its original coefficient
and frequency inputs remain an explicit supplied boundary of the frame.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] booleanTableThresholdProgram q1AngleRetainedAllRitzCorrectionScan

private def rmA (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) :=
  let w := q1AngleFormingWidth N B d
  let L := q1AngleRitzLiftScan N j l B
  let P := q1AnglePipelineInverseScan N j l B d
  q1FormingTableInput w L.denominator L.entries P.entries
private def rmF (N : ℕ) (j l : Fin N) :=
  booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)

private theorem rm_signal (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1TableEntrySignal N.size (q1AngleFormingWidth N B d) b d (rmA N j l B d) (rmF N j l) i k =
      q1RoundedRitzMatrix N j l B d b i k/32 := by
  have hr := q1_all_table_computed_mean N j l B d b i k
  dsimp only at hr
  rw [q1_computed_mean_corner,Matrix.diagonal_apply,if_pos rfl] at hr
  change q1TableEntrySignal N.size (q1AngleFormingWidth N B d) b d (rmA N j l B d) (rmF N j l) i k =
    ((((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) at hr
  rw [hr]
  simp only [q1RoundedRitzMatrix]
  push_cast
  ring

theorem q1_ritz_matrix_corner (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1RitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1RitzMatrixSteps N B d b) *
      q1RitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) := by
  change (q1TableMatrixFrame N.size (q1AngleFormingWidth N B d) b d (rmA N j l B d) (rmF N j l))ᴴ *
    reflectionProgramMatrix (q1TableMatrixSteps N.size (q1AngleFormingWidth N B d) b d) *
    q1TableMatrixFrame N.size (q1AngleFormingWidth N B d) b d (rmA N j l B d) (rmF N j l) = _
  rw [q1_table_matrix_corner]
  ext i k
  change q1TableEntrySignal N.size (q1AngleFormingWidth N B d) b d (rmA N j l B d) (rmF N j l) i k/4 = _
  rw [rm_signal]
  ring

private theorem rm_encoded (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1RitzMatrixFrame N j l B d b)
      (reflectionProgramMatrix (q1RitzMatrixSteps N B d b)) (q1RitzMatrixFrame N j l B d b) =
      q1RoundedRitzMatrix N j l B d b := by
  rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_ritz_matrix_corner]
  ext i k
  simp
  ring

theorem q1_ritz_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1RitzMatrixSteps N B d b))
      (q1RitzMatrixFrame N j l B d b) (q1RitzMatrixFrame N j l B d b) 128 0 := by
  have ht := q1_table_matrix_block_encoding N.size (q1AngleFormingWidth N B d) b d
    (rmA N j l B d) (rmF N j l)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,le_rfl,?_⟩
  rw [rm_encoded,sub_self,norm_zero]

theorem q1_ritz_mesh_normalization (N : ℕ) [NeZero N] :
    0 < q1RitzMeshScale N ∧ 128*q1RitzMeshScale N = 32/(N:ℝ)^2 := by
  have hN : (0:ℝ) < N := by exact_mod_cast (NeZero.pos N)
  unfold q1RitzMeshScale
  push_cast
  refine ⟨by positivity,?_⟩
  field_simp
  ring

theorem q1_ritz_scaled_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1RitzMatrixSteps N B d b))
      (q1RitzMatrixFrame N j l B d b) (q1RitzMatrixFrame N j l B d b)
      (128*q1RitzMeshScale N) 0 := by
  have ht := q1_ritz_matrix_block_encoding N j l B d b
  have hk := (q1_ritz_mesh_normalization N).1
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,mul_pos (by norm_num) hk,le_rfl,?_⟩
  rw [mul_comm (128:ℝ),mul_smul,rm_encoded,sub_self,norm_zero]

theorem q1_ritz_approximate_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding
      (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1RitzMatrixSteps N B d b))
      (q1RitzMatrixFrame N j l B d b) (q1RitzMatrixFrame N j l B d b)
      (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) := by
  have ht := q1_ritz_scaled_matrix_block_encoding N j l B d b
  have hk := (q1_ritz_mesh_normalization N).1
  have he := (q1_angle_retained_pipeline N j l B d b (0,0) (0,0)).2.2.2.1
  change ‖q1RoundedRitzMatrix N j l B d b -
    q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)‖ ≤ _ at he
  have hdiff : ‖q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l) -
      q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b‖ ≤
      q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b) := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hk.le,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left he hk.le
  have hδ : 0 ≤ q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b) := by positivity
  simpa only [zero_add] using ht.perturb hδ hdiff

theorem q1_ritz_matrix_resources (N B d b : ℕ) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanTableThresholdProgram N.size w b d
    let gs := q1RitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=(q1ComputedMeanSteps p).length+10 ∧
      gs.length ≤ 2400*V^2+4080*V+14520*w^2+57240*w+360*N.size+16*(b+6)^2+30*b+48371 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1RitzMatrixWires N B d b ≤ 40*V^2+68*V+242*w^2+976*w+8*N.size+4*b+854 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1RitzMatrixWires N B d b)) ℂ := q1_table_matrix_resources N.size (q1AngleFormingWidth N B d) b d

end QuantumAlgorithmResearch.RitzQuantumAccess
