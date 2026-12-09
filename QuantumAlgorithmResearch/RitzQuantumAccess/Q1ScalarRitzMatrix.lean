import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-!
# Six original scalar words realize the retained Ritz matrix

The same graph produces W/L/K internally. The original scalar and frequency
input preparation remains a separate boundary obligation.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator
  q1AnglePipelineInverseScan q1AngleRetainedRitzCorrectionScan q1AngleRetainedAllRitzCorrectionScan
  q1IntegerRitzLiftScan q1IntegerRitzCorrectionScan q1IntegerSchurMatrixScan q1IntegerSchurInverseScan
  q1ScalarRitzThresholdProgram q1SchurInverseWordProgram q1SchurInverseWordWidth

private abbrev smQ (N B : ℕ) := q1ScalarRitzPrecision N B
private abbrev smW (N B : ℕ) := q1ScalarRitzScalarWidth N B
private abbrev smL (N B d : ℕ) := q1ScalarRitzLiftWidth (smW N B) (smQ N B) d
private abbrev smV (N B d : ℕ) := q1ScalarRitzWordWidth (smW N B) (smQ N B) d
private abbrev smM (N B : ℕ) := q1ScalarRitzPrefixWidth N B
private def smZ (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Fin 6 → ℤ :=
  let q := smQ N B
  ![q1AngleTNumerator N j q q q q,q1AngleTNumerator N l q q q q,
    q1AngleRNumerator N j q q q q q,q1AngleRNumerator N l q q q q q,
    q1AngleSNumerator N j q q q q,q1AngleSNumerator N l q q q q]
private def smF (N : ℕ) (j l : Fin N) : Reg (2*N.size) :=
  booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
private def smDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))
private abbrev smY (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :=
  q1ScalarRitzIntermediateInput N.size (smW N B) (smQ N B) d (q1ScalarRitzInput N j l B i k)
private abbrev smA (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :=
  q1LiftProducedTable N.size (smL N B d) (smQ N B) d (smY N j l B d i k)

private theorem sm_small_word (q : ℕ) (x : ℤ)
    (hx : -(12:ℝ) ≤ (x:ℝ)/(2:ℝ)^q ∧ (x:ℝ)/(2:ℝ)^q ≤ 12) : x.natAbs.size ≤ q+4 := by
  have hp : (0:ℝ)<(2:ℝ)^q := by positivity
  have hlo : -(12:ℤ)*(2:ℤ)^q ≤ x := by exact_mod_cast (le_div_iff₀ hp).mp hx.1
  have hhi : x ≤ 12*(2:ℤ)^q := by exact_mod_cast (div_le_iff₀ hp).mp hx.2
  have ha : |x| ≤ 12*(2:ℤ)^q := abs_le.mpr ⟨by simpa only [neg_mul] using hlo,hhi⟩
  have hQ : (0:ℤ)<(2:ℤ)^q := by positivity
  have he : (2:ℤ)^(q+4)=16*(2:ℤ)^q := by rw [pow_add]; norm_num; ring
  have ht : |x| < (2:ℤ)^(q+4) := by rw [he]; linarith
  rw [←Int.natCast_natAbs] at ht
  apply Nat.size_le.mpr
  exact_mod_cast ht
private theorem sm_t_word (N : ℕ) [NeZero N] (j : Fin N) (q : ℕ) :
    (q1AngleTNumerator N j q q q q).natAbs.size ≤ q+4 := by
  apply sm_small_word
  have h := q1_angle_t_bounds N j q q q q
  constructor <;> linarith [h.1,h.2]
private theorem sm_r_word (N : ℕ) [NeZero N] (j : Fin N) (q : ℕ) :
    (q1AngleRNumerator N j q q q q q).natAbs.size ≤ q+4 := by
  apply sm_small_word
  have h := q1_angle_r_bounds N j q q q q q
  constructor <;> linarith [h.1,h.2]
private theorem sm_s_word (N : ℕ) [NeZero N] (j : Fin N) (q : ℕ) :
    (q1AngleSNumerator N j q q q q).natAbs.size ≤ q+4 := by
  apply sm_small_word
  have h := q1_angle_s_bounds N j q q q q
  constructor <;> linarith [h.1,h.2]
private theorem sm_z_words (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) :
    ∀ s, (smZ N j l B s).natAbs.size ≤ smW N B := by
  intro s
  fin_cases s
  · exact sm_t_word N j (smQ N B)
  · exact sm_t_word N l (smQ N B)
  · exact sm_r_word N j (smQ N B)
  · exact sm_r_word N l (smQ N B)
  · exact sm_s_word N j (smQ N B)
  · exact sm_s_word N l (smQ N B)
private theorem sm_scalar_at (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (s : Fin 6) (t : Fin (smW N B+1)) :
    q1ScalarRitzScalarInput N j l B ⟨s.val*(smW N B+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩ =
      (Fin.snoc (booleanWordEncode (smW N B) (smZ N j l B s).natAbs) (decide (smZ N j l B s<0)) : Reg (smW N B+1)) t := by
  have hd : (s.val*(smW N B+1)+t.val)/(smW N B+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,add_zero]
  have hm : (s.val*(smW N B+1)+t.val)%(smW N B+1)=t.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt t.isLt]
  simp only [q1ScalarRitzScalarInput,hd,hm]
  rfl
private theorem sm_scalar_decode (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (s : Fin 6) :
    booleanSignedExprInputValue (smW N B) (q1ScalarRitzScalarInput N j l B) s = smZ N j l B s := by
  have he : (fun t => q1ScalarRitzScalarInput N j l B
      ⟨s.val*(smW N B+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) =
      (Fin.snoc (booleanWordEncode (smW N B) (smZ N j l B s).natAbs) (decide (smZ N j l B s<0)) : Reg (smW N B+1)) :=
    funext (sm_scalar_at N j l B s)
  change smDecode (smW N B) (fun t => q1ScalarRitzScalarInput N j l B
    ⟨s.val*(smW N B+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) = _
  rw [he]
  simpa only [smDecode,Fin.snoc_castSucc,Fin.snoc_last] using
    boolean_signed_word_encode_exact _ _ (sm_z_words N j l B s)


private theorem sm_scalars_view (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) :
    q1ScalarRitzRawInput N.size (smW N B) (q1ScalarRitzInput N j l B i k) = q1ScalarRitzScalarInput N j l B := by
  funext h
  have hh := h.isLt
  have ht : h.val < smM N B := by change h.val < 6*(smW N B+1)+2*N.size; omega
  simp only [q1ScalarRitzRawInput,q1ScalarRitzInput,q1TailInput,dif_pos ht,q1ScalarRitzAnglePrefix,dif_pos hh]
private theorem sm_frequency_view (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) :
    q1ScalarRitzRawFrequency N.size (smW N B) (q1ScalarRitzInput N j l B i k) = smF N j l := by
  funext h
  have ht : 6*(smW N B+1)+h.val < smM N B := by
    have := h.isLt; change _ < 6*(smW N B+1)+2*N.size; omega
  have h0 : ¬6*(smW N B+1)+h.val < 6*(smW N B+1) := by omega
  simp only [q1ScalarRitzRawFrequency,q1ScalarRitzInput,q1TailInput,dif_pos ht,q1ScalarRitzAnglePrefix,
    dif_neg h0,Nat.add_sub_cancel_left]
  rfl
private theorem sm_entry_view (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) :
    q1ScalarRitzRawEntry N.size (smW N B) (q1ScalarRitzInput N j l B i k) = q1FormedEntryBits i k := by
  funext h
  change q1TailInput (smM N B) (q1ScalarRitzAnglePrefix N j l B) (q1FormedEntryBits i k)
    ⟨smM N B+h.val,by have := h.isLt; omega⟩ = _
  have hn : ¬smM N B+h.val < smM N B := by omega
  simp only [q1TailInput,dif_neg hn,Nat.add_sub_cancel_left]

private theorem sm_produced (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    q1RawTableLift (smV N B d) (smA N j l B d i k)=(q1AngleRitzLiftScan N j l B).entries ∧
      q1RawTableValue (smV N B d) (smA N j l B d i k) 21=(q1AngleRitzLiftScan N j l B).denominator ∧
      q1RawTableInverse (smV N B d) (smA N j l B d i k)=(q1AngleSchurInverseScan N j l B d).entries ∧
      q1LiftThresholdFrequency N.size (smL N B d) (smQ N B) d (smY N j l B d i k)=smF N j l ∧
      q1LiftThresholdEntry N.size (smL N B d) (smQ N B) d (smY N j l B d i k)=q1FormedEntryBits i k := by
  have h := q1_scalar_ritz_produced_values N.size (smW N B) (smQ N B) d (q1ScalarRitzInput N j l B i k)
  dsimp only at h
  simp only [sm_scalars_view,sm_scalar_decode,sm_frequency_view,sm_entry_view] at h
  exact h
private theorem sm_word_zero_iff (w : ℕ) (a : Reg w) :
    booleanWordLSBValue w a = 0 ↔ ∀ j, a j = false := by
  rw [boolean_word_lsb_value]
  constructor
  · intro h j
    have hj := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    cases hb : a j
    · rfl
    · simp [hb] at hj
  · intro h
    simp [h]
private theorem sm_pair_zero_iff (n : ℕ) (a b : Reg n) :
    booleanWordLSBValue (2*n) (booleanWordAdderInput n a b) = 0 ↔
      booleanWordLSBValue n a = 0 ∧ booleanWordLSBValue n b = 0 := by
  rw [sm_word_zero_iff,sm_word_zero_iff,sm_word_zero_iff]
  constructor
  · intro h
    constructor
    · intro j
      have hj := h ⟨j.val,by have := j.isLt; omega⟩
      simpa only [booleanWordAdderInput,dif_pos j.isLt] using hj
    · intro j
      have hn : ¬n+j.val < n := by omega
      have hj := h ⟨n+j.val,by have := j.isLt; omega⟩
      simpa only [booleanWordAdderInput,dif_neg hn,Nat.add_sub_cancel_left] using hj
  · rintro ⟨ha,hb⟩ j
    by_cases hj : j.val < n
    · simp only [booleanWordAdderInput,dif_pos hj]
      exact ha _
    · simp only [booleanWordAdderInput,dif_neg hj]
      exact hb _
private theorem sm_frequency_zero_iff (N : ℕ) [NeZero N] (j l : Fin N) :
    booleanWordLSBValue (2*N.size)
      (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) = 0 ↔
      (j,l)=(0,0) := by
  rw [sm_pair_zero_iff,boolean_word_encode_exact N.size j.val (Nat.size_le_size (Nat.le_of_lt j.isLt)),
    boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt))]
  simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]



private theorem sm_raw_correction (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1RawTableCorrection N.size (smV N B d) b d (smA N j l B d i k)
      (q1LiftThresholdFrequency N.size (smL N B d) (smQ N B) d (smY N j l B d i k)) i k =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k := by
  have h := sm_produced N j l B d i k
  rw [h.2.2.2.1,q1RawTableCorrection,q1_angle_retained_all_eq,q1AngleAllRitzCorrectionScan]
  simp only [smF]
  by_cases hz : (j,l)=(0,0)
  · rw [if_pos ((sm_frequency_zero_iff N j l).mpr hz),if_pos hz]
  · rw [if_neg ((sm_frequency_zero_iff N j l).not.mpr hz),if_neg hz]
    rw [h.1,h.2.1,h.2.2.1,←(q1_angle_pipeline_inverse_scan N j l hz B d).2.1]
    rfl
theorem q1_scalar_ritz_threshold_word (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1ScalarRitzThresholdResult N.size (q1ScalarRitzScalarWidth N B) (q1ScalarRitzPrecision N B) b d
      (q1ScalarRitzInput N j l B i k) =
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) := by
  rw [q1_scalar_ritz_threshold_value,q1_lift_threshold_value]
  have h := sm_produced N j l B d i k
  rw [h.2.2.2.2]
  let a := smA N j l B d i k
  let f := q1LiftThresholdFrequency N.size (smL N B d) (smQ N B) d (smY N j l B d i k)
  let x := booleanTableSelectedInput N.size (smV N B d) (booleanTableThresholdInput N.size (smV N B d) a f (q1FormedEntryBits i k))
  have hc : booleanWordCoarseValue N.size (smV N B d) b d x =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k :=
    (q1_raw_table_coarse_value N.size (smV N B d) b d a f i k).trans (sm_raw_correction N j l B d b i k)
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  have hb : -(18*(2:ℤ)^b) ≤ booleanWordCoarseValue N.size (smV N B d) b d x ∧
      booleanWordCoarseValue N.size (smV N B d) b d x ≤ 18*(2:ℤ)^b := by rw [hc]; exact hz
  rw [boolean_table_threshold_value]
  change booleanWordThresholdResult N.size (smV N B d) b d x = _
  rw [q1_formed_threshold_word _ _ _ _ _ hb,hc]

private theorem sm_signal (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1TailMatrixSignal (smM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b) (q1ScalarRitzAnglePrefix N j l B) i k =
      q1RoundedRitzMatrix N j l B d b i k/32 := by
  unfold q1TailMatrixSignal
  change (q1ComparisonValue (b+6) (q1ScalarRitzThresholdResult N.size (smW N B) (smQ N B) b d (q1ScalarRitzInput N j l B i k)) : ℂ) = _
  rw [q1_scalar_ritz_threshold_word]
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  rw [(q1_signed_threshold_mean b _ hz).1]
  simp only [q1RoundedRitzMatrix]
  push_cast
  ring

theorem q1_scalar_ritz_matrix_corner (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1ScalarRitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b) *
      q1ScalarRitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) := by
  change (q1TailMatrixFrame (smM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b) (q1ScalarRitzAnglePrefix N j l B))ᴴ *
    reflectionProgramMatrix (q1TailMatrixSteps (smM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b)) *
    q1TailMatrixFrame (smM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b) (q1ScalarRitzAnglePrefix N j l B) = _
  rw [q1_tail_matrix_corner]
  ext i k
  change q1TailMatrixSignal (smM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b) (q1ScalarRitzAnglePrefix N j l B) i k/4 = _
  rw [sm_signal]
  ring

private theorem sm_encoded (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1ScalarRitzMatrixFrame N j l B d b)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b)) (q1ScalarRitzMatrixFrame N j l B d b) =
      q1RoundedRitzMatrix N j l B d b := by
  rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_scalar_ritz_matrix_corner]
  ext i k
  simp
  ring

theorem q1_scalar_ritz_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1ScalarRitzMatrixFrame N j l B d b) (q1ScalarRitzMatrixFrame N j l B d b) 128 0 := by
  have ht := q1_tail_matrix_block_encoding (smM N B) (b+6) (q1ScalarRitzMatrixProgram N B d b) (q1ScalarRitzAnglePrefix N j l B)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,le_rfl,?_⟩
  rw [sm_encoded,sub_self,norm_zero]

theorem q1_scalar_ritz_scaled_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1ScalarRitzMatrixFrame N j l B d b) (q1ScalarRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N) 0 := by
  have ht := q1_scalar_ritz_matrix_block_encoding N j l B d b
  have hk := (q1_ritz_mesh_normalization N).1
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,mul_pos (by norm_num) hk,le_rfl,?_⟩
  rw [mul_comm (128:ℝ),mul_smul,sm_encoded,sub_self,norm_zero]

theorem q1_scalar_ritz_approximate_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1ScalarRitzMatrixSteps N B d b))
      (q1ScalarRitzMatrixFrame N j l B d b) (q1ScalarRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) := by
  have ht := q1_scalar_ritz_scaled_matrix_block_encoding N j l B d b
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

theorem q1_scalar_ritz_matrix_resources (N B d b : ℕ) :
    let w := q1ScalarRitzScalarWidth N B
    let C := q1ScalarRitzMatrixNodeBound N B d b
    let p := q1ScalarRitzMatrixProgram N B d b
    let gs := q1ScalarRitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=2*(booleanDAGSteps p.graph p.output).length+16*(b+6)^2+28*(b+6)+11 ∧
      gs.length ≤ 60*C+16*(b+6)^2+30*(b+6)+11 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 6*(w+1)+2*N.size+4+C+4*(b+6)+1 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ
 := by
  let w := smW N B
  let C := q1ScalarRitzMatrixNodeBound N B d b
  let p := q1ScalarRitzMatrixProgram N B d b
  have ht := q1_tail_matrix_resources (smM N B) (b+6) p
  have hn := (q1_scalar_ritz_threshold_resources N.size w (smQ N B) b d).1
  change p.nodes ≤ C at hn
  refine ⟨ht.1,ht.2.2.1,?_,ht.2.2.2.2.1,ht.2.2.2.2.2.1,?_,ht.2.2.2.2.2.2.2⟩
  · have hf := ht.2.2.2.1
    change (q1ScalarRitzMatrixSteps N B d b).length ≤ 60*p.nodes+16*(b+6)^2+30*(b+6)+11 at hf
    exact hf.trans (by omega)
  · have hs := ht.2.2.2.2.2.2.1
    change q1ComputedMeanWires p=smM N B+4+p.nodes+4*(b+6)+1 at hs
    change q1ComputedMeanWires p ≤ 6*(w+1)+2*N.size+4+C+4*(b+6)+1
    rw [hs]
    change 6*(w+1)+2*N.size+4+p.nodes+4*(b+6)+1 ≤ _
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
