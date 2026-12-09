import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosRitzInputData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosScalarThreshold
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzMatrix
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The two actual angle-cosine words give the original retained Ritz threshold. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0
  q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram q1SchurInverseWordProgram
  q1AnglePipelineInverseScan q1AngleRetainedRitzCorrectionScan q1AngleRetainedAllRitzCorrectionScan
  q1IntegerRitzLiftScan q1IntegerRitzCorrectionScan q1IntegerSchurMatrixScan q1IntegerSchurInverseScan

private abbrev crQ (N B : ℕ) := q1ScalarRitzPrecision N B
private abbrev crW (N B : ℕ) := q1CosRitzCosWidth N B
private abbrev crU (N B : ℕ) := q1CosScalarWidth (crW N B) (crQ N B)
private abbrev crL (N B d : ℕ) := q1ScalarRitzLiftWidth (crU N B) (crQ N B) d
private abbrev crV (N B d : ℕ) := q1ScalarRitzWordWidth (crU N B) (crQ N B) d
private abbrev crM (N B : ℕ) := q1CosRitzPrefixWidth N B
private def crZ (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Fin 2 → ℤ :=
  ![q1AngleCosineNumerator N j (crQ N B) (crQ N B) (crQ N B),
    q1AngleCosineNumerator N l (crQ N B) (crQ N B) (crQ N B)]
private def crScalars (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Fin 6 → ℤ :=
  let q := crQ N B
  ![q1AngleTNumerator N j q q q q,q1AngleTNumerator N l q q q q,
    q1AngleRNumerator N j q q q q q,q1AngleRNumerator N l q q q q q,
    q1AngleSNumerator N j q q q q,q1AngleSNumerator N l q q q q]
private def crF (N : ℕ) (j l : Fin N) : Reg (2*N.size) :=
  booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
private abbrev crX (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) :=
  q1CosScalarIntermediateInput N.size (crW N B) (crQ N B) (q1CosRitzInput N j l B i k)
private abbrev crY (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :=
  q1ScalarRitzIntermediateInput N.size (crU N B) (crQ N B) d (crX N j l B i k)
private abbrev crA (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :=
  q1LiftProducedTable N.size (crL N B d) (crQ N B) d (crY N j l B d i k)

private theorem cr_cos_word (N : ℕ) [NeZero N] (j : Fin N) (q : ℕ) :
    (q1AngleCosineNumerator N j q q q).natAbs.size ≤ q+1 := by
  let x := q1AngleCosineNumerator N j q q q
  have hx := q1_angle_cosine_bounds N j q q q
  have hp : (0:ℝ)<(2:ℝ)^q := by positivity
  have hlo : -(1:ℤ)*(2:ℤ)^q ≤ x := by exact_mod_cast (le_div_iff₀ hp).mp hx.1
  have hhi : x ≤ 1*(2:ℤ)^q := by exact_mod_cast (div_le_iff₀ hp).mp hx.2
  have ha : |x| ≤ (2:ℤ)^q := abs_le.mpr ⟨by simpa only [neg_one_mul] using hlo,by simpa only [one_mul] using hhi⟩
  have ht : |x| < (2:ℤ)^(q+1) := by
    rw [pow_succ]
    have : (0:ℤ)<(2:ℤ)^q := by positivity
    linarith
  rw [←Int.natCast_natAbs] at ht
  apply Nat.size_le.mpr
  exact_mod_cast ht
private theorem cr_z_words (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (s : Fin 2) :
    (crZ N j l B s).natAbs.size ≤ crW N B := by
  fin_cases s
  · exact cr_cos_word N j (crQ N B)
  · exact cr_cos_word N l (crQ N B)
private theorem cr_cos_at (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (s : Fin 2) (t : Fin (crW N B+1)) :
    q1CosRitzInitialCos N j l B ⟨s.val*(crW N B+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩ =
      (Fin.snoc (booleanWordEncode (crW N B) (crZ N j l B s).natAbs) (decide (crZ N j l B s<0)) : Reg (crW N B+1)) t := by
  have hd : (s.val*(crW N B+1)+t.val)/(crW N B+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,add_zero]
  have hm : (s.val*(crW N B+1)+t.val)%(crW N B+1)=t.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt t.isLt]
  simp only [q1CosRitzInitialCos,hd,hm]
  rfl
private theorem cr_raw_cos (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) (s : Fin 2) :
    q1CosScalarRawCos N.size (crW N B) (q1CosRitzInput N j l B i k) s =
      (Fin.snoc (booleanWordEncode (crW N B) (crZ N j l B s).natAbs) (decide (crZ N j l B s<0)) : Reg (crW N B+1)) := by
  funext t
  have hh : s.val*(crW N B+1)+t.val < 2*(crW N B+1) := by have := s.isLt; have := t.isLt; nlinarith
  have ht : s.val*(crW N B+1)+t.val < crM N B := by change _ < 2*(crW N B+1)+2*N.size; omega
  simp only [q1CosScalarRawCos,q1CosRitzInput,q1TailInput,dif_pos ht,q1CosRitzPrefix,dif_pos hh]
  exact cr_cos_at N j l B s t
private theorem cr_decode (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) (s : Fin 2) :
    q1CosScalarInputValue N.size (crW N B) (q1CosRitzInput N j l B i k) s=crZ N j l B s := by
  unfold q1CosScalarInputValue q1DyadicScalarInputValue
  rw [cr_raw_cos]
  simpa only [Fin.snoc_castSucc,Fin.snoc_last] using boolean_signed_word_encode_exact _ _ (cr_z_words N j l B s)
private theorem cr_frequency_view (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) :
    q1CosScalarRawFrequency N.size (crW N B) (q1CosRitzInput N j l B i k) = crF N j l := by
  funext h
  have ht : 2*(crW N B+1)+h.val < crM N B := by have := h.isLt; change _ < 2*(crW N B+1)+2*N.size; omega
  have h0 : ¬2*(crW N B+1)+h.val < 2*(crW N B+1) := by omega
  simp only [q1CosScalarRawFrequency,q1CosRitzInput,q1TailInput,dif_pos ht,q1CosRitzPrefix,dif_neg h0,Nat.add_sub_cancel_left]
  rfl
private theorem cr_entry_view (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) :
    q1CosScalarRawEntry N.size (crW N B) (q1CosRitzInput N j l B i k) = q1FormedEntryBits i k := by
  funext h
  change q1TailInput (crM N B) (q1CosRitzPrefix N j l B) (q1FormedEntryBits i k)
    ⟨crM N B+h.val,by have := h.isLt; omega⟩ = _
  have hn : ¬crM N B+h.val < crM N B := by omega
  simp only [q1TailInput,dif_neg hn,Nat.add_sub_cancel_left]
private theorem cr_bridge (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) :
    (∀ s : Fin 6, booleanSignedExprInputValue (crU N B) (q1ScalarRitzRawInput N.size (crU N B) (crX N j l B i k)) s = crScalars N j l B s) ∧
      q1ScalarRitzRawFrequency N.size (crU N B) (crX N j l B i k) = crF N j l ∧
      q1ScalarRitzRawEntry N.size (crU N B) (crX N j l B i k) = q1FormedEntryBits i k := by
  have h := q1_cos_scalar_produced_values N.size (crW N B) (crQ N B) (q1CosRitzInput N j l B i k)
  dsimp only at h
  refine ⟨?_,h.2.1.trans (cr_frequency_view N j l B i k),h.2.2.trans (cr_entry_view N j l B i k)⟩
  intro s
  rw [h.1 s]
  simp only [cr_decode]
  rfl
private theorem cr_produced (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    q1RawTableLift (crV N B d) (crA N j l B d i k)=(q1AngleRitzLiftScan N j l B).entries ∧
      q1RawTableValue (crV N B d) (crA N j l B d i k) 21=(q1AngleRitzLiftScan N j l B).denominator ∧
      q1RawTableInverse (crV N B d) (crA N j l B d i k)=(q1AngleSchurInverseScan N j l B d).entries ∧
      q1LiftThresholdFrequency N.size (crL N B d) (crQ N B) d (crY N j l B d i k)=crF N j l ∧
      q1LiftThresholdEntry N.size (crL N B d) (crQ N B) d (crY N j l B d i k)=q1FormedEntryBits i k := by
  have h := q1_scalar_ritz_produced_values N.size (crU N B) (crQ N B) d (crX N j l B i k)
  have hb := cr_bridge N j l B i k
  dsimp only at h
  simp only [hb.1,hb.2.1,hb.2.2] at h
  exact h

private theorem cr_word_zero_iff (w : ℕ) (a : Reg w) :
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
private theorem cr_pair_zero_iff (n : ℕ) (a b : Reg n) :
    booleanWordLSBValue (2*n) (booleanWordAdderInput n a b) = 0 ↔
      booleanWordLSBValue n a = 0 ∧ booleanWordLSBValue n b = 0 := by
  rw [cr_word_zero_iff,cr_word_zero_iff,cr_word_zero_iff]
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
private theorem cr_frequency_zero_iff (N : ℕ) [NeZero N] (j l : Fin N) :
    booleanWordLSBValue (2*N.size)
      (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) = 0 ↔
      (j,l)=(0,0) := by
  rw [cr_pair_zero_iff,boolean_word_encode_exact N.size j.val (Nat.size_le_size (Nat.le_of_lt j.isLt)),
    boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt))]
  simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]



private theorem cr_raw_correction (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1RawTableCorrection N.size (crV N B d) b d (crA N j l B d i k)
      (q1LiftThresholdFrequency N.size (crL N B d) (crQ N B) d (crY N j l B d i k)) i k =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k := by
  have h := cr_produced N j l B d i k
  rw [h.2.2.2.1,q1RawTableCorrection,q1_angle_retained_all_eq,q1AngleAllRitzCorrectionScan]
  simp only [crF]
  by_cases hz : (j,l)=(0,0)
  · rw [if_pos ((cr_frequency_zero_iff N j l).mpr hz),if_pos hz]
  · rw [if_neg ((cr_frequency_zero_iff N j l).not.mpr hz),if_neg hz]
    rw [h.1,h.2.1,h.2.2.1,←(q1_angle_pipeline_inverse_scan N j l hz B d).2.1]
    rfl
theorem q1_cos_ritz_threshold_word (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1CosScalarThresholdResult N.size (q1CosRitzCosWidth N B) (q1ScalarRitzPrecision N B) b d
      (q1CosRitzInput N j l B i k) =
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) := by
  rw [q1_cos_scalar_threshold_value,q1_scalar_ritz_threshold_value,q1_lift_threshold_value]
  have h := cr_produced N j l B d i k
  rw [h.2.2.2.2]
  let a := crA N j l B d i k
  let f := q1LiftThresholdFrequency N.size (crL N B d) (crQ N B) d (crY N j l B d i k)
  let x := booleanTableSelectedInput N.size (crV N B d) (booleanTableThresholdInput N.size (crV N B d) a f (q1FormedEntryBits i k))
  have hc : booleanWordCoarseValue N.size (crV N B d) b d x =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k :=
    (q1_raw_table_coarse_value N.size (crV N B d) b d a f i k).trans (cr_raw_correction N j l B d b i k)
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  have hb : -(18*(2:ℤ)^b) ≤ booleanWordCoarseValue N.size (crV N B d) b d x ∧
      booleanWordCoarseValue N.size (crV N B d) b d x ≤ 18*(2:ℤ)^b := by rw [hc]; exact hz
  rw [boolean_table_threshold_value]
  change booleanWordThresholdResult N.size (crV N B d) b d x = _
  rw [q1_formed_threshold_word _ _ _ _ _ hb,hc]

end QuantumAlgorithmResearch.RitzQuantumAccess
