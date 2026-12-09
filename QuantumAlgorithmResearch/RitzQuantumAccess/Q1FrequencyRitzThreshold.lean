import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosRitzThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Original frequency inputs produce the original Ritz threshold in one graph. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1FrequencyRitzThresholdProgram q1FrequencyRitzPrefix q1FrequencyRitzPrefix0
  q1CosWordProgram q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0
  q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram q1SchurInverseWordProgram
  q1AnglePipelineInverseScan q1AngleRetainedRitzCorrectionScan q1AngleRetainedAllRitzCorrectionScan
  q1IntegerRitzLiftScan q1IntegerRitzCorrectionScan q1IntegerSchurMatrixScan q1IntegerSchurInverseScan

private abbrev frQ (N B : ℕ) := q1ScalarRitzPrecision N B
private abbrev frW (N B : ℕ) := q1CosRitzCosWidth N B
private abbrev frU (N B : ℕ) := q1CosScalarWidth (frW N B) (frQ N B)
private abbrev frL (N B d : ℕ) := q1ScalarRitzLiftWidth (frU N B) (frQ N B) d
private abbrev frV (N B d : ℕ) := q1ScalarRitzWordWidth (frU N B) (frQ N B) d
private abbrev frM (N B : ℕ) := q1CosRitzPrefixWidth N B
private def frZ (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Fin 2 → ℤ :=
  ![q1AngleCosineNumerator N j (frQ N B) (frQ N B) (frQ N B),
    q1AngleCosineNumerator N l (frQ N B) (frQ N B) (frQ N B)]
private def frScalars (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Fin 6 → ℤ :=
  let q := frQ N B
  ![q1AngleTNumerator N j q q q q,q1AngleTNumerator N l q q q q,
    q1AngleRNumerator N j q q q q q,q1AngleRNumerator N l q q q q q,
    q1AngleSNumerator N j q q q q,q1AngleSNumerator N l q q q q]
private def frF (N : ℕ) (j l : Fin N) : Reg (2*N.size) :=
  booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
private abbrev frX (N B : ℕ) (x : Reg (q1CosScalarInputWidth N.size (frW N B))) :=
  q1CosScalarIntermediateInput N.size (frW N B) (frQ N B) x
private abbrev frY (N B d : ℕ) (x : Reg (q1CosScalarInputWidth N.size (frW N B))) :=
  q1ScalarRitzIntermediateInput N.size (frU N B) (frQ N B) d (frX N B x)
private abbrev frA (N B d : ℕ) (x : Reg (q1CosScalarInputWidth N.size (frW N B))) :=
  q1LiftProducedTable N.size (frL N B d) (frQ N B) d (frY N B d x)

private theorem fr_bridge (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2)
    (x : Reg (q1CosScalarInputWidth N.size (frW N B)))
    (hc : ∀ s : Fin 2, q1CosScalarInputValue N.size (frW N B) x s=frZ N j l B s)
    (hf : q1CosScalarRawFrequency N.size (frW N B) x=frF N j l)
    (he : q1CosScalarRawEntry N.size (frW N B) x=q1FormedEntryBits i k) :
    (∀ s : Fin 6, booleanSignedExprInputValue (frU N B) (q1ScalarRitzRawInput N.size (frU N B) (frX N B x)) s=frScalars N j l B s) ∧
      q1ScalarRitzRawFrequency N.size (frU N B) (frX N B x)=frF N j l ∧
      q1ScalarRitzRawEntry N.size (frU N B) (frX N B x)=q1FormedEntryBits i k := by
  have h := q1_cos_scalar_produced_values N.size (frW N B) (frQ N B) x
  dsimp only at h
  refine ⟨?_,h.2.1.trans hf,h.2.2.trans he⟩
  intro s
  rw [h.1 s]
  simp only [hc]
  rfl
private theorem fr_produced (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2)
    (x : Reg (q1CosScalarInputWidth N.size (frW N B)))
    (hc : ∀ s : Fin 2, q1CosScalarInputValue N.size (frW N B) x s=frZ N j l B s)
    (hf : q1CosScalarRawFrequency N.size (frW N B) x=frF N j l)
    (he : q1CosScalarRawEntry N.size (frW N B) x=q1FormedEntryBits i k) :
    q1RawTableLift (frV N B d) (frA N B d x)=(q1AngleRitzLiftScan N j l B).entries ∧
      q1RawTableValue (frV N B d) (frA N B d x) 21=(q1AngleRitzLiftScan N j l B).denominator ∧
      q1RawTableInverse (frV N B d) (frA N B d x)=(q1AngleSchurInverseScan N j l B d).entries ∧
      q1LiftThresholdFrequency N.size (frL N B d) (frQ N B) d (frY N B d x)=frF N j l ∧
      q1LiftThresholdEntry N.size (frL N B d) (frQ N B) d (frY N B d x)=q1FormedEntryBits i k := by
  have h := q1_scalar_ritz_produced_values N.size (frU N B) (frQ N B) d (frX N B x)
  have hb := fr_bridge N j l B i k x hc hf he
  dsimp only at h
  simp only [hb.1,hb.2.1,hb.2.2] at h
  exact h
private theorem fr_word_zero_iff (w : ℕ) (a : Reg w) :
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
private theorem fr_pair_zero_iff (n : ℕ) (a b : Reg n) :
    booleanWordLSBValue (2*n) (booleanWordAdderInput n a b) = 0 ↔
      booleanWordLSBValue n a = 0 ∧ booleanWordLSBValue n b = 0 := by
  rw [fr_word_zero_iff,fr_word_zero_iff,fr_word_zero_iff]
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
private theorem fr_frequency_zero_iff (N : ℕ) [NeZero N] (j l : Fin N) :
    booleanWordLSBValue (2*N.size)
      (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) = 0 ↔
      (j,l)=(0,0) := by
  rw [fr_pair_zero_iff,boolean_word_encode_exact N.size j.val (Nat.size_le_size (Nat.le_of_lt j.isLt)),
    boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt))]
  simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]



private theorem fr_raw_correction (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2)
    (x : Reg (q1CosScalarInputWidth N.size (frW N B)))
    (hc : ∀ s : Fin 2, q1CosScalarInputValue N.size (frW N B) x s=frZ N j l B s)
    (hf : q1CosScalarRawFrequency N.size (frW N B) x=frF N j l)
    (he : q1CosScalarRawEntry N.size (frW N B) x=q1FormedEntryBits i k) :
    q1RawTableCorrection N.size (frV N B d) b d (frA N B d x)
      (q1LiftThresholdFrequency N.size (frL N B d) (frQ N B) d (frY N B d x)) i k=
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k := by
  have h := fr_produced N j l B d i k x hc hf he
  rw [h.2.2.2.1,q1RawTableCorrection,q1_angle_retained_all_eq,q1AngleAllRitzCorrectionScan]
  simp only [frF]
  by_cases hz : (j,l)=(0,0)
  · rw [if_pos ((fr_frequency_zero_iff N j l).mpr hz),if_pos hz]
  · rw [if_neg ((fr_frequency_zero_iff N j l).not.mpr hz),if_neg hz]
    rw [h.1,h.2.1,h.2.2.1,←(q1_angle_pipeline_inverse_scan N j l hz B d).2.1]
    rfl

theorem q1_cos_ritz_threshold_of_raw (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) (x : Reg (q1CosScalarInputWidth N.size (q1CosRitzCosWidth N B)))
    (hc : ∀ s : Fin 2, q1CosScalarInputValue N.size (q1CosRitzCosWidth N B) x s=
      (![q1AngleCosineNumerator N j (q1ScalarRitzPrecision N B) (q1ScalarRitzPrecision N B) (q1ScalarRitzPrecision N B),
        q1AngleCosineNumerator N l (q1ScalarRitzPrecision N B) (q1ScalarRitzPrecision N B) (q1ScalarRitzPrecision N B)] : Fin 2 → ℤ) s)
    (hf : q1CosScalarRawFrequency N.size (q1CosRitzCosWidth N B) x=
      booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val))
    (he : q1CosScalarRawEntry N.size (q1CosRitzCosWidth N B) x=q1FormedEntryBits i k) :
    q1CosScalarThresholdResult N.size (q1CosRitzCosWidth N B) (q1ScalarRitzPrecision N B) b d x=
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) := by
  rw [q1_cos_scalar_threshold_value,q1_scalar_ritz_threshold_value,q1_lift_threshold_value]
  have h := fr_produced N j l B d i k x hc hf he
  rw [h.2.2.2.2]
  let a := frA N B d x
  let f := q1LiftThresholdFrequency N.size (frL N B d) (frQ N B) d (frY N B d x)
  let y := booleanTableSelectedInput N.size (frV N B d)
    (booleanTableThresholdInput N.size (frV N B d) a f (q1FormedEntryBits i k))
  have hv : booleanWordCoarseValue N.size (frV N B d) b d y=
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k :=
    (q1_raw_table_coarse_value N.size (frV N B d) b d a f i k).trans (fr_raw_correction N j l B d b i k x hc hf he)
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  have hb : -(18*(2:ℤ)^b) ≤ booleanWordCoarseValue N.size (frV N B d) b d y ∧
      booleanWordCoarseValue N.size (frV N B d) b d y ≤ 18*(2:ℤ)^b := by rw [hv]; exact hz
  rw [boolean_table_threshold_value]
  change booleanWordThresholdResult N.size (frV N B d) b d y=_
  rw [q1_formed_threshold_word _ _ _ _ _ hb,hv]

private theorem ff_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem ff_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _


private theorem ff_input {M K : ℕ} (g : BooleanDAG M K) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j)=x j := by
  induction g with
  | nil => rfl
  | @snoc k g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M k) j))=x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih
private def ffWord {M O : ℕ} (p : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue p.graph x (p.output j)
private theorem ff_cos0 (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    ffWord (q1FrequencyRitzPrefix0 N n q) x=q1CosWordResult N n q (q1FrequencyRitzFrequency n x 0) := by
  funext j
  unfold ffWord q1FrequencyRitzPrefix0
  rw [ff_append_value]
  have hi : (fun t : Fin n => booleanDAGValue (.nil : BooleanDAG (q1FrequencyRitzInputWidth n) 0) x
      ⟨t.val,by have := t.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩)=q1FrequencyRitzFrequency n x 0 := by
    funext t
    simp only [booleanDAGValue,q1FrequencyRitzFrequency,Fin.val_zero,zero_mul,zero_add]
  rw [hi]
  rfl
private theorem ff_cos1 (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    ffWord (q1FrequencyRitzPrefix N n q) x=q1CosWordResult N n q (q1FrequencyRitzFrequency n x 1) := by
  funext j
  unfold ffWord q1FrequencyRitzPrefix
  rw [ff_append_value]
  have hi : (fun t => booleanDAGValue (q1FrequencyRitzPrefix0 N n q).graph x
      (⟨n+t.val,by have := t.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩))=
      q1FrequencyRitzFrequency n x 1 := by
    funext t
    change booleanDAGValue (q1FrequencyRitzPrefix0 N n q).graph x
      (Fin.castLE (by omega) (⟨n+t.val,by have := t.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩ : Fin (q1FrequencyRitzInputWidth n)))=_
    rw [ff_input]
    simp only [q1FrequencyRitzFrequency,Fin.val_one,one_mul]
  rw [hi]
  rfl
private theorem ff_raw_cos (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) (s : Fin 2) :
    q1CosScalarRawCos n (q+1) (q1FrequencyRitzIntermediateInput N n q x) s=
      q1CosWordResult N n q (q1FrequencyRitzFrequency n x s) := by
  fin_cases s
  · funext t
    have ht : t.val<q+2 := t.isLt
    simp only [q1CosScalarRawCos,q1FrequencyRitzIntermediateInput,q1FrequencyRitzSource,
      zero_mul,zero_add,dif_pos ht]
    unfold q1FrequencyRitzPrefix
    rw [ff_append_old]
    exact congrFun (ff_cos0 N n q x) t
  · funext t
    have h0 : ¬q+2+t.val<q+2 := by omega
    have h1 : q+2+t.val<2*(q+2) := by have := t.isLt; omega
    simp only [q1CosScalarRawCos,q1FrequencyRitzIntermediateInput,q1FrequencyRitzSource,
      one_mul,dif_neg h0,dif_pos h1,Nat.add_sub_cancel_left]
    exact congrFun (ff_cos1 N n q x) t
private theorem ff_cos_decode (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) (s : Fin 2) :
    q1CosScalarInputValue n (q+1) (q1FrequencyRitzIntermediateInput N n q x) s=
      q1CosWordValue N n q (q1FrequencyRitzFrequency n x s) := by
  unfold q1CosScalarInputValue q1DyadicScalarInputValue
  rw [ff_raw_cos]
  rfl
private theorem ff_frequency (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    q1CosScalarRawFrequency n (q+1) (q1FrequencyRitzIntermediateInput N n q x)=q1FrequencyRitzRawFrequency n x := by
  funext j
  have h0 : ¬2*(q+2)+j.val<q+2 := by omega
  have h1 : ¬2*(q+2)+j.val<2*(q+2) := by omega
  simp only [q1CosScalarRawFrequency,q1FrequencyRitzIntermediateInput,q1FrequencyRitzSource,
    dif_neg h0,dif_neg h1,Nat.add_sub_cancel_left]
  change booleanDAGValue (q1FrequencyRitzPrefix N n q).graph x
    (Fin.castLE (by omega) (⟨j.val,by have := j.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩ : Fin (q1FrequencyRitzInputWidth n)))=_
  rw [ff_input]
  rfl
private theorem ff_entry (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    q1CosScalarRawEntry n (q+1) (q1FrequencyRitzIntermediateInput N n q x)=q1FrequencyRitzRawEntry n x := by
  funext j
  have h0 : ¬2*(q+2)+2*n+j.val<q+2 := by omega
  have h1 : ¬2*(q+2)+2*n+j.val<2*(q+2) := by omega
  simp only [q1CosScalarRawEntry,q1FrequencyRitzIntermediateInput,q1FrequencyRitzSource,dif_neg h0,dif_neg h1]
  have hs : 2*(q+1+1)+2*n+j.val-2*(q+2)=2*n+j.val := by omega
  simp only [hs]
  change booleanDAGValue (q1FrequencyRitzPrefix N n q).graph x
    (Fin.castLE (by omega) (⟨2*n+j.val,by have := j.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩ : Fin (q1FrequencyRitzInputWidth n)))=_
  rw [ff_input]
  rfl

theorem q1_frequency_ritz_produced_values (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    let U := q1CosScalarWidth (q+1) q
    let X := q1FrequencyRitzIntermediateInput N n q x
    let Y := q1FrequencyRitzScalarInput N n q x
    let z := fun s : Fin 2 => q1CosWordExpected N n q (q1FrequencyRitzFrequency n x s)
    (∀ s : Fin 2, q1CosScalarInputValue n (q+1) X s=z s) ∧
      (∀ s : Fin 6, booleanSignedExprInputValue U (q1ScalarRitzRawInput n U Y) s=
        (![q1DyadicTNumerator (z 0) q q,q1DyadicTNumerator (z 1) q q,
          q1DyadicRNumerator (z 0) q q q,q1DyadicRNumerator (z 1) q q q,
          q1DyadicSNumerator (z 0) q q,q1DyadicSNumerator (z 1) q q] : Fin 6 → ℤ) s) ∧
      q1ScalarRitzRawFrequency n U Y=q1FrequencyRitzRawFrequency n x ∧
      q1ScalarRitzRawEntry n U Y=q1FrequencyRitzRawEntry n x := by
  have h := q1_cos_scalar_produced_values n (q+1) q (q1FrequencyRitzIntermediateInput N n q x)
  dsimp only at h ⊢
  have hc (s : Fin 2) : q1CosScalarInputValue n (q+1) (q1FrequencyRitzIntermediateInput N n q x) s=
      q1CosWordExpected N n q (q1FrequencyRitzFrequency n x s) := by rw [ff_cos_decode,q1_cos_word_value]
  refine ⟨hc,?_,h.2.1.trans (ff_frequency N n q x),h.2.2.trans (ff_entry N n q x)⟩
  intro s
  unfold q1FrequencyRitzScalarInput
  rw [h.1 s,hc 0,hc 1]

private theorem ff_value (N n q b d : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    q1FrequencyRitzThresholdResult N n q b d x=
      q1CosScalarThresholdResult n (q+1) q b d (q1FrequencyRitzIntermediateInput N n q x) := by
  funext j
  unfold q1FrequencyRitzThresholdResult q1FrequencyRitzThresholdProgram
  rw [ff_append_value]
  rfl

theorem q1_frequency_ritz_threshold_zero (N n q b d : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    let P := q1FrequencyRitzThresholdProgram N n q b d
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1FrequencyRitzThresholdProgram
  exact (boolean_dag_splice_value _ _ _ x _).trans (q1_cos_scalar_threshold_zero _ _ _ _ _ _)

theorem q1_frequency_ritz_threshold_resources (N n q b d : ℕ) :
    let C := q1FrequencyRitzNodeBound N n q b d
    let M := q1FrequencyRitzInputWidth n
    let P := q1FrequencyRitzThresholdProgram N n q b d
    let gs := booleanDAGSteps P.graph P.output
    P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+b+6 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      M+P.nodes+(b+6) ≤ M+C+b+6 := by
  have hc := (q1_cos_word_resources N n q).2.2.1
  have ht := (q1_cos_scalar_threshold_resources n (q+1) q b d).1
  have hn : (q1FrequencyRitzThresholdProgram N n q b d).nodes ≤ q1FrequencyRitzNodeBound N n q b d := by
    unfold q1FrequencyRitzThresholdProgram q1FrequencyRitzPrefix q1FrequencyRitzPrefix0 q1FrequencyRitzNodeBound
    change 0+(q1CosWordProgram N n q).nodes+(q1CosWordProgram N n q).nodes+
      (q1CosScalarThresholdProgram n (q+1) q b d).nodes ≤
      2*q1CosWordNodeBound N n q+q1CosScalarNodeBound n (q+1) q b d
    omega
  have h := boolean_dag_resources (q1FrequencyRitzThresholdProgram N n q b d).graph
    (q1FrequencyRitzThresholdProgram N n q b d).output
  exact ⟨hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,by omega⟩

theorem q1_frequency_ritz_threshold_basis (N n q b d : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) (y : Reg (b+6)) :
    let M := q1FrequencyRitzInputWidth n
    let O := b+6
    let P := q1FrequencyRitzThresholdProgram N n q b d
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1FrequencyRitzThresholdResult N n q b d x k)) := boolean_dag_basis _ _ _ _

theorem q1_frequency_ritz_threshold_coherent (N n q b d : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1FrequencyRitzInputWidth n) × Reg (b+6))) :
    let M := q1FrequencyRitzInputWidth n
    let O := b+6
    let P := q1FrequencyRitzThresholdProgram N n q b d
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1FrequencyRitzThresholdResult N n q b d xy.1 k)) := boolean_dag_coherent _ _ _

private theorem ff_valid_frequency (N : ℕ) (j l : Fin N) (i k : Fin 2 × Fin 2) :
    q1FrequencyRitzRawFrequency N.size (q1FrequencyRitzInput N j l i k)=frF N j l := by
  funext t
  have ht : t.val<2*N.size := t.isLt
  simp only [q1FrequencyRitzRawFrequency,q1FrequencyRitzInput,q1TailInput,dif_pos ht,frF]
private theorem ff_valid_entry (N : ℕ) (j l : Fin N) (i k : Fin 2 × Fin 2) :
    q1FrequencyRitzRawEntry N.size (q1FrequencyRitzInput N j l i k)=q1FormedEntryBits i k := by
  funext t
  have ht : ¬2*N.size+t.val<2*N.size := by omega
  simp only [q1FrequencyRitzRawEntry,q1FrequencyRitzInput,q1TailInput,dif_neg ht,Nat.add_sub_cancel_left]
private theorem ff_valid_word (N : ℕ) (j l : Fin N) (i k : Fin 2 × Fin 2) (s : Fin 2) :
    q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) s=
      (![booleanWordEncode N.size j.val,booleanWordEncode N.size l.val] : Fin 2 → Reg N.size) s := by
  fin_cases s
  · change q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) 0=booleanWordEncode N.size j.val
    funext t
    have h0 : t.val<2*N.size := by have := t.isLt; omega
    simp only [q1FrequencyRitzFrequency,Fin.val_zero,zero_mul,zero_add,q1FrequencyRitzInput,q1TailInput,
      dif_pos h0,booleanWordAdderInput,dif_pos t.isLt]
  · change q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) 1=booleanWordEncode N.size l.val
    funext t
    have h0 : N.size+t.val<2*N.size := by have := t.isLt; omega
    have h1 : ¬N.size+t.val<N.size := by omega
    simp only [q1FrequencyRitzFrequency,Fin.val_one,one_mul,q1FrequencyRitzInput,q1TailInput,
      dif_pos h0,booleanWordAdderInput,dif_neg h1,Nat.add_sub_cancel_left]

theorem q1_frequency_ritz_threshold_word (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1FrequencyRitzThresholdResult N N.size (q1ScalarRitzPrecision N B) b d (q1FrequencyRitzInput N j l i k)=
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) := by
  rw [ff_value]
  apply q1_cos_ritz_threshold_of_raw N j l B d b i k
  · intro s
    change q1CosScalarInputValue N.size (q1ScalarRitzPrecision N B+1)
      (q1FrequencyRitzIntermediateInput N N.size (q1ScalarRitzPrecision N B) (q1FrequencyRitzInput N j l i k)) s=_
    rw [ff_cos_decode,ff_valid_word]
    fin_cases s
    · exact q1_cos_word_label N j (q1ScalarRitzPrecision N B)
    · exact q1_cos_word_label N l (q1ScalarRitzPrecision N B)
  · exact (ff_frequency _ _ _ _).trans (ff_valid_frequency N j l i k)
  · exact (ff_entry _ _ _ _).trans (ff_valid_entry N j l i k)

end QuantumAlgorithmResearch.RitzQuantumAccess
