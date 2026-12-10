import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellParameters
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanOriginalInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Original-input width and pure budget bridges for the actual initializer.
The original seed score remains opaque. These bounds do not replace the
denominator, enumeration, retained-score or framing machine executions. -/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerBounds

theorem width_mono {m n : ℕ} (h : m ≤ n) : PellRuntimeData.width m ≤ PellRuntimeData.width n := by
 unfold PellRuntimeData.width
 omega
theorem sizeBase_mono (H : ℕ) {m n : ℕ} (h : m ≤ n) :
 PellRuntimeData.sizeBase H m ≤ PellRuntimeData.sizeBase H n := by
 dsimp only [PellRuntimeData.sizeBase,PellRuntimeData.width]
 gcongr
theorem parameters_budget_mono (H : ℕ) {m n : ℕ} (h : m ≤ n) :
 PaidPellParameters.sizeBudget H m ≤ PaidPellParameters.sizeBudget H n := by
 have hw:=width_mono h
 have hb:=sizeBase_mono H h
 unfold PaidPellParameters.sizeBudget
 gcongr
theorem index_le_denominator (k : ℕ) : k ≤ PellGateParameters.denominator k :=
 (Nat.le_succ k).trans (PellGateParameters.denominator_ge_index k)
theorem denominator_budget_bound (H k : ℕ) :
 PaidPellParameters.sizeBudget H k ≤ PaidPellParameters.sizeBudget H (PellGateParameters.denominator k) :=
 parameters_budget_mono H (index_le_denominator k)

abbrev originalInput := PaidPellScanOriginalInput.input
def seedTriple (k : ℕ) : PellRationalSelection.Triple k := (PellRationalSelection.initial k).1
def seedWord (A : MatrixCodec.Matrix) (k : ℕ) : Bits := IndexedScoreResources.input A false k 0 0 0
def seedWidth (n : ℕ) : ℕ := n+4
def enumWidth (q : ℕ) : ℕ := q^3*(12*q+10)
def seedRecordWidth (n q : ℕ) : ℕ := PaidRetainedIndexedScore.outputWidth (seedWidth n) q
def outWidth (n q : ℕ) : ℕ := 5*n+1+seedRecordWidth n q+enumWidth q

theorem original_components (A : MatrixCodec.Matrix) (k : ℕ) :
 (MatrixCodec.encode A).length ≤ (originalInput A k).length ∧
 (natBits k).length ≤ (originalInput A k).length := by
 simp only [originalInput,PaidPellScanOriginalInput.input,List.length_append]
 omega
theorem natural_codec_length (q : ℕ) : (natBits q).length ≤ 2*q+1 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le q
 rw [natBits_length]
 omega
theorem precision_codec_length (k : ℕ) : (natBits k).length ≤ 2*PellGateParameters.denominator k+1 :=
 (natural_codec_length k).trans (by have h:=index_le_denominator k;omega)

theorem seedWord_layout (A : MatrixCodec.Matrix) (k : ℕ) :
 seedWord A k=MatrixCodec.encode A++([false]++(natBits k++(natBits 0++(natBits 0++natBits 0)))) := rfl
theorem seedWord_eq_initial (A : MatrixCodec.Matrix) (k : ℕ) :
 seedWord A k=PaidScoredRecordUpdate.indexedInput k A (PellRationalSelection.initial k) := rfl
theorem seedWord_length (A : MatrixCodec.Matrix) (k : ℕ) :
 (seedWord A k).length=(originalInput A k).length+4 := by
 rw [seedWord_layout]
 simp only [originalInput,PaidPellScanOriginalInput.input,List.length_append,List.length_singleton,
  show (natBits 0).length=1 from rfl]
 omega
theorem seed_record_eq (A : MatrixCodec.Matrix) (k : ℕ) :
 PellScoredScanState.record k A (PellRationalSelection.initial k)=
 PaidRetainedIndexedScore.outputWord k (seedTriple k) false A := rfl

theorem enum_length_bound (k : ℕ) :
 (PellScoredScanState.pendingWord (PellRationalSelection.indices k)).length ≤
 enumWidth (PellGateParameters.denominator k) := by
 rw [PellScoredScanState.pendingWord,PaidPellIndexEnumeration.indices_output]
 exact PaidPellIndexEnumeration.output_length_bound _

theorem retained_budget_mono (P : PaidRetainedIndexedScore.Constants) (CIS ScoreCoef q : ℕ)
 {m n : ℕ} (h : m ≤ n) :
 PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef m q ≤
 PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef n q :=
 PaidScoredRecordUpdate.retained_budget_mono P CIS ScoreCoef q h

theorem seed_record_length_bound (A : MatrixCodec.Matrix) (k : ℕ) :
 (PellScoredScanState.record k A (PellRationalSelection.initial k)).length ≤
 seedRecordWidth (originalInput A k).length (PellGateParameters.denominator k) := by
 have hs:=PaidRetainedIndexedScore.score_length A k (seedTriple k) false
 have ho:=PaidRetainedIndexedScore.output_length_bound
  (PaidRetainedIndexedScore.input A false k (seedTriple k).1 (seedTriple k).2.1 (seedTriple k).2.2)
  (PaidRetainedIndexedScore.score k (seedTriple k) false A) (PellGateParameters.denominator k) hs
 change (PaidRetainedIndexedScore.outputWord k (seedTriple k) false A).length ≤
  PaidRetainedIndexedScore.outputWidth
   (PaidRetainedIndexedScore.input A false k (seedTriple k).1 (seedTriple k).2.1 (seedTriple k).2.2).length
   (PellGateParameters.denominator k) at ho
 have hin : PaidRetainedIndexedScore.input A false k (seedTriple k).1
  (seedTriple k).2.1 (seedTriple k).2.2=seedWord A k := rfl
 rw [hin,seedWord_length] at ho
 rw [seed_record_eq]
 exact ho

theorem initial_output_length_bound (A : MatrixCodec.Matrix) (k : ℕ) :
 (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length ≤
 outWidth (originalInput A k).length (PellGateParameters.denominator k) := by
 let n:=(originalInput A k).length
 let q:=PellGateParameters.denominator k
 obtain ⟨ha,hk⟩:=original_components A k
 have hr:=seed_record_length_bound A k
 change (PellScoredScanState.record k A (PellRationalSelection.initial k)).length ≤ seedRecordWidth n q at hr
 have hp:=enum_length_bound k
 change (PellScoredScanState.pendingWord (PellRationalSelection.indices k)).length ≤ enumWidth q at hp
 have hf:=PaidFramedPairPack.framed_length_bound (MatrixCodec.encode A)
 change _ ≤ outWidth n q
 simp only [PellScoredScanState.encode,PellScoredScanState.initial,List.length_append]
 unfold outWidth
 omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerBounds
