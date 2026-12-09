import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual construction of the original full initial scan State from the sole
matrix codec and precision field. All three child machines are selected inside
the theorem, before all original inputs, and their full fees are retained. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerResources

private theorem raw_machine {qD qE qS : ℕ}
 (D : TM0.Machine Symbol (Fin (qD+1))) (E : TM0.Machine Symbol (Fin (qE+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) :
 ∃ (states : ℕ) (M : TM0.Machine Symbol (Fin (states+1))) (coef : ℕ),0<coef ∧
 ∀ (P : PellScoredScanInitializerCost.Constants) (A : MatrixCodec.Matrix) (k : ℕ)
 (qWord pending seedRecord : Bits),
 let n:=(PaidPellScanInitializer.input A k).length
 let q:=PellGateParameters.denominator k
 qWord.length≤2*q+1 → pending.length≤PellScoredScanInitializerBounds.enumWidth q →
 seedRecord.length≤PellScoredScanInitializerBounds.seedRecordWidth n q →
 Runs D (natBits k) qWord (PellScoredScanInitializerCost.denTime P q) (PellScoredScanInitializerCost.denTime P q) →
 Runs E qWord pending (PellScoredScanInitializerCost.enumTime P q) (PellScoredScanInitializerCost.enumTime P q) →
 Runs S (PaidPellScanInitializer.seedWord A k) seedRecord
  (PellScoredScanInitializerCost.seedTime P n q) (PellScoredScanInitializerCost.seedTime P n q) →
 Runs M (PaidPellScanInitializer.input A k)
  (PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord pending)
  (coef*PellScoredScanInitializerCost.sizeBudget P n q) (coef*PellScoredScanInitializerCost.sizeBudget P n q) := by
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidPellScanInitializer.program D E S)
  PaidPellScanInitializer.rawSlot PaidPellScanInitializer.outputSlot
 refine ⟨states,M,coef,hcoef,?_⟩
 intro P A k qWord pending seedRecord
 dsimp only
 intro hq hp hs hD hE hS
 let word:=PaidPellScanInitializer.input A k
 let n:=word.length
 let q:=PellGateParameters.denominator k
 let out:=PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord pending
 obtain ⟨ticks,hr,hcost⟩:=PaidPellScanInitializer.source_exec D E S A k qWord pending seedRecord
  (PellScoredScanInitializerCost.denTime P q) (PellScoredScanInitializerCost.enumTime P q)
  (PellScoredScanInitializerCost.seedTime P n q) hD hE hS
 have h:=hM word out ticks default hr
 have hb:=PellScoredScanInitializerCost.budget_bound P A k qWord pending seedRecord hq hp hs
 change PaidPellScanInitializer.budget A k qWord pending seedRecord
  (PellScoredScanInitializerCost.denTime P q) (PellScoredScanInitializerCost.enumTime P q)
  (PellScoredScanInitializerCost.seedTime P n q)≤PellScoredScanInitializerCost.sourceSize P n q at hb
 have ho:=PellScoredScanInitializerCost.output_length_bound A k pending seedRecord hp hs
 change out.length≤PellScoredScanInitializerBounds.outWidth n q at ho
 have hf : (1+n)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellScanInitializer.program D E S) ticks
  (TM2.init PaidPellScanInitializer.rawSlot word.reverse)+(1+out.length)^2≤
  PellScoredScanInitializerCost.sizeBudget P n q := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellScanInitializer.program D E S) ticks
   (TM2.init PaidPellScanInitializer.rawSlot word.reverse)≤PaidPellScanInitializer.budget A k qWord pending seedRecord
    (PellScoredScanInitializerCost.denTime P q) (PellScoredScanInitializerCost.enumTime P q)
    (PellScoredScanInitializerCost.seedTime P n q) at hcost
  have hsquare:=Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
  change _≤(1+n)^2+PellScoredScanInitializerCost.sourceSize P n q+
   (1+PellScoredScanInitializerBounds.outWidth n q)^2
  exact Nat.add_le_add (Nat.add_le_add_left (hcost.trans hb) _) hsquare
 exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

/-- No denominator, binary parameter header, enumeration, seed word, score,
cache, prepared State, decoded bank or child execution is an input. -/
theorem raw_initial_state :
 ∃ (states : ℕ) (P : PellScoredScanInitializerCost.Constants) (coef : ℕ)
  (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix),
 Runs M (PaidPellScanInitializer.input A k) (PellScoredScanState.encode k A (PellScoredScanState.initial k))
  (coef*PellScoredScanInitializerCost.sizeBudget P (PaidPellScanInitializer.input A k).length (PellGateParameters.denominator k))
  (coef*PellScoredScanInitializerCost.sizeBudget P (PaidPellScanInitializer.input A k).length (PellGateParameters.denominator k)) := by
 obtain ⟨qD,H,Cden,D,hH,hCden,hD⟩:=PaidPellParameters.raw_denominator
 obtain ⟨qE,Cenum,E,hCenum,hE⟩:=PaidPellEnumerationInput.raw_enumeration
 obtain ⟨qS,scoreP,CIS,ScoreCoef,RetCoef,S,hCIS,hScoreCoef,hRet,hS⟩:=PaidRetainedIndexedScore.raw_scored_input
 obtain ⟨states,M,coef,hcoef,hM⟩:=raw_machine D E S
 let P : PellScoredScanInitializerCost.Constants:=⟨H,Cden,Cenum,scoreP,CIS,ScoreCoef,RetCoef⟩
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k A
 let n:=(PaidPellScanInitializer.input A k).length
 let q:=PellGateParameters.denominator k
 let qWord:=natBits q
 let pending:=PaidPellIndexEnumeration.naturalOutput q
 let seedRecord:=PaidRetainedIndexedScore.outputWord k (PellScoredScanInitializerBounds.seedTriple k) false A
 have hq : qWord.length≤2*q+1:=PellScoredScanInitializerBounds.natural_codec_length q
 have hp : pending.length≤PellScoredScanInitializerBounds.enumWidth q:=PaidPellIndexEnumeration.output_length_bound q
 have hs : seedRecord.length≤PellScoredScanInitializerBounds.seedRecordWidth n q := by
  have h:=PellScoredScanInitializerBounds.seed_record_length_bound A k
  rw [PellScoredScanInitializerBounds.seed_record_eq] at h
  exact h
 have hd0:=Nat.mul_le_mul_left Cden (PellScoredScanInitializerBounds.denominator_budget_bound H k)
 have hd : Runs D (natBits k) qWord (PellScoredScanInitializerCost.denTime P q)
  (PellScoredScanInitializerCost.denTime P q) := runs_mono (hD k) hd0 hd0
 have he : Runs E qWord pending (PellScoredScanInitializerCost.enumTime P q)
  (PellScoredScanInitializerCost.enumTime P q) := hE q
 have hin : PaidRetainedIndexedScore.input A false k (PellScoredScanInitializerBounds.seedTriple k).1
  (PellScoredScanInitializerBounds.seedTriple k).2.1 (PellScoredScanInitializerBounds.seedTriple k).2.2=
  PaidPellScanInitializer.seedWord A k := by
  rw [PellScoredScanInitializerCost.seedWord_eq]
  rfl
 have hl : (PaidRetainedIndexedScore.input A false k (PellScoredScanInitializerBounds.seedTriple k).1
  (PellScoredScanInitializerBounds.seedTriple k).2.1 (PellScoredScanInitializerBounds.seedTriple k).2.2).length≤
  PellScoredScanInitializerBounds.seedWidth n := by
  rw [hin,PellScoredScanInitializerCost.seedWord_eq,PellScoredScanInitializerBounds.seedWord_length]
  exact Nat.le_refl _
 have ht:=Nat.mul_le_mul_left RetCoef
  (PellScoredScanInitializerBounds.retained_budget_mono scoreP CIS ScoreCoef q hl)
 have hr0:=runs_mono (hS k (PellScoredScanInitializerBounds.seedTriple k) false A) ht ht
 have hr : Runs S (PaidPellScanInitializer.seedWord A k) seedRecord
  (PellScoredScanInitializerCost.seedTime P n q) (PellScoredScanInitializerCost.seedTime P n q) := by
  dsimp only [seedRecord,PellScoredScanInitializerCost.seedTime,P]
  simpa only [hin] using hr0
 have h:=hM P A k qWord pending seedRecord hq hp hs hd he hr
 have hout : PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord pending=
  PellScoredScanState.encode k A (PellScoredScanState.initial k) := by
  change framed (MatrixCodec.encode A)++(natBits k++(seedRecord++pending))=
   framed (MatrixCodec.encode A)++(natBits k++
    (PellScoredScanState.record k A (PellRationalSelection.initial k)++
     PellScoredScanState.pendingWord (PellRationalSelection.indices k)))
  rw [PellScoredScanInitializerBounds.seed_record_eq,PellScoredScanState.pendingWord,
   PaidPellIndexEnumeration.indices_output]
 rw [hout] at h
 exact h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerResources
