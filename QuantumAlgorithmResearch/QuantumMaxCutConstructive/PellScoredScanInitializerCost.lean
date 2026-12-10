import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanInitializer
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerBounds
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellEnumerationInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Full initializer costs in the original matrix/index input length and the
numerical Pell denominator. The three child clocks and all copies, literal
seeds, transfers and dynamic framing are charged; score data remain opaque. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerCost

structure Constants where
 H : ℕ
 Cden : ℕ
 Cenum : ℕ
 scoreP : PaidRetainedIndexedScore.Constants
 CIS : ℕ
 ScoreCoef : ℕ
 RetCoef : ℕ

abbrev outWidth := PellScoredScanInitializerBounds.outWidth
def denTime (P : Constants) (q : ℕ) : ℕ := P.Cden*PaidPellParameters.sizeBudget P.H q
def enumTime (P : Constants) (q : ℕ) : ℕ := P.Cenum*PaidPellEnumerationInput.enumerationSize q
def seedTime (P : Constants) (n q : ℕ) : ℕ :=
 P.RetCoef*PaidRetainedIndexedScore.sizeBudget P.scoreP P.CIS P.ScoreCoef
  (PellScoredScanInitializerBounds.seedWidth n) q
def sourceSize (P : Constants) (n q : ℕ) : ℕ :=
 10000000*(1+n)^3+1000000*(1+outWidth n q)^3+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (denTime P q)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*q+1) (enumTime P q)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PellScoredScanInitializerBounds.seedWidth n) (seedTime P n q)
def sizeBudget (P : Constants) (n q : ℕ) : ℕ :=
 (1+n)^2+sourceSize P n q+(1+outWidth n q)^2

theorem outWidth_mono (q : ℕ) {m n : ℕ} (h : m ≤ n) : outWidth m q ≤ outWidth n q := by
 unfold outWidth PellScoredScanInitializerBounds.outWidth
  PellScoredScanInitializerBounds.seedRecordWidth PellScoredScanInitializerBounds.seedWidth
  PaidRetainedIndexedScore.outputWidth IndexedScoreResources.outputWidth
 omega

theorem sizeBudget_n_mono (P : Constants) (q : ℕ) {m n : ℕ} (h : m ≤ n) :
 sizeBudget P m q ≤ sizeBudget P n q := by
 have ho:=outWidth_mono q h
 have hw : PellScoredScanInitializerBounds.seedWidth m ≤ PellScoredScanInitializerBounds.seedWidth n := by
  unfold PellScoredScanInitializerBounds.seedWidth
  omega
 have hs : seedTime P m q ≤ seedTime P n q :=
  Nat.mul_le_mul_left P.RetCoef
   (PellScoredScanInitializerBounds.retained_budget_mono P.scoreP P.CIS P.ScoreCoef q hw)
 unfold sizeBudget sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem seedWord_eq (A : MatrixCodec.Matrix) (k : ℕ) :
 PaidPellScanInitializer.seedWord A k=PellScoredScanInitializerBounds.seedWord A k := by
 simp only [PaidPellScanInitializer.seedWord,PaidPellScanInitializer.seedCoordinates,
  PaidIndexedScoreInputPack.outputWord,PellScoredScanInitializerBounds.seedWord,
  IndexedScoreResources.input,PaidIndexedSignedMatrix.input,PaidIndexedMatrixInput.input,
  PaidIndexedMatrixInput.tailWord,List.append_assoc]

theorem output_length_bound (A : MatrixCodec.Matrix) (k : ℕ) (pending seedRecord : Bits)
 (hp : pending.length ≤ PellScoredScanInitializerBounds.enumWidth (PellGateParameters.denominator k))
 (hs : seedRecord.length ≤ PellScoredScanInitializerBounds.seedRecordWidth
  (PaidPellScanInitializer.input A k).length (PellGateParameters.denominator k)) :
 (PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord pending).length ≤
 outWidth (PaidPellScanInitializer.input A k).length (PellGateParameters.denominator k) := by
 obtain ⟨ha,hk⟩:=PellScoredScanInitializerBounds.original_components A k
 change (MatrixCodec.encode A).length ≤ (PaidPellScanInitializer.input A k).length at ha
 change (natBits k).length ≤ (PaidPellScanInitializer.input A k).length at hk
 have h:=PaidPellScanStatePack.output_length_bound (MatrixCodec.encode A) (natBits k) seedRecord pending
 unfold outWidth PellScoredScanInitializerBounds.outWidth
 omega

theorem budget_bound (P : Constants) (A : MatrixCodec.Matrix) (k : ℕ)
 (qWord pending seedRecord : Bits)
 (hq : qWord.length ≤ 2*PellGateParameters.denominator k+1)
 (hp : pending.length ≤ PellScoredScanInitializerBounds.enumWidth (PellGateParameters.denominator k))
 (hs : seedRecord.length ≤ PellScoredScanInitializerBounds.seedRecordWidth
  (PaidPellScanInitializer.input A k).length (PellGateParameters.denominator k)) :
 let n:=(PaidPellScanInitializer.input A k).length
 let q:=PellGateParameters.denominator k
 PaidPellScanInitializer.budget A k qWord pending seedRecord (denTime P q) (enumTime P q) (seedTime P n q)
  ≤ sourceSize P n q := by
 let n:=(PaidPellScanInitializer.input A k).length
 let q:=PellGateParameters.denominator k
 change qWord.length ≤ 2*q+1 at hq
 change pending.length ≤ PellScoredScanInitializerBounds.enumWidth q at hp
 change seedRecord.length ≤ PellScoredScanInitializerBounds.seedRecordWidth n q at hs
 obtain ⟨ha,hk⟩:=PellScoredScanInitializerBounds.original_components A k
 change (MatrixCodec.encode A).length ≤ n at ha
 change (natBits k).length ≤ n at hk
 have hf : PaidPellScanOriginalInput.budget A k=100000*(1+n)^2 := rfl
 have hcopyK : PaidWordCopy.budget (natBits k) ≤100*(1+n)^2 :=
  (PaidWordCopy.budget_bound _).trans (by gcongr)
 have hcopyA : PaidWordCopy.budget (MatrixCodec.encode A) ≤100*(1+n)^2 :=
  (PaidWordCopy.budget_bound _).trans (by gcongr)
 have hd : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length (denTime P q) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (denTime P q) := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have he : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget qWord.length (enumTime P q) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*q+1) (enumTime P q) := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have hsw : (PaidPellScanInitializer.seedWord A k).length=
  PellScoredScanInitializerBounds.seedWidth n := by
  rw [seedWord_eq,PellScoredScanInitializerBounds.seedWord_length]
  rfl
 have hseed : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PaidPellScanInitializer.seedWord A k).length (seedTime P n q)=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PellScoredScanInitializerBounds.seedWidth n) (seedTime P n q) := by rw [hsw]
 have hpout : pending.length ≤ outWidth n q := by
  unfold outWidth PellScoredScanInitializerBounds.outWidth
  omega
 have hmove : 20*(1+pending.length)^2 ≤20*(1+outWidth n q)^2 := by gcongr
 have hi : PaidIndexedScoreInputPack.budget (MatrixCodec.encode A) (natBits k)
  PaidPellScanInitializer.seedCoordinates [false] ≤5000*(1+n)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  have hz : PaidPellScanInitializer.seedCoordinates.length=3 := rfl
  rw [hz,List.length_singleton]
  have hh : 1+(MatrixCodec.encode A).length+(natBits k).length+3+1 ≤5*(1+n) := by omega
  calc
   _ ≤200*(5*(1+n))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)
   _ =5000*(1+n)^2 := by ring
 have hpack : PaidPellScanStatePack.budget (MatrixCodec.encode A) (natBits k) seedRecord pending ≤
  100000*(1+outWidth n q)^3 := by
  unfold PaidPellScanStatePack.budget PaidPellScanStatePack.sizeBudget
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold outWidth PellScoredScanInitializerBounds.outWidth
  omega
 have h23 : (1+n)^2 ≤(1+n)^3 := Nat.pow_le_pow_right (by omega) (by decide)
 have ho23 : (1+outWidth n q)^2 ≤(1+outWidth n q)^3 :=
  Nat.pow_le_pow_right (by omega) (by decide)
 have hpos : 1 ≤(1+n)^3 := Nat.one_le_pow 3 _ (by omega)
 change PaidPellScanInitializer.budget A k qWord pending seedRecord
  (denTime P q) (enumTime P q) (seedTime P n q) ≤ sourceSize P n q
 unfold PaidPellScanInitializer.budget
 rw [hf,hseed]
 change _ ≤10000000*(1+n)^3+1000000*(1+outWidth n q)^3+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (denTime P q)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*q+1) (enumTime P q)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PellScoredScanInitializerBounds.seedWidth n) (seedTime P n q)
 omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerCost
