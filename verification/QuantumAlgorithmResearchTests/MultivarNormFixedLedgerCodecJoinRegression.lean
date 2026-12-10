import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecJoin
import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerObservedBounds
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

namespace Tests.MultivarNormFixedLedgerCodecJoin
open QuantumAlgorithmResearch.MultivarNorm
open FixedLedgerCodecJoin

private theorem enc0 : BinomialStructural.encode 0 = ⟨[],1,0⟩ := by
  rw [BinomialStructural.encode,dite_eq_left rfl]

private theorem enc1 : BinomialStructural.encode 1 = ⟨[true],8,1⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc0]

private theorem enc2 : BinomialStructural.encode 2 = ⟨[false,true],18,2⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc1]
  all_goals decide

private theorem enc3 : BinomialStructural.encode 3 = ⟨[true,true],18,2⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc1]
  all_goals decide

private theorem enc4 : BinomialStructural.encode 4 = ⟨[false,false,true],31,3⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc2]
  all_goals decide

private theorem enc5 : BinomialStructural.encode 5 = ⟨[true,false,true],31,3⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc2]
  all_goals decide

private theorem enc6 : BinomialStructural.encode 6 = ⟨[false,true,true],31,3⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc3]
  all_goals decide

private theorem enc8 : BinomialStructural.encode 8 = ⟨[false,false,false,true],47,4⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc4]
  all_goals decide

private theorem enc11 : BinomialStructural.encode 11 = ⟨[true,true,false,true],47,4⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc5]
  all_goals decide

private theorem enc13 : BinomialStructural.encode 13 = ⟨[true,false,true,true],47,4⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc6]
  all_goals decide

/-- Consume the existing actual-return cap, with no fresh numeric hypothesis. -/
example {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (Qatlib.Concepts.SdpDuality.StrongDuality.GaussianRationalTable r) k)
    (n : ℕ) (Y : Qatlib.Concepts.SdpDuality.StrongDuality.GaussianRationalTable r) (C : ℕ)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj (n+1) Y C C) :
    let next := CompactTailFixedLedger.step states hs letters hl A adj Y
    let child := CompactTailFixedLedger.runList states hs letters hl A adj n next.value.arithmetic.value
    let head := CompactTailObserved.tailAdd states hs Y child.value.spine.arithmetic.value.head
    ∀ (xc : FixedLedgerBitJoin.Words C.size child.value.spine.arithmetic.work
      child.value.spine.arithmetic.cells),
    let seed : Result C.size _ n := ⟨⟨child.value,xc,0,0⟩,0,0⟩
    let out := join C next seed head h.2.1 h.2.2.1
    out.bits.observed = (CompactTailFixedLedger.runList states hs letters hl A adj (n+1) Y).value ∧
    out.work ≤ 140*(C.size+1)^2 := by
  dsimp only
  intro xc
  have h' := join_spec C _ (⟨⟨_,xc,0,0⟩,0,0⟩ : Result C.size _ n) _
    h.2.1 h.2.2.1 (by exact Nat.le_refl 0)
  exact ⟨h'.1,by simpa only [Result.work,Nat.zero_add] using h'.2.2.2.2.2⟩

/-- The encoder emits significant bits only; the merge supplies fixed width. -/
example : (encodePair 15 2 8 (by decide) (by decide)).value.workBits = [false,true] ∧
    (encodePair 15 2 8 (by decide) (by decide)).value.cellsBits = [false,false,false,true] ∧
    (encodePair 15 2 8 (by decide) (by decide)).work = 65 ∧
    (encodePair 15 2 8 (by decide) (by decide)).cells = 6 := by
  simp only [encodePair,enc2,enc8]
  all_goals decide

/-- Equal decoded values do not erase visits to redundant high zero bits. -/
example : (BinomialStructural.decode []).value = 0 ∧
    (BinomialStructural.decode []).work = 1 ∧
    (BinomialStructural.decode [false,false,false,false]).value = 0 ∧
    (BinomialStructural.decode [false,false,false,false]).work = 13 ∧
    (BinomialStructural.decode [false,false,false,false]).cells = 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ) :=
  ⟨⟨⟨99,2,13⟩,fun _ => 3⟩,3⟩
private def head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ := ⟨⟨17,11,5⟩,fun _ => 11⟩
private def seed : Result 5 ℕ 0 :=
  ⟨⟨⟨⟨⟨⟨41,[],rfl⟩,7,3⟩,1,0⟩,fun _ => 5⟩,
    ⟨[true,true,true,false,false],[true,true,false,false,false],
      by decide,by decide,rfl,rfl⟩,0,0⟩,0,0⟩
private def first : Result 5 ℕ 1 :=
  join 31 next seed head
    (FixedLedger.merge3_bound_of_total (by decide))
    (FixedLedger.merge3_bound_of_total (by decide))

example : first.bits.observed =
    ⟨⟨⟨⟨17,[41],rfl⟩,20,21⟩,2,1⟩,fun _ => 19⟩ ∧
    first.bits.words.workBits = [false,false,true,false,true] ∧
    first.bits.words.cellsBits = [true,false,true,false,true] ∧
    first.codecWork = 223 ∧ first.codecCells = 13 := by
  simp only [first,next,seed,head,join,encodePair,enc2,enc5,enc11,enc13]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def next₂ : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ) :=
  ⟨⟨⟨77,1,2⟩,fun _ => 7⟩,7⟩
private def head₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ := ⟨⟨23,3,4⟩,fun _ => 13⟩
/-- This call consumes first itself, including its saved words and prior fees. -/
private def second : Result 5 ℕ 2 :=
  join 31 next₂ first head₂
    (FixedLedger.merge3_bound_of_total (by
      simp only [first,next,seed,head,join,encodePair,enc2,enc5,enc11,enc13]
      decide))
    (FixedLedger.merge3_bound_of_total (by
      simp only [first,next,seed,head,join,encodePair,enc2,enc5,enc11,enc13]
      decide))

example : second.bits.observed =
    ⟨⟨⟨⟨23,[17,41],rfl⟩,24,27⟩,3,2⟩,fun _ => 39⟩ ∧
    second.bits.words.workBits = [false,false,false,true,true] ∧
    second.bits.words.cellsBits = [true,true,false,true,true] ∧
    second.codecWork = 378 ∧ second.codecCells = 21 := by
  simp only [second,first,next,next₂,seed,head,head₂,join,encodePair,enc1,enc2,enc3,enc4,enc5,enc11,enc13]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example : second.cells ≤ second.work ∧ second.work ≤ 140*2*(5+1)^2 := by
  have h₁ := join_bound 31 next seed head
    (FixedLedger.merge3_bound_of_total (by decide))
    (FixedLedger.merge3_bound_of_total (by decide)) (by decide) (by decide)
  exact join_bound 31 next₂ first head₂
    (FixedLedger.merge3_bound_of_total (by
      simp only [first,next,seed,head,join,encodePair,enc2,enc5,enc11,enc13]
      decide))
    (FixedLedger.merge3_bound_of_total (by
      simp only [first,next,seed,head,join,encodePair,enc2,enc5,enc11,enc13]
      decide)) h₁.1 h₁.2

private def zn : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ) := ⟨⟨⟨0,0,0⟩,0⟩,0⟩
private def zh : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ := ⟨⟨0,0,0⟩,0⟩
private def zs : Result 0 ℕ 0 :=
  ⟨⟨⟨⟨⟨⟨0,[],rfl⟩,0,0⟩,1,0⟩,0⟩,
    ⟨[],[],by decide,by decide,rfl,rfl⟩,0,0⟩,0,0⟩
private def zfirst : Result 0 ℕ 1 :=
  join 0 zn zs zh (FixedLedger.merge3_bound_of_total (by decide))
    (FixedLedger.merge3_bound_of_total (by decide))
private def zsecond : Result 0 ℕ 2 :=
  join 0 zn zfirst zh (FixedLedger.merge3_bound_of_total (by decide))
    (FixedLedger.merge3_bound_of_total (by decide))

example : zfirst.work = 18 ∧ zfirst.cells = 4 ∧
    zsecond.work = 36 ∧ zsecond.cells = 8 ∧ zsecond.codecWork = 12 ∧
    zsecond.bits.words.workBits = [] ∧ zsecond.bits.words.cellsBits = [] := by
  simp only [zsecond,zfirst,zn,zs,zh,Result.work,Result.cells,join,encodePair,enc0]
  all_goals decide

#print axioms encodePair_spec
#print axioms join_spec
#print axioms join_bound

end Tests.MultivarNormFixedLedgerCodecJoin
