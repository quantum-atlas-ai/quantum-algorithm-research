import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitJoin
import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerObservedBounds
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

namespace Tests.MultivarNormFixedLedgerBitJoin
open QuantumAlgorithmResearch.MultivarNorm
open FixedLedgerBitJoin

example {α : Type} {n : ℕ} (w : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (xn : Words w next.value.arithmetic.work next.value.arithmetic.cells)
    (xc : Words w child.value.spine.arithmetic.work child.value.spine.arithmetic.cells)
    (xh : Words w head.arithmetic.work head.arithmetic.cells)
    (hw : next.value.arithmetic.work+child.value.spine.arithmetic.work+head.arithmetic.work < 2^w)
    (hc : next.value.arithmetic.cells+child.value.spine.arithmetic.cells+head.arithmetic.cells < 2^w) :
    (join w next child head xn xc xh hw hc).words.workBits =
      (LedgerBitAddition.merge3 w xn.workBits xc.workBits xh.workBits).value ∧
    (join w next child head xn xc xh hw hc).words.cellsBits =
      (LedgerBitAddition.merge3 w xn.cellsBits xc.cellsBits xh.cellsBits).value :=
  ⟨rfl,rfl⟩

example {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (xn : Words C.size next.value.arithmetic.work next.value.arithmetic.cells)
    (xc : Words C.size child.value.spine.arithmetic.work child.value.spine.arithmetic.cells)
    (xh : Words C.size head.arithmetic.work head.arithmetic.cells)
    (hw : FixedLedger.Merge3Bound C next.value.arithmetic.work
      child.value.spine.arithmetic.work head.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.value.arithmetic.cells
      child.value.spine.arithmetic.cells head.arithmetic.cells) :
    let out := joinCap C next child head xn xc xh hw hc
    out.observed = (CompactTailFixedLedger.join next child head).value ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.bitCells ≤ out.bitWork ∧ out.bitWork ≤ 80*(C.size+1)^2 :=
  joinCap_spec C next child head xn xc xh hw hc

/-- Consume the exact operand bounds at an actual recursive return. -/
example {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (Qatlib.Concepts.SdpDuality.StrongDuality.GaussianRationalTable r) k)
    (n : ℕ) (Y : Qatlib.Concepts.SdpDuality.StrongDuality.GaussianRationalTable r) (C : ℕ)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj (n+1) Y C C) :
    let next := CompactTailFixedLedger.step states hs letters hl A adj Y
    let child := CompactTailFixedLedger.runList states hs letters hl A adj n next.value.arithmetic.value
    let head := CompactTailObserved.tailAdd states hs Y child.value.spine.arithmetic.value.head
    ∀ (xn : Words C.size next.value.arithmetic.work next.value.arithmetic.cells)
      (xc : Words C.size child.value.spine.arithmetic.work child.value.spine.arithmetic.cells)
      (xh : Words C.size head.arithmetic.work head.arithmetic.cells),
    let out := joinCap C next child head xn xc xh h.2.1 h.2.2.1
    out.observed = (CompactTailFixedLedger.runList states hs letters hl A adj (n+1) Y).value ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.bitCells ≤ out.bitWork ∧ out.bitWork ≤ 80*(C.size+1)^2 := by
  dsimp only
  intro xn xc xh
  exact joinCap_spec C _ _ _ xn xc xh h.2.1 h.2.2.1

private def next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ) :=
  ⟨⟨⟨99,2,13⟩,fun _ => 3⟩,3⟩
private def child : FixedLedger.Observed (CompactTailObserved.SpineObserved ℕ 0) :=
  ⟨⟨⟨⟨⟨41,[],rfl⟩,7,3⟩,1,0⟩,fun _ => 5⟩,5⟩
private def head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ := ⟨⟨17,11,5⟩,fun _ => 11⟩

/-- Deliberately padded supplied words; the producer does not call Nat.bits. -/
private def xn : Words 6 2 13 :=
  ⟨[false,true,false,false,false,false],[true,false,true,true,false,false],
    by decide,by decide,rfl,rfl⟩
private def xc : Words 6 7 3 :=
  ⟨[true,true,true,false,false,false],[true,true,false,false,false,false],
    by decide,by decide,rfl,rfl⟩
private def xh : Words 6 11 5 :=
  ⟨[true,true,false,true,false,false],[true,false,true,false,false,false],
    by decide,by decide,rfl,rfl⟩

private def first : Result 6 ℕ 1 :=
  join 6 next child head xn xc xh (by decide) (by decide)

example : first.observed =
    ⟨⟨⟨⟨17,[41],rfl⟩,20,21⟩,2,1⟩,fun _ => 19⟩ ∧
    first.words.workBits = [false,false,true,false,true,false] ∧
    first.words.cellsBits = [true,false,true,false,true,false] := by
  exact ⟨rfl,rfl,rfl⟩

/-- The next actual join consumes first.words directly, with no re-encoding. -/
private def nextChild : FixedLedger.Observed (CompactTailObserved.SpineObserved ℕ 1) :=
  ⟨first.observed,12⟩
private def second : Result 6 ℕ 2 :=
  join 6 next nextChild head xn first.words xh (by decide) (by decide)

example : second.observed =
    ⟨⟨⟨⟨17,[17,41],rfl⟩,33,39⟩,3,2⟩,fun _ => 33⟩ ∧
    second.words.workBits = [true,false,false,false,false,true] ∧
    second.words.cellsBits = [true,true,true,false,false,true] := by
  exact ⟨rfl,rfl,rfl⟩

example : first.bitCells+second.bitCells ≤ first.bitWork+second.bitWork ∧
    first.bitWork+second.bitWork ≤ 160*(6+1)^2 := by
  have h₁ := join_spec 6 next child head xn xc xh (by decide) (by decide)
  have h₂ := join_spec 6 next nextChild head xn first.words xh (by decide) (by decide)
  constructor
  · exact Nat.add_le_add h₁.2.2.2.1 h₂.2.2.2.1
  · have h₁' := h₁.2.2.2.2
    have h₂' := h₂.2.2.2.2
    change first.bitWork ≤ 80*(6+1)^2 at h₁'
    change second.bitWork ≤ 80*(6+1)^2 at h₂'
    omega

private def zn : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ) := ⟨⟨⟨0,0,0⟩,0⟩,0⟩
private def zc : FixedLedger.Observed (CompactTailObserved.SpineObserved ℕ 0) :=
  ⟨⟨⟨⟨⟨0,[],rfl⟩,0,0⟩,1,0⟩,0⟩,0⟩
private def zh : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ := ⟨⟨0,0,0⟩,0⟩
private def zw : Words 0 0 0 := ⟨[],[],by decide,by decide,rfl,rfl⟩
private def zeroOut : Result 0 ℕ 1 :=
  joinCap 0 zn zc zh zw zw zw
    (FixedLedger.merge3_bound_of_total (by decide))
    (FixedLedger.merge3_bound_of_total (by decide))

example : zeroOut.words.workBits = [] ∧ zeroOut.words.cellsBits = [] ∧
    zeroOut.observed.spine.arithmetic.work = 0 ∧ zeroOut.observed.spine.arithmetic.cells = 0 ∧
    zeroOut.bitWork = 12 ∧ zeroOut.bitCells = 4 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms join_spec
#print axioms joinCap_spec

/-- A real carried Result, rather than manually summed independent ledgers. -/
private def seed : Result 6 ℕ 0 := ⟨child.value,xc,0,0⟩
private def countedFirst : Result 6 ℕ 1 :=
  joinChild 6 next seed head xn xh (by decide) (by decide)
private def countedSecond : Result 6 ℕ 2 :=
  joinChild 6 next countedFirst head xn xh (by decide) (by decide)

example : countedSecond.observed = second.observed ∧
    countedSecond.words.workBits = second.words.workBits ∧
    countedSecond.words.cellsBits = second.words.cellsBits ∧
    countedSecond.bitWork = first.bitWork+second.bitWork ∧
    countedSecond.bitCells = first.bitCells+second.bitCells := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example : countedSecond.bitCells ≤ countedSecond.bitWork ∧
    countedSecond.bitWork ≤ 80*2*(6+1)^2 := by
  have h₁ := joinChild_bound 6 next seed head xn xh (by decide) (by decide)
    (by decide) (by decide)
  exact joinChild_bound 6 next countedFirst head xn xh (by decide) (by decide) h₁.1 h₁.2

#print axioms joinChild_bound

end Tests.MultivarNormFixedLedgerBitJoin
