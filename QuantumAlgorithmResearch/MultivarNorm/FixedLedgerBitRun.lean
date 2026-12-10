module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitJoin
public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerObservedBounds
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Persistent bit words along the actual recursive return path

The supplier is executed only for saved next/head ledgers. Its cost and output
decoding are outside the return-kernel ledger. The reference run occurs only
in propositions; recursive compatibility proofs are erased.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitRun

open GaussianTraversal CompactTailShared

abbrev WordSupply (C : ℕ) :=
  (work cells : ℕ) → work ≤ C → cells ≤ C → FixedLedgerBitJoin.Words C.size work cells

/-- Executed boundary encoding, outside the return-kernel cost ledger. -/
def canonicalSupply (C : ℕ) : WordSupply C :=
  fun work cells hw hc =>
    ⟨work.bits,cells.bits,
      by rw [Nat.size_eq_bits_len]; exact Nat.size_le_size hw,
      by rw [Nat.size_eq_bits_len]; exact Nat.size_le_size hc,
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits work,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits cells⟩

structure Request (w work cells : ℕ) where
  words : FixedLedgerBitJoin.Words w work cells
  calls : ℕ

def request {C : ℕ} (supply : WordSupply C) (work cells : ℕ)
    (hw : work ≤ C) (hc : cells ≤ C) : Request C.size work cells :=
  ⟨supply work cells hw hc,1⟩

structure Result (w : ℕ) (α : Type) (n : ℕ) where
  bits : FixedLedgerBitJoin.Result w α n
  /-- Compatibility count of logical add positions, not a native Nat.add tariff. -/
  fixedAdds : ℕ
  /-- Request entrances, each supplying one work/cells word pair. -/
  wordRequests : ℕ

def Result.toFixed {w n : ℕ} {α : Type} (out : Result w α n) :
    FixedLedger.Observed (CompactTailObserved.SpineObserved α n) :=
  ⟨out.bits.observed,out.fixedAdds⟩

def zero {r : ℕ} (w : ℕ) : Result w (GaussianRationalTable r) 0 :=
  let observed : CompactTailObserved.SpineObserved (GaussianRationalTable r) 0 :=
    ⟨⟨⟨⟨gaussianRationalTable 0,[],rfl⟩,0,0⟩,1,0⟩,0⟩
  ⟨⟨observed,⟨[],[],Nat.zero_le _,Nat.zero_le _,rfl,rfl⟩,0,0⟩,0,0⟩

def Invariant {α : Type} (C n : ℕ)
    (reference : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (out : Result C.size α n) : Prop :=
  out.toFixed = reference ∧ out.wordRequests = 2*n ∧
    out.bits.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.bits.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.bits.bitCells ≤ out.bits.bitWork ∧ out.bits.bitWork ≤ 80*n*(C.size+1)^2

private theorem observed_ext {α : Type} {x y : FixedLedger.Observed α}
    (hv : x.value = y.value) (ha : x.adds = y.adds) : x = y := by
  cases x
  cases y
  simp_all

/-- Every recursive call returns its actual words and proved compatibility. -/
def runList {k r : ℕ} (C : ℕ) (supply : WordSupply C)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → (Y : GaussianRationalTable r) →
    CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C →
    {out : Result C.size (GaussianRationalTable r) n //
      Invariant C n (CompactTailFixedLedger.runList states hs letters hl A adj n Y) out}
  | 0, _, _ => ⟨zero C.size,rfl,rfl,rfl,rfl,Nat.le_refl _,Nat.zero_le _⟩
  | n+1, Y, h =>
    -- Join a saved step to an abstract checked child before forming the recursion.
    let joinStep {k r : ℕ} (C : ℕ) (supply : WordSupply C)
        (states : List (Fin r)) (hs : states = List.finRange r)
        (letters : List (Fin k)) (hl : letters = List.finRange k)
        (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
        (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj (n+1) Y C C)
        (next : FixedLedger.Observed
          (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (GaussianRationalTable r)))
        (hn : next = CompactTailFixedLedger.step states hs letters hl A adj Y)
        (child : {out : Result C.size (GaussianRationalTable r) n //
          Invariant C n (CompactTailFixedLedger.runList states hs letters hl A adj n
            next.value.arithmetic.value) out}) :
        {out : Result C.size (GaussianRationalTable r) (n+1) //
          Invariant C (n+1) (CompactTailFixedLedger.runList states hs letters hl A adj (n+1) Y) out} :=
        let head := CompactTailObserved.tailAdd states hs Y
          child.val.bits.observed.spine.arithmetic.value.head
        have hv : child.val.bits.observed =
            (CompactTailFixedLedger.runList states hs letters hl A adj n next.value.arithmetic.value).value :=
          congrArg FixedLedger.Observed.value child.property.1
        have hw : FixedLedger.Merge3Bound C next.value.arithmetic.work
            child.val.bits.observed.spine.arithmetic.work head.arithmetic.work := by
          simpa only [head,hv,hn] using h.2.1
        have hc : FixedLedger.Merge3Bound C next.value.arithmetic.cells
            child.val.bits.observed.spine.arithmetic.cells head.arithmetic.cells := by
          simpa only [head,hv,hn] using h.2.2.1
        have hw' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hw
        have hc' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hc
        let xn := request supply next.value.arithmetic.work next.value.arithmetic.cells
          hw'.1.1 hc'.1.1
        let xh := request supply head.arithmetic.work head.arithmetic.cells
          hw'.2.2.1.1 hc'.2.2.1.1
        have gw := hw'.2.2.2.2.1.trans_lt (Nat.lt_size_self C)
        have gc := hc'.2.2.2.2.1.trans_lt (Nat.lt_size_self C)
        let joined := FixedLedgerBitJoin.joinChild C.size next child.val.bits head xn.words xh.words gw gc
        let out : Result C.size (GaussianRationalTable r) (n+1) :=
          ⟨joined,next.adds+child.val.fixedAdds+4,child.val.wordRequests+xn.calls+xh.calls⟩
        have hj := FixedLedgerBitJoin.joinChild_spec C.size next child.val.bits head xn.words xh.words gw gc
          child.property.2.2.2.2.1
        have hb := FixedLedgerBitJoin.joinChild_bound C.size next child.val.bits head xn.words xh.words gw gc
          child.property.2.2.2.2.1 child.property.2.2.2.2.2
        have hf : out.toFixed = CompactTailFixedLedger.join next child.val.toFixed head := by
          apply observed_ext
          · exact hj.1
          · exact (CompactTailFixedLedger.join_adds next child.val.toFixed head).symm
        ⟨out,by
          rw [hf,child.property.1]
          dsimp only [head]
          rw [hv,hn]
          rfl,
        by
          change child.val.wordRequests+1+1 = 2*(n+1)
          rw [child.property.2.1]
          omega,
        by simpa using hj.2.1,
        by simpa using hj.2.2.1,
        hb.1,hb.2⟩
    let next := CompactTailFixedLedger.step states hs letters hl A adj Y
    joinStep C supply states hs letters hl A adj n Y h next rfl
      (runList C supply states hs letters hl A adj n next.value.arithmetic.value h.2.2.2)

theorem runList_spec {k r : ℕ} (C : ℕ) (supply : WordSupply C)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    Invariant C n (CompactTailFixedLedger.runList states hs letters hl A adj n Y)
      (runList C supply states hs letters hl A adj n Y h).val :=
  (runList C supply states hs letters hl A adj n Y h).property

theorem runList_fixedAdds {k r : ℕ} (C : ℕ) (supply : WordSupply C)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    (runList C supply states hs letters hl A adj n Y h).val.fixedAdds = 8*n := by
  have he := congrArg FixedLedger.Observed.adds
    (runList C supply states hs letters hl A adj n Y h).property.1
  exact he.trans (CompactTailFixedLedger.runList_adds states hs letters hl A adj n Y)

end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitRun
