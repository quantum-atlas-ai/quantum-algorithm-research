module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecJoin
public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerObservedBounds

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Actual recursive returns with paid boundary conversions

Each nonzero branch calls the codec join once and inherits the child's saved
words and costs once. The reference producer occurs only in propositions.
The ledger prices return bit kernels and boundary codecs under their source
tariffs; arithmetic producers, control, and live space remain separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecRun
set_option backward.isDefEq.respectTransparency false
-- Nested dependent codec records require a deeper kernel reduction in Lean 4.35.
set_option maxRecDepth 4096

open GaussianTraversal CompactTailShared

structure Result (w : ℕ) (α : Type) (n : ℕ) where
  paid : FixedLedgerCodecJoin.Result w α n
  /-- Compatibility count of logical add positions, not a native addition tariff. -/
  fixedAdds : ℕ

def Result.toFixed {w n : ℕ} {α : Type} (out : Result w α n) :
    FixedLedger.Observed (CompactTailObserved.SpineObserved α n) :=
  ⟨out.paid.bits.observed,out.fixedAdds⟩

def zero {r : ℕ} (w : ℕ) : Result w (GaussianRationalTable r) 0 :=
  let observed : CompactTailObserved.SpineObserved (GaussianRationalTable r) 0 :=
    ⟨⟨⟨⟨gaussianRationalTable 0,[],rfl⟩,0,0⟩,1,0⟩,0⟩
  ⟨⟨⟨observed,⟨[],[],Nat.zero_le _,Nat.zero_le _,rfl,rfl⟩,0,0⟩,0,0⟩,0⟩

def Invariant {α : Type} (C n : ℕ)
    (reference : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (out : Result C.size α n) : Prop :=
  out.toFixed = reference ∧
    out.paid.bits.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.bits.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.cells ≤ out.paid.work ∧
    out.paid.work ≤ 140*n*(C.size+1)^2 ∧
    out.paid.codecWork ≤ 60*n*(C.size+1)^2

private theorem observed_ext {α : Type} {x y : FixedLedger.Observed α}
    (hv : x.value = y.value) (ha : x.adds = y.adds) : x = y := by
  cases x
  cases y
  simp_all

/-- Actual codecs are executed inside each return; no external word supply is needed. -/
def runList {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → (Y : GaussianRationalTable r) →
    CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C →
    {out : Result C.size (GaussianRationalTable r) n //
      Invariant C n (CompactTailFixedLedger.runList states hs letters hl A adj n Y) out}
  | 0, _, _ => ⟨zero C.size,rfl,rfl,rfl,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
  | n+1, Y, h =>
    -- One paid return consumes an abstract checked child, keeping its proof opaque to recursion.
    let joinStep {k r : ℕ} (C : ℕ)
        (states : List (Fin r)) (hs : states = List.finRange r)
        (letters : List (Fin k)) (hl : letters = List.finRange k)
        (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
        (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj (n+1) Y C C)
        (child : {out : Result C.size (GaussianRationalTable r) n //
          Invariant C n (CompactTailFixedLedger.runList states hs letters hl A adj n
            (CompactTailFixedLedger.step states hs letters hl A adj Y).value.arithmetic.value) out}) :
        {out : Result C.size (GaussianRationalTable r) (n+1) //
          Invariant C (n+1) (CompactTailFixedLedger.runList states hs letters hl A adj (n+1) Y) out} :=
      let next := CompactTailFixedLedger.step states hs letters hl A adj Y
      let head := CompactTailObserved.tailAdd states hs Y
        child.val.paid.bits.observed.spine.arithmetic.value.head
      have hv : child.val.paid.bits.observed =
          (CompactTailFixedLedger.runList states hs letters hl A adj n next.value.arithmetic.value).value :=
        congrArg FixedLedger.Observed.value child.property.1
      have hw : FixedLedger.Merge3Bound C next.value.arithmetic.work
          child.val.paid.bits.observed.spine.arithmetic.work head.arithmetic.work := by
        simpa only [head,hv] using h.2.1
      have hc : FixedLedger.Merge3Bound C next.value.arithmetic.cells
          child.val.paid.bits.observed.spine.arithmetic.cells head.arithmetic.cells := by
        simpa only [head,hv] using h.2.2.1
      let joined := FixedLedgerCodecJoin.join C next child.val.paid head hw hc
      let out : Result C.size (GaussianRationalTable r) (n+1) :=
        ⟨joined,next.adds+child.val.fixedAdds+4⟩
      have hj := FixedLedgerCodecJoin.join_spec C next child.val.paid head hw hc
        child.property.2.2.2.1
      have hb := FixedLedgerCodecJoin.join_bound C next child.val.paid head hw hc
        child.property.2.2.2.1 child.property.2.2.2.2.1
      have hf : out.toFixed = CompactTailFixedLedger.join next child.val.toFixed head := by
        apply observed_ext
        · exact hj.1
        · exact (CompactTailFixedLedger.join_adds next child.val.toFixed head).symm
      ⟨out,by
        rw [hf,child.property.1]
        dsimp only [head]
        rw [hv]
        rfl,
      by simpa using hj.2.1,
      by simpa using hj.2.2.1,
      hb.1,hb.2,by
        change joined.codecWork ≤ 60*(n+1)*(C.size+1)^2
        calc
          joined.codecWork ≤ child.val.paid.codecWork+60*(C.size+1)^2 := hj.2.2.2.2.1
          _ ≤ 60*n*(C.size+1)^2+60*(C.size+1)^2 :=
            Nat.add_le_add_right child.property.2.2.2.2.2 _
          _ = 60*(n+1)*(C.size+1)^2 := by ring⟩
    joinStep C states hs letters hl A adj n Y h
      (runList C states hs letters hl A adj n
        (CompactTailFixedLedger.step states hs letters hl A adj Y).value.arithmetic.value h.2.2.2)

theorem runList_spec {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    Invariant C n (CompactTailFixedLedger.runList states hs letters hl A adj n Y)
      (runList C states hs letters hl A adj n Y h).val :=
  (runList C states hs letters hl A adj n Y h).property

theorem runList_fixedAdds {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    (runList C states hs letters hl A adj n Y h).val.fixedAdds = 8*n := by
  have he := congrArg FixedLedger.Observed.adds
    (runList C states hs letters hl A adj n Y h).property.1
  exact he.trans (CompactTailFixedLedger.runList_adds states hs letters hl A adj n Y)

end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecRun
