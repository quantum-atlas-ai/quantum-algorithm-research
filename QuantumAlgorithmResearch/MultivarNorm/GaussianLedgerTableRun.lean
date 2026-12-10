module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerStepJoin
public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerPaidStep

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Recursive execution with paid saved-fold step tables

Each left/product/letter producer and recursive child execute once. The return encodes only head;
its result already includes both saved fee records. Old cap proofs are erased.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerTableRun

open GaussianTraversal CompactTailShared
open FixedLedgerCodecRun (Result zero)

def Invariant {α : Type} (k r C n : ℕ)
    (reference : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (out : Result C.size α n) : Prop :=
  out.toFixed = reference ∧
    out.paid.bits.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.bits.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.cells ≤ out.paid.work ∧
    out.paid.work ≤ (GaussianLedgerStepTables.tableFactor k r+280)*n*(C.size+1)^2 ∧
    out.paid.codecWork ≤ (GaussianLedgerStepTables.tableFactor k r+120)*n*(C.size+1)^2

private theorem observed_ext {α : Type} {x y : FixedLedger.Observed α}
    (hv : x.value = y.value) (ha : x.adds = y.adds) : x = y := by
  cases x
  cases y
  simp_all

/-- Execute each saved-fold step and recursive child once, retaining the paid tables. -/
def runList {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → (Y : GaussianRationalTable r) →
    CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C →
    {out : Result C.size (GaussianRationalTable r) n //
      Invariant k r C n (CompactTailFixedLedger.runList states hs letters hl A adj n Y) out}
  | 0, _, _ => ⟨zero C.size,rfl,rfl,rfl,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
  | n+1, Y, h =>
    -- Join a saved table-producing step to an abstract checked recursive child.
    let joinStep {k r : ℕ} (C : ℕ)
        (states : List (Fin r)) (hs : states = List.finRange r)
        (letters : List (Fin k)) (hl : letters = List.finRange k)
        (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
        (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj (n+1) Y C C)
        (next : FixedLedgerCodecStep.StepResult C.size (GaussianRationalTable r))
        (hn : next.observed = CompactTailFixedLedger.step states hs letters hl A adj Y)
        (hnext : next.cells ≤ next.work)
        (hwork : next.work ≤ (GaussianLedgerStepTables.tableFactor k r+160)*(C.size+1)^2)
        (hcodec : next.ledger.codecWork ≤ (GaussianLedgerStepTables.tableFactor k r+80)*(C.size+1)^2)
        (child : {out : Result C.size (GaussianRationalTable r) n //
          Invariant k r C n (CompactTailFixedLedger.runList states hs letters hl A adj n
            next.observed.value.arithmetic.value) out}) :
        {out : Result C.size (GaussianRationalTable r) (n+1) //
          Invariant k r C (n+1) (CompactTailFixedLedger.runList states hs letters hl A adj (n+1) Y) out} :=
        let head := CompactTailObserved.tailAdd states hs Y
          child.val.paid.bits.observed.spine.arithmetic.value.head
        have hv : child.val.paid.bits.observed =
            (CompactTailFixedLedger.runList states hs letters hl A adj n
              next.observed.value.arithmetic.value).value :=
          congrArg FixedLedger.Observed.value child.property.1
        have hw : FixedLedger.Merge3Bound C next.observed.value.arithmetic.work
            child.val.paid.bits.observed.spine.arithmetic.work head.arithmetic.work := by
          simpa only [head,hv,hn] using h.2.1
        have hc : FixedLedger.Merge3Bound C next.observed.value.arithmetic.cells
            child.val.paid.bits.observed.spine.arithmetic.cells head.arithmetic.cells := by
          simpa only [head,hv,hn] using h.2.2.1
        let joined := FixedLedgerStepJoin.join C next child.val.paid head hw hc
        let out : Result C.size (GaussianRationalTable r) (n+1) :=
          ⟨joined,next.observed.adds+child.val.fixedAdds+4⟩
        have hj := FixedLedgerStepJoin.join_spec C next child.val.paid head hw hc
          hnext child.property.2.2.2.1
        have hf : out.toFixed = CompactTailFixedLedger.join next.observed child.val.toFixed head := by
          apply observed_ext
          · exact hj.1
          · exact (CompactTailFixedLedger.join_adds next.observed child.val.toFixed head).symm
        ⟨out,by
          rw [hf,child.property.1]
          dsimp only [head]
          rw [hv,hn]
          rfl,
        by simpa using hj.2.1,
        by simpa using hj.2.2.1,
        hj.2.2.2.1,by
          change joined.work ≤ (GaussianLedgerStepTables.tableFactor k r+280)*(n+1)*(C.size+1)^2
          calc
            joined.work ≤ next.work+child.val.paid.work+120*(C.size+1)^2 := hj.2.2.2.2.2
            _ ≤ (GaussianLedgerStepTables.tableFactor k r+160)*(C.size+1)^2+(GaussianLedgerStepTables.tableFactor k r+280)*n*(C.size+1)^2+120*(C.size+1)^2 :=
              Nat.add_le_add_right (Nat.add_le_add hwork child.property.2.2.2.2.1) _
            _ = (GaussianLedgerStepTables.tableFactor k r+280)*(n+1)*(C.size+1)^2 := by ring,
        by
          change joined.codecWork ≤ (GaussianLedgerStepTables.tableFactor k r+120)*(n+1)*(C.size+1)^2
          calc
            joined.codecWork ≤ next.ledger.codecWork+child.val.paid.codecWork+40*(C.size+1)^2 :=
              hj.2.2.2.2.1
            _ ≤ (GaussianLedgerStepTables.tableFactor k r+80)*(C.size+1)^2+(GaussianLedgerStepTables.tableFactor k r+120)*n*(C.size+1)^2+40*(C.size+1)^2 :=
              Nat.add_le_add_right (Nat.add_le_add hcodec child.property.2.2.2.2.2) _
            _ = (GaussianLedgerStepTables.tableFactor k r+120)*(n+1)*(C.size+1)^2 := by ring⟩
    let next := GaussianLedgerStepTables.step C states hs letters hl A adj Y h.1
    have sn := GaussianLedgerStepTables.step_spec C states hs letters hl A adj Y h.1
    joinStep C states hs letters hl A adj n Y h next sn.1 sn.2.2.2.2.1
      sn.2.2.2.2.2.1 sn.2.2.2.2.2.2
      (runList C states hs letters hl A adj n next.observed.value.arithmetic.value
        (by simpa only [next, sn.1] using h.2.2.2))

theorem runList_spec {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    Invariant k r C n (CompactTailFixedLedger.runList states hs letters hl A adj n Y)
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

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerTableRun
