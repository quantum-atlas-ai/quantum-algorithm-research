module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStageProducers
public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerStepJoin

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Actual returning head tables and componentwise fee inheritance

The same scalar cap drives every saved-list fold. The existing return still
encodes head; its actual result inherits the new head-table fees once.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerHead

open GaussianLedgerAssembly (Producer)
open FixedLedgerCodecJoin (Result)

def tableFactor (r : ℕ) : ℕ := 80*r*(r+1)

def tailAdd {r : ℕ} (C : ℕ) (states : List (Fin r))
    (hs : states = List.finRange r) (X Y : GaussianRationalTable r)
    (h : GaussianLedgerCommonCap.Caps C (CompactTailObserved.tailAdd states hs X Y)) :
    {out : Producer (GaussianRationalTable r) //
      out.observed = CompactTailObserved.tailAdd states hs X Y ∧
      out.cells ≤ out.work ∧ out.work ≤ tableFactor r*(C.size+1)^2} :=
  GaussianLedgerStageProducers.table C states hs
    (fun i l => GaussianStructural.add X[i][l] Y[i][l]) h

/-- Carry only actual fee fields; the returned values and words are untouched. -/
def attach {α : Type} {w n : ℕ} (head : Producer α) (out : Result w α n) :
    Result w α n :=
  ⟨⟨out.bits.observed,out.bits.words,head.bitWork+out.bits.bitWork,
      head.bitCells+out.bits.bitCells⟩,
    head.codecWork+out.codecWork,head.codecCells+out.codecCells⟩

theorem attach_totals {α : Type} {w n : ℕ} (head : Producer α) (out : Result w α n) :
    (attach head out).work = head.work+out.work ∧
    (attach head out).cells = head.cells+out.cells := by
  dsimp only [attach,Result.work,Result.cells,
    FixedLedgerCodecDriver.Result.work,FixedLedgerCodecDriver.Result.cells]
  constructor <;> omega

def join {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedgerCodecStep.StepResult C.size α)
    (child : Result C.size α n) (head : Producer α)
    (hw : FixedLedger.Merge3Bound C next.observed.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.observed.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.observed.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.observed.arithmetic.cells) :
    Result C.size α (n+1) :=
  let out := FixedLedgerStepJoin.join C next child head.observed hw hc
  attach head out

/-- Exact componentwise identity, not subtraction of upper bounds. -/
theorem join_eq {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedgerCodecStep.StepResult C.size α)
    (child : Result C.size α n) (head : Producer α)
    (hw : FixedLedger.Merge3Bound C next.observed.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.observed.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.observed.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.observed.arithmetic.cells) :
    join C next child head hw hc =
      attach head (FixedLedgerStepJoin.join C next child head.observed hw hc) := rfl

theorem join_spec {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedgerCodecStep.StepResult C.size α)
    (child : Result C.size α n) (head : Producer α)
    (hw : FixedLedger.Merge3Bound C next.observed.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.observed.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.observed.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.observed.arithmetic.cells)
    (hn : next.cells ≤ next.work) (hc' : child.cells ≤ child.work)
    (hh : head.cells ≤ head.work) :
    let out := join C next child head hw hc
    out.bits.observed =
      (CompactTailFixedLedger.join next.observed ⟨child.bits.observed,0⟩ head.observed).value ∧
    out.bits.words.workBits.length = C.size ∧ out.bits.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧
    out.codecWork ≤ head.codecWork+next.ledger.codecWork+child.codecWork+40*(C.size+1)^2 ∧
    out.work ≤ head.work+next.work+child.work+120*(C.size+1)^2 := by
  have hj := FixedLedgerStepJoin.join_spec C next child head.observed hw hc hn hc'
  have ht := attach_totals head (FixedLedgerStepJoin.join C next child head.observed hw hc)
  refine ⟨hj.1,hj.2.1,hj.2.2.1,?_,?_,?_⟩
  · change (attach head _).cells ≤ (attach head _).work
    rw [ht.1,ht.2]
    exact Nat.add_le_add hh hj.2.2.2.1
  · change head.codecWork+(FixedLedgerStepJoin.join C next child head.observed hw hc).codecWork ≤ _
    simpa only [Nat.add_assoc] using Nat.add_le_add_left hj.2.2.2.2.1 head.codecWork
  · change (attach head _).work ≤ _
    rw [ht.1]
    simpa only [Nat.add_assoc] using Nat.add_le_add_left hj.2.2.2.2.2 head.work

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerHead
