module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerObservedDriver
public import QuantumAlgorithmResearch.MultivarNorm.LedgerBitAddition
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
/-! # A supplied-word implementation of the actual recursive-return merge

The two bit kernels supply the returned scalar fields. Actual output words
are retained for another merge. Boundary encoding/decoding and all other
driver operations are outside the two kernel source-work ledgers.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitJoin
open GaussianTraversal

structure Words (w work cells : ℕ) where
  workBits : List Bool
  cellsBits : List Bool
  workLength : workBits.length ≤ w
  cellsLength : cellsBits.length ≤ w
  workValue : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue workBits = work
  cellsValue : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue cellsBits = cells

structure Result (w : ℕ) (α : Type) (n : ℕ) where
  observed : CompactTailObserved.SpineObserved α n
  words : Words w observed.spine.arithmetic.work observed.spine.arithmetic.cells
  bitWork : ℕ
  bitCells : ℕ

def join {α : Type} {n : ℕ} (w : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (xn : Words w next.value.arithmetic.work next.value.arithmetic.cells)
    (xc : Words w child.value.spine.arithmetic.work child.value.spine.arithmetic.cells)
    (xh : Words w head.arithmetic.work head.arithmetic.cells)
    (hw : next.value.arithmetic.work+child.value.spine.arithmetic.work+head.arithmetic.work < 2^w)
    (hc : next.value.arithmetic.cells+child.value.spine.arithmetic.cells+head.arithmetic.cells < 2^w) :
    Result w α (n+1) :=
  let work := LedgerBitAddition.merge3 w xn.workBits xc.workBits xh.workBits
  let cells := LedgerBitAddition.merge3 w xn.cellsBits xc.cellsBits xh.cellsBits
  have hw' := LedgerBitAddition.merge3_spec w xn.workBits xc.workBits xh.workBits
    xn.workLength xc.workLength xh.workLength
    (by rw [xn.workValue,xc.workValue,xh.workValue]; exact hw)
  have hc' := LedgerBitAddition.merge3_spec w xn.cellsBits xc.cellsBits xh.cellsBits
    xn.cellsLength xc.cellsLength xh.cellsLength
    (by rw [xn.cellsValue,xc.cellsValue,xh.cellsValue]; exact hc)
  ⟨⟨⟨⟨child.value.spine.arithmetic.value.prepend head.arithmetic.value,
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue work.value,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue cells.value⟩,
      child.value.spine.packets+1,child.value.spine.cons+1⟩,
      next.value.counts+child.value.counts+head.counts⟩,
    ⟨work.value,cells.value,le_of_eq hw'.2.1,le_of_eq hc'.2.1,rfl,rfl⟩,
    work.work+cells.work,work.cells+cells.cells⟩

theorem join_spec {α : Type} {n : ℕ} (w : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (xn : Words w next.value.arithmetic.work next.value.arithmetic.cells)
    (xc : Words w child.value.spine.arithmetic.work child.value.spine.arithmetic.cells)
    (xh : Words w head.arithmetic.work head.arithmetic.cells)
    (hw : next.value.arithmetic.work+child.value.spine.arithmetic.work+head.arithmetic.work < 2^w)
    (hc : next.value.arithmetic.cells+child.value.spine.arithmetic.cells+head.arithmetic.cells < 2^w) :
    let out := join w next child head xn xc xh hw hc
    out.observed = (CompactTailFixedLedger.join next child head).value ∧
    out.words.workBits.length = w ∧ out.words.cellsBits.length = w ∧
    out.bitCells ≤ out.bitWork ∧ out.bitWork ≤ 80*(w+1)^2 := by
  have hw' := LedgerBitAddition.merge3_spec w xn.workBits xc.workBits xh.workBits
    xn.workLength xc.workLength xh.workLength
    (by rw [xn.workValue,xc.workValue,xh.workValue]; exact hw)
  have hc' := LedgerBitAddition.merge3_spec w xn.cellsBits xc.cellsBits xh.cellsBits
    xn.cellsLength xc.cellsLength xh.cellsLength
    (by rw [xn.cellsValue,xc.cellsValue,xh.cellsValue]; exact hc)
  refine ⟨?_,hw'.2.1,hc'.2.1,?_,?_⟩
  · simp only [join,CompactTailFixedLedger.join_value,hw'.1,hc'.1,
      xn.workValue,xc.workValue,xh.workValue,xn.cellsValue,xc.cellsValue,xh.cellsValue]
  · exact Nat.add_le_add hw'.2.2.1 hc'.2.2.1
  · change (LedgerBitAddition.merge3 w xn.workBits xc.workBits xh.workBits).work+
      (LedgerBitAddition.merge3 w xn.cellsBits xc.cellsBits xh.cellsBits).work ≤ _
    nlinarith [hw'.2.2.2,hc'.2.2.2]

/-- The existing actual-add bounds supply both guards; no new numeric budget. -/
def joinCap {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (xn : Words C.size next.value.arithmetic.work next.value.arithmetic.cells)
    (xc : Words C.size child.value.spine.arithmetic.work child.value.spine.arithmetic.cells)
    (xh : Words C.size head.arithmetic.work head.arithmetic.cells)
    (hw : FixedLedger.Merge3Bound C next.value.arithmetic.work
      child.value.spine.arithmetic.work head.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.value.arithmetic.cells
      child.value.spine.arithmetic.cells head.arithmetic.cells) : Result C.size α (n+1) :=
  have hw' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hw
  have hc' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hc
  join C.size next child head xn xc xh
    (hw'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
    (hc'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))

theorem joinCap_spec {α : Type} {n : ℕ} (C : ℕ)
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
  join_spec C.size next child head xn xc xh
    (((FixedLedger.merge3_bound_iff _ _ _ _).mp hw).2.2.2.2.1.trans_lt (Nat.lt_size_self C))
    (((FixedLedger.merge3_bound_iff _ _ _ _).mp hc).2.2.2.2.1.trans_lt (Nat.lt_size_self C))

/-- Reuse an actual child's words and accumulate its earlier kernel ledgers.
The zero fixed-count wrapper is only an input to the old value bridge; this
interface does not reconstruct the separate fixed-add observation category. -/
def joinChild {α : Type} {n : ℕ} (w : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : Result w α n) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (xn : Words w next.value.arithmetic.work next.value.arithmetic.cells)
    (xh : Words w head.arithmetic.work head.arithmetic.cells)
    (hw : next.value.arithmetic.work+child.observed.spine.arithmetic.work+head.arithmetic.work < 2^w)
    (hc : next.value.arithmetic.cells+child.observed.spine.arithmetic.cells+head.arithmetic.cells < 2^w) :
    Result w α (n+1) :=
  let out := join w next ⟨child.observed,0⟩ head xn child.words xh hw hc
  ⟨out.observed,out.words,child.bitWork+out.bitWork,child.bitCells+out.bitCells⟩

theorem joinChild_spec {α : Type} {n : ℕ} (w : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : Result w α n) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (xn : Words w next.value.arithmetic.work next.value.arithmetic.cells)
    (xh : Words w head.arithmetic.work head.arithmetic.cells)
    (hw : next.value.arithmetic.work+child.observed.spine.arithmetic.work+head.arithmetic.work < 2^w)
    (hc : next.value.arithmetic.cells+child.observed.spine.arithmetic.cells+head.arithmetic.cells < 2^w)
    (hchild : child.bitCells ≤ child.bitWork) :
    let out := joinChild w next child head xn xh hw hc
    out.observed = (CompactTailFixedLedger.join next ⟨child.observed,0⟩ head).value ∧
    out.words.workBits.length = w ∧ out.words.cellsBits.length = w ∧
    out.bitCells ≤ out.bitWork ∧ out.bitWork ≤ child.bitWork+80*(w+1)^2 := by
  have h := join_spec w next ⟨child.observed,0⟩ head xn child.words xh hw hc
  exact ⟨h.1,h.2.1,h.2.2.1,Nat.add_le_add hchild h.2.2.2.1,
    Nat.add_le_add_left h.2.2.2.2 child.bitWork⟩

theorem joinChild_bound {α : Type} {n : ℕ} (w : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : Result w α n) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (xn : Words w next.value.arithmetic.work next.value.arithmetic.cells)
    (xh : Words w head.arithmetic.work head.arithmetic.cells)
    (hw : next.value.arithmetic.work+child.observed.spine.arithmetic.work+head.arithmetic.work < 2^w)
    (hc : next.value.arithmetic.cells+child.observed.spine.arithmetic.cells+head.arithmetic.cells < 2^w)
    (hchild : child.bitCells ≤ child.bitWork)
    (hbudget : child.bitWork ≤ 80*n*(w+1)^2) :
    let out := joinChild w next child head xn xh hw hc
    out.bitCells ≤ out.bitWork ∧ out.bitWork ≤ 80*(n+1)*(w+1)^2 := by
  have h := joinChild_spec w next child head xn xh hw hc hchild
  refine ⟨h.2.2.2.1,?_⟩
  calc
    (joinChild w next child head xn xh hw hc).bitWork ≤
        child.bitWork+80*(w+1)^2 := h.2.2.2.2
    _ ≤ 80*n*(w+1)^2+80*(w+1)^2 := Nat.add_le_add_right hbudget _
    _ = 80*(n+1)*(w+1)^2 := by ring


end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitJoin
