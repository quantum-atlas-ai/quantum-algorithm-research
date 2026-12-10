module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitJoin
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialBoundaryCodecs
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
/-! # A recursive return with actual, width-priced boundary conversions

Only next/head are encoded; the child word is consumed directly. Actual
decoder values supply the returned scalar fields. Costs use the existing
width-sensitive source tariff, not a machine or live-space simulation.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecJoin
open GaussianTraversal FixedLedgerBitJoin

def encodePair (C work cells : ℕ) (hw : work ≤ C) (hc : cells ≤ C) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Words C.size work cells) :=
  let rw := BinomialStructural.encode work
  let rc := BinomialStructural.encode cells
  ⟨⟨rw.value,rc.value,
    by rw [(BinomialStructural.encode_spec work).1,Nat.size_eq_bits_len]
       exact Nat.size_le_size hw,
    by rw [(BinomialStructural.encode_spec cells).1,Nat.size_eq_bits_len]
       exact Nat.size_le_size hc,
    by rw [(BinomialStructural.encode_spec work).1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits],
    by rw [(BinomialStructural.encode_spec cells).1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]⟩,
    rw.work+rc.work,rw.cells+rc.cells⟩

theorem encodePair_spec (C work cells : ℕ) (hw : work ≤ C) (hc : cells ≤ C) :
    let out := encodePair C work cells hw hc
    out.value.workBits = work.bits ∧ out.value.cellsBits = cells.bits ∧
    out.cells ≤ out.work ∧ out.work ≤ 20*(C.size+1)^2 := by
  have a := BinomialStructural.encode_spec work
  have b := BinomialStructural.encode_spec cells
  have aw := Nat.size_le_size hw
  have bw := Nat.size_le_size hc
  refine ⟨a.1,b.1,Nat.add_le_add a.2.2.1 b.2.2.1,?_⟩
  change (BinomialStructural.encode work).work+(BinomialStructural.encode cells).work ≤ _
  have ap : (work.size+1)^2 ≤ (C.size+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have bp : (cells.size+1)^2 ≤ (C.size+1)^2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith [a.2.2.2,b.2.2.2]

structure Result (w : ℕ) (α : Type) (n : ℕ) where
  bits : FixedLedgerBitJoin.Result w α n
  codecWork : ℕ
  codecCells : ℕ

def Result.work {w n : ℕ} {α : Type} (out : Result w α n) : ℕ :=
  out.bits.bitWork+out.codecWork
def Result.cells {w n : ℕ} {α : Type} (out : Result w α n) : ℕ :=
  out.bits.bitCells+out.codecCells

def join {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : Result C.size α n) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (hw : FixedLedger.Merge3Bound C next.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.arithmetic.cells) :
    Result C.size α (n+1) :=
  have hw' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hw
  have hc' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hc
  let xn := encodePair C _ _ hw'.1.1 hc'.1.1
  let xh := encodePair C _ _ hw'.2.2.1.1 hc'.2.2.1.1
  let work := LedgerBitAddition.merge3 C.size xn.value.workBits
    child.bits.words.workBits xh.value.workBits
  let cells := LedgerBitAddition.merge3 C.size xn.value.cellsBits
    child.bits.words.cellsBits xh.value.cellsBits
  have bw := LedgerBitAddition.merge3_spec C.size _ _ _
    xn.value.workLength child.bits.words.workLength xh.value.workLength
    (by rw [xn.value.workValue,child.bits.words.workValue,xh.value.workValue]
        exact hw'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
  have bc := LedgerBitAddition.merge3_spec C.size _ _ _
    xn.value.cellsLength child.bits.words.cellsLength xh.value.cellsLength
    (by rw [xn.value.cellsValue,child.bits.words.cellsValue,xh.value.cellsValue]
        exact hc'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
  let dw := BinomialStructural.decode work.value
  let dc := BinomialStructural.decode cells.value
  ⟨⟨⟨⟨⟨child.bits.observed.spine.arithmetic.value.prepend head.arithmetic.value,
      dw.value,dc.value⟩,child.bits.observed.spine.packets+1,
      child.bits.observed.spine.cons+1⟩,
      next.value.counts+child.bits.observed.counts+head.counts⟩,
    ⟨work.value,cells.value,le_of_eq bw.2.1,le_of_eq bc.2.1,
      (BinomialStructural.decode_spec _).1.symm,
      (BinomialStructural.decode_spec _).1.symm⟩,
    child.bits.bitWork+(work.work+cells.work),
    child.bits.bitCells+(work.cells+cells.cells)⟩,
    child.codecWork+(xn.work+xh.work+dw.work+dc.work),
    child.codecCells+(xn.cells+xh.cells+dw.cells+dc.cells)⟩

theorem join_spec {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : Result C.size α n) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (hw : FixedLedger.Merge3Bound C next.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.arithmetic.cells)
    (hchild : child.cells ≤ child.work) :
    let out := join C next child head hw hc
    out.bits.observed = (CompactTailFixedLedger.join next ⟨child.bits.observed,0⟩ head).value ∧
    out.bits.words.workBits.length = C.size ∧ out.bits.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧
    out.codecWork ≤ child.codecWork+60*(C.size+1)^2 ∧
    out.work ≤ child.work+140*(C.size+1)^2 := by
  have hw' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hw
  have hc' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hc
  let xn := encodePair C _ _ hw'.1.1 hc'.1.1
  let xh := encodePair C _ _ hw'.2.2.1.1 hc'.2.2.1.1
  have en := encodePair_spec C _ _ hw'.1.1 hc'.1.1
  have eh := encodePair_spec C _ _ hw'.2.2.1.1 hc'.2.2.1.1
  have bw := LedgerBitAddition.merge3_spec C.size _ _ _
    xn.value.workLength child.bits.words.workLength xh.value.workLength
    (by rw [xn.value.workValue,child.bits.words.workValue,xh.value.workValue]
        exact hw'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
  have bc := LedgerBitAddition.merge3_spec C.size _ _ _
    xn.value.cellsLength child.bits.words.cellsLength xh.value.cellsLength
    (by rw [xn.value.cellsValue,child.bits.words.cellsValue,xh.value.cellsValue]
        exact hc'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
  have dw := BinomialStructural.decode_spec
    (LedgerBitAddition.merge3 C.size xn.value.workBits
      child.bits.words.workBits xh.value.workBits).value
  have dc := BinomialStructural.decode_spec
    (LedgerBitAddition.merge3 C.size xn.value.cellsBits
      child.bits.words.cellsBits xh.value.cellsBits).value
  rw [bw.2.1] at dw
  rw [bc.2.1] at dc
  dsimp only [xn,xh] at bw bc dw dc
  dsimp only at en eh
  refine ⟨?_,bw.2.1,bc.2.1,?_,?_,?_⟩
  · simp only [join,CompactTailFixedLedger.join_value,dw.1,dc.1,bw.1,bc.1,
      child.bits.words.workValue,child.bits.words.cellsValue]
    simp only [en.1,en.2.1,eh.1,eh.2.1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]
  · dsimp only [join,Result.cells,Result.work] at hchild ⊢
    omega
  · dsimp only [join]
    omega
  · dsimp only [join,Result.work]
    omega

theorem join_bound {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : Result C.size α n) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (hw : FixedLedger.Merge3Bound C next.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.arithmetic.cells)
    (hchild : child.cells ≤ child.work)
    (hbudget : child.work ≤ 140*n*(C.size+1)^2) :
    let out := join C next child head hw hc
    out.cells ≤ out.work ∧ out.work ≤ 140*(n+1)*(C.size+1)^2 := by
  have h := join_spec C next child head hw hc hchild
  refine ⟨h.2.2.2.1,?_⟩
  calc
    (join C next child head hw hc).work ≤ child.work+140*(C.size+1)^2 := h.2.2.2.2.2
    _ ≤ 140*n*(C.size+1)^2+140*(C.size+1)^2 := Nat.add_le_add_right hbudget _
    _ = 140*(n+1)*(C.size+1)^2 := by ring

end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecJoin
