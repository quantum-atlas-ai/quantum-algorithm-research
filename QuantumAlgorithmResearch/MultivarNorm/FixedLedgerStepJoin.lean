module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecStep
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
/-! # Return join reusing the actual step and child words

Only the head pair is encoded. Both saved child fee records enter once.
The two actual decoder values supply the returned scalar fields.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerStepJoin
open GaussianTraversal
open FixedLedgerCodecJoin (Result encodePair encodePair_spec)

def join {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedgerCodecStep.StepResult C.size α)
    (child : Result C.size α n) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (hw : FixedLedger.Merge3Bound C next.observed.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.observed.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.arithmetic.cells) :
    Result C.size α (n+1) :=
  have hw' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hw
  have hc' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hc
  let xh := encodePair C _ _ hw'.2.2.1.1 hc'.2.2.1.1
  let work := LedgerBitAddition.merge3 C.size next.words.workBits
    child.bits.words.workBits xh.value.workBits
  let cells := LedgerBitAddition.merge3 C.size next.words.cellsBits
    child.bits.words.cellsBits xh.value.cellsBits
  have bw := LedgerBitAddition.merge3_spec C.size _ _ _
    next.words.workLength child.bits.words.workLength xh.value.workLength
    (by rw [next.words.workValue,child.bits.words.workValue,xh.value.workValue]
        exact hw'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
  have bc := LedgerBitAddition.merge3_spec C.size _ _ _
    next.words.cellsLength child.bits.words.cellsLength xh.value.cellsLength
    (by rw [next.words.cellsValue,child.bits.words.cellsValue,xh.value.cellsValue]
        exact hc'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
  let dw := BinomialStructural.decode work.value
  let dc := BinomialStructural.decode cells.value
  ⟨⟨⟨⟨⟨child.bits.observed.spine.arithmetic.value.prepend head.arithmetic.value,
      dw.value,dc.value⟩,child.bits.observed.spine.packets+1,
      child.bits.observed.spine.cons+1⟩,
      next.observed.value.counts+child.bits.observed.counts+head.counts⟩,
    ⟨work.value,cells.value,le_of_eq bw.2.1,le_of_eq bc.2.1,
      (BinomialStructural.decode_spec _).1.symm,
      (BinomialStructural.decode_spec _).1.symm⟩,
    next.ledger.bitWork+child.bits.bitWork+(work.work+cells.work),
    next.ledger.bitCells+child.bits.bitCells+(work.cells+cells.cells)⟩,
    next.ledger.codecWork+child.codecWork+(xh.work+dw.work+dc.work),
    next.ledger.codecCells+child.codecCells+(xh.cells+dw.cells+dc.cells)⟩

theorem join_spec {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedgerCodecStep.StepResult C.size α)
    (child : Result C.size α n) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (hw : FixedLedger.Merge3Bound C next.observed.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.observed.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.arithmetic.cells)
    (hnext : next.cells ≤ next.work) (hchild : child.cells ≤ child.work) :
    let out := join C next child head hw hc
    out.bits.observed = (CompactTailFixedLedger.join next.observed ⟨child.bits.observed,0⟩ head).value ∧
    out.bits.words.workBits.length = C.size ∧ out.bits.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧
    out.codecWork ≤ next.ledger.codecWork+child.codecWork+40*(C.size+1)^2 ∧
    out.work ≤ next.work+child.work+120*(C.size+1)^2 := by
  have hw' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hw
  have hc' := (FixedLedger.merge3_bound_iff _ _ _ _).mp hc
  let xh := encodePair C _ _ hw'.2.2.1.1 hc'.2.2.1.1
  have eh := encodePair_spec C _ _ hw'.2.2.1.1 hc'.2.2.1.1
  have bw := LedgerBitAddition.merge3_spec C.size _ _ _
    next.words.workLength child.bits.words.workLength xh.value.workLength
    (by rw [next.words.workValue,child.bits.words.workValue,xh.value.workValue]
        exact hw'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
  have bc := LedgerBitAddition.merge3_spec C.size _ _ _
    next.words.cellsLength child.bits.words.cellsLength xh.value.cellsLength
    (by rw [next.words.cellsValue,child.bits.words.cellsValue,xh.value.cellsValue]
        exact hc'.2.2.2.2.1.trans_lt (Nat.lt_size_self C))
  have dw := BinomialStructural.decode_spec
    (LedgerBitAddition.merge3 C.size next.words.workBits
      child.bits.words.workBits xh.value.workBits).value
  have dc := BinomialStructural.decode_spec
    (LedgerBitAddition.merge3 C.size next.words.cellsBits
      child.bits.words.cellsBits xh.value.cellsBits).value
  rw [bw.2.1] at dw
  rw [bc.2.1] at dc
  dsimp only [xh] at bw bc dw dc
  dsimp only at eh
  refine ⟨?_,bw.2.1,bc.2.1,?_,?_,?_⟩
  · simp only [join,CompactTailFixedLedger.join_value,dw.1,dc.1,bw.1,bc.1,
      child.bits.words.workValue,child.bits.words.cellsValue,next.words.workValue,next.words.cellsValue]
    simp only [eh.1,eh.2.1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]
  · dsimp only [join,Result.cells,Result.work,FixedLedgerRootDriver.Result.cells,
      FixedLedgerRootDriver.Result.work,FixedLedgerCodecRoot.Result.cells,
      FixedLedgerCodecRoot.Result.work] at hnext hchild ⊢
    omega
  · dsimp only [join]
    omega
  · dsimp only [join,Result.work,FixedLedgerRootDriver.Result.work,FixedLedgerCodecRoot.Result.work]
    omega


end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerStepJoin
