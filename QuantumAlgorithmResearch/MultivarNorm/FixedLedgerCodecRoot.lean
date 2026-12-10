module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecJoin
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
/-! # Actual paid root ledger merge

Three initial ledger pairs are encoded; the saved tail words are reused.
Two actual decoders produce the root scalar fields. FixedLedgerRootDriver
installs this producer in the indexed entry; all fees are source tariffs.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecRoot
open FixedLedgerBitJoin
abbrev CJ := FixedLedgerCodecJoin.Result

structure Result (w : ℕ) where
  workValue : ℕ
  cellsValue : ℕ
  words : Words w workValue cellsValue
  bitWork : ℕ
  bitCells : ℕ
  codecWork : ℕ
  codecCells : ℕ

def Result.work {w : ℕ} (out : Result w) : ℕ := out.bitWork+out.codecWork
def Result.cells {w : ℕ} (out : Result w) : ℕ := out.bitCells+out.codecCells

def join {α : Type} {n : ℕ} (C aw ac bw bc cw cc : ℕ)
    (child : CJ C.size α n)
    (hw : aw+bw+cw+child.bits.observed.spine.arithmetic.work ≤ C)
    (hc : ac+bc+cc+child.bits.observed.spine.arithmetic.cells ≤ C) : Result C.size :=
  let xa := FixedLedgerCodecJoin.encodePair C aw ac (by omega) (by omega)
  let xb := FixedLedgerCodecJoin.encodePair C bw bc (by omega) (by omega)
  let xc := FixedLedgerCodecJoin.encodePair C cw cc (by omega) (by omega)
  let work := LedgerBitAddition.merge4 C.size xa.value.workBits
    xb.value.workBits xc.value.workBits child.bits.words.workBits
  let cells := LedgerBitAddition.merge4 C.size xa.value.cellsBits
    xb.value.cellsBits xc.value.cellsBits child.bits.words.cellsBits
  have kw := LedgerBitAddition.merge4_spec C.size _ _ _ _
    xa.value.workLength xb.value.workLength xc.value.workLength child.bits.words.workLength
    (by rw [xa.value.workValue,xb.value.workValue,xc.value.workValue,child.bits.words.workValue]
        exact hw.trans_lt (Nat.lt_size_self C))
  have kc := LedgerBitAddition.merge4_spec C.size _ _ _ _
    xa.value.cellsLength xb.value.cellsLength xc.value.cellsLength child.bits.words.cellsLength
    (by rw [xa.value.cellsValue,xb.value.cellsValue,xc.value.cellsValue,child.bits.words.cellsValue]
        exact hc.trans_lt (Nat.lt_size_self C))
  let dw := BinomialStructural.decode work.value
  let dc := BinomialStructural.decode cells.value
  ⟨dw.value,dc.value,
    ⟨work.value,cells.value,le_of_eq kw.2.1,le_of_eq kc.2.1,
      (BinomialStructural.decode_spec _).1.symm,
      (BinomialStructural.decode_spec _).1.symm⟩,
    child.bits.bitWork+(work.work+cells.work),
    child.bits.bitCells+(work.cells+cells.cells),
    child.codecWork+(xa.work+xb.work+xc.work+dw.work+dc.work),
    child.codecCells+(xa.cells+xb.cells+xc.cells+dw.cells+dc.cells)⟩

theorem join_spec {α : Type} {n : ℕ} (C aw ac bw bc cw cc : ℕ)
    (child : CJ C.size α n)
    (hw : aw+bw+cw+child.bits.observed.spine.arithmetic.work ≤ C)
    (hc : ac+bc+cc+child.bits.observed.spine.arithmetic.cells ≤ C)
    (hchild : child.cells ≤ child.work) :
    let out := join C aw ac bw bc cw cc child hw hc
    out.workValue = aw+bw+cw+child.bits.observed.spine.arithmetic.work ∧
    out.cellsValue = ac+bc+cc+child.bits.observed.spine.arithmetic.cells ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧
    out.codecWork ≤ child.codecWork+80*(C.size+1)^2 ∧
    out.work ≤ child.work+200*(C.size+1)^2 := by
  let xa := FixedLedgerCodecJoin.encodePair C aw ac (by omega) (by omega)
  let xb := FixedLedgerCodecJoin.encodePair C bw bc (by omega) (by omega)
  let xc := FixedLedgerCodecJoin.encodePair C cw cc (by omega) (by omega)
  have ea := FixedLedgerCodecJoin.encodePair_spec C aw ac (by omega) (by omega)
  have eb := FixedLedgerCodecJoin.encodePair_spec C bw bc (by omega) (by omega)
  have ec := FixedLedgerCodecJoin.encodePair_spec C cw cc (by omega) (by omega)
  have kw := LedgerBitAddition.merge4_spec C.size _ _ _ _
    xa.value.workLength xb.value.workLength xc.value.workLength child.bits.words.workLength
    (by rw [xa.value.workValue,xb.value.workValue,xc.value.workValue,child.bits.words.workValue]
        exact hw.trans_lt (Nat.lt_size_self C))
  have kc := LedgerBitAddition.merge4_spec C.size _ _ _ _
    xa.value.cellsLength xb.value.cellsLength xc.value.cellsLength child.bits.words.cellsLength
    (by rw [xa.value.cellsValue,xb.value.cellsValue,xc.value.cellsValue,child.bits.words.cellsValue]
        exact hc.trans_lt (Nat.lt_size_self C))
  have dw := BinomialStructural.decode_spec
    (LedgerBitAddition.merge4 C.size xa.value.workBits xb.value.workBits
      xc.value.workBits child.bits.words.workBits).value
  have dc := BinomialStructural.decode_spec
    (LedgerBitAddition.merge4 C.size xa.value.cellsBits xb.value.cellsBits
      xc.value.cellsBits child.bits.words.cellsBits).value
  rw [kw.2.1] at dw
  rw [kc.2.1] at dc
  dsimp only [xa,xb,xc] at kw kc dw dc
  dsimp only at ea eb ec
  refine ⟨?_,?_,kw.2.1,kc.2.1,?_,?_,?_⟩
  · simp only [join,dw.1,kw.1,child.bits.words.workValue]
    simp only [ea.1,eb.1,ec.1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]
  · simp only [join,dc.1,kc.1,child.bits.words.cellsValue]
    simp only [ea.2.1,eb.2.1,ec.2.1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]
  · dsimp only [join,Result.cells,Result.work,
      FixedLedgerCodecJoin.Result.cells,FixedLedgerCodecJoin.Result.work] at hchild ⊢
    omega
  · dsimp only [join]
    omega
  · dsimp only [join,Result.work,FixedLedgerCodecJoin.Result.work]
    omega

theorem join_bound {α : Type} {n : ℕ} (C aw ac bw bc cw cc : ℕ)
    (child : CJ C.size α n)
    (hw : aw+bw+cw+child.bits.observed.spine.arithmetic.work ≤ C)
    (hc : ac+bc+cc+child.bits.observed.spine.arithmetic.cells ≤ C)
    (hchild : child.cells ≤ child.work)
    (hbudget : child.work ≤ 140*n*(C.size+1)^2) :
    let out := join C aw ac bw bc cw cc child hw hc
    out.cells ≤ out.work ∧ out.work ≤ (140*n+200)*(C.size+1)^2 := by
  have h := join_spec C aw ac bw bc cw cc child hw hc hchild
  refine ⟨h.2.2.2.2.1,?_⟩
  calc
    (join C aw ac bw bc cw cc child hw hc).work ≤
        child.work+200*(C.size+1)^2 := h.2.2.2.2.2.2
    _ ≤ 140*n*(C.size+1)^2+200*(C.size+1)^2 := Nat.add_le_add_right hbudget _
    _ = (140*n+200)*(C.size+1)^2 := by ring

end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecRoot
