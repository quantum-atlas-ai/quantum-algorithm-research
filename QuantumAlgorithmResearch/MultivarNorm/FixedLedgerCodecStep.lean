module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerRootDriver
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Actual step ledgers with retained words

The triple producer separately encodes the three saved component ledgers.
Its actual decoder results supply the step scalar fields. Source tariffs only.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecStep

open GaussianTraversal CompactTailShared
open FixedLedgerCodecRoot (Result)

def merge (C aw ac bw bc cw cc : ℕ)
    (hw : aw+bw+cw ≤ C)
    (hc : ac+bc+cc ≤ C) : Result C.size :=
  let xa := FixedLedgerCodecJoin.encodePair C aw ac (by omega) (by omega)
  let xb := FixedLedgerCodecJoin.encodePair C bw bc (by omega) (by omega)
  let xc := FixedLedgerCodecJoin.encodePair C cw cc (by omega) (by omega)
  let work := LedgerBitAddition.merge3 C.size xa.value.workBits
    xb.value.workBits xc.value.workBits
  let cells := LedgerBitAddition.merge3 C.size xa.value.cellsBits
    xb.value.cellsBits xc.value.cellsBits
  have kw := LedgerBitAddition.merge3_spec C.size _ _ _
    xa.value.workLength xb.value.workLength xc.value.workLength
    (by rw [xa.value.workValue,xb.value.workValue,xc.value.workValue]
        exact hw.trans_lt (Nat.lt_size_self C))
  have kc := LedgerBitAddition.merge3_spec C.size _ _ _
    xa.value.cellsLength xb.value.cellsLength xc.value.cellsLength
    (by rw [xa.value.cellsValue,xb.value.cellsValue,xc.value.cellsValue]
        exact hc.trans_lt (Nat.lt_size_self C))
  let dw := BinomialStructural.decode work.value
  let dc := BinomialStructural.decode cells.value
  ⟨dw.value,dc.value,
    ⟨work.value,cells.value,le_of_eq kw.2.1,le_of_eq kc.2.1,
      (BinomialStructural.decode_spec _).1.symm,
      (BinomialStructural.decode_spec _).1.symm⟩,
    work.work+cells.work,
    work.cells+cells.cells,
    xa.work+xb.work+xc.work+dw.work+dc.work,
    xa.cells+xb.cells+xc.cells+dw.cells+dc.cells⟩

theorem merge_spec (C aw ac bw bc cw cc : ℕ)
    (hw : aw+bw+cw ≤ C)
    (hc : ac+bc+cc ≤ C) :
    let out := merge C aw ac bw bc cw cc hw hc
    out.workValue = aw+bw+cw ∧
    out.cellsValue = ac+bc+cc ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧
    out.codecWork ≤ 80*(C.size+1)^2 ∧
    out.work ≤ 160*(C.size+1)^2 := by
  let xa := FixedLedgerCodecJoin.encodePair C aw ac (by omega) (by omega)
  let xb := FixedLedgerCodecJoin.encodePair C bw bc (by omega) (by omega)
  let xc := FixedLedgerCodecJoin.encodePair C cw cc (by omega) (by omega)
  have ea := FixedLedgerCodecJoin.encodePair_spec C aw ac (by omega) (by omega)
  have eb := FixedLedgerCodecJoin.encodePair_spec C bw bc (by omega) (by omega)
  have ec := FixedLedgerCodecJoin.encodePair_spec C cw cc (by omega) (by omega)
  have kw := LedgerBitAddition.merge3_spec C.size _ _ _
    xa.value.workLength xb.value.workLength xc.value.workLength
    (by rw [xa.value.workValue,xb.value.workValue,xc.value.workValue]
        exact hw.trans_lt (Nat.lt_size_self C))
  have kc := LedgerBitAddition.merge3_spec C.size _ _ _
    xa.value.cellsLength xb.value.cellsLength xc.value.cellsLength
    (by rw [xa.value.cellsValue,xb.value.cellsValue,xc.value.cellsValue]
        exact hc.trans_lt (Nat.lt_size_self C))
  have dw := BinomialStructural.decode_spec
    (LedgerBitAddition.merge3 C.size xa.value.workBits xb.value.workBits
      xc.value.workBits).value
  have dc := BinomialStructural.decode_spec
    (LedgerBitAddition.merge3 C.size xa.value.cellsBits xb.value.cellsBits
      xc.value.cellsBits).value
  rw [kw.2.1] at dw
  rw [kc.2.1] at dc
  dsimp only [xa,xb,xc] at kw kc dw dc
  dsimp only at ea eb ec
  refine ⟨?_,?_,kw.2.1,kc.2.1,?_,?_,?_⟩
  · simp only [merge,dw.1,kw.1]
    simp only [ea.1,eb.1,ec.1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]
  · simp only [merge,dc.1,kc.1]
    simp only [ea.2.1,eb.2.1,ec.2.1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]
  · dsimp only [merge,Result.cells,Result.work]
    omega
  · dsimp only [merge]
    omega
  · dsimp only [merge,Result.work,FixedLedgerCodecJoin.Result.work]
    omega


abbrev StepResult (w : ℕ) (α : Type) :=
  FixedLedgerRootDriver.Result w (FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (fun x => x.value.arithmetic.work) (fun x => x.value.arithmetic.cells)

def step {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound states hs letters hl A adj Y C C) : StepResult C.size (GaussianRationalTable r) :=
  let left := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => A[j][i][h]) (fun h => Y[h][l]) states)))
  let terms := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => left.arithmetic.value[j][i][h])
        (fun h => adj[j][h][l]) states)))
  let next := tableUsing states hs (fun i l =>
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.sum (fun j => terms.arithmetic.value[j][i][l]) letters))
  let ledger := merge C left.arithmetic.work left.arithmetic.cells terms.arithmetic.work
    terms.arithmetic.cells next.arithmetic.work next.arithmetic.cells
    h.1.2.2.2.1 h.2.2.2.2.1
  ⟨⟨⟨⟨next.arithmetic.value,ledger.workValue,ledger.cellsValue⟩,
    left.counts+terms.counts+next.counts⟩,4⟩,ledger,rfl,rfl⟩

theorem step_value_eq {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound states hs letters hl A adj Y C C) :
    (step C states hs letters hl A adj Y h).observed =
      CompactTailFixedLedger.step states hs letters hl A adj Y := by
  let left := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => A[j][i][h]) (fun h => Y[h][l]) states)))
  let terms := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => left.arithmetic.value[j][i][h])
        (fun h => adj[j][h][l]) states)))
  let next := tableUsing states hs (fun i l =>
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.sum (fun j => terms.arithmetic.value[j][i][l]) letters))
  have hm := merge_spec C left.arithmetic.work left.arithmetic.cells terms.arithmetic.work
    terms.arithmetic.cells next.arithmetic.work next.arithmetic.cells
    h.1.2.2.2.1 h.2.2.2.2.1
  dsimp only [step,CompactTailFixedLedger.step]
  rw [hm.1,hm.2.1]
  rfl

theorem step_spec {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound states hs letters hl A adj Y C C) :
    let out := step C states hs letters hl A adj Y h
    out.observed = CompactTailFixedLedger.step states hs letters hl A adj Y ∧
    out.observed.adds = 4 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ 160*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ 80*(C.size+1)^2 := by
  let left := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => A[j][i][h]) (fun h => Y[h][l]) states)))
  let terms := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => left.arithmetic.value[j][i][h])
        (fun h => adj[j][h][l]) states)))
  let next := tableUsing states hs (fun i l =>
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.sum (fun j => terms.arithmetic.value[j][i][l]) letters))
  have hm := merge_spec C left.arithmetic.work left.arithmetic.cells terms.arithmetic.work
    terms.arithmetic.cells next.arithmetic.work next.arithmetic.cells
    h.1.2.2.2.1 h.2.2.2.2.1
  exact ⟨step_value_eq C states hs letters hl A adj Y h,rfl,
    hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,hm.2.2.2.2.2.2,hm.2.2.2.2.2.1⟩

end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecStep
