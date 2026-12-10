import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecDriver
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormFixedLedgerCodecRun
open QuantumAlgorithmResearch.MultivarNorm
open GaussianTraversal CompactTailShared

/-- Full recursive contract, including retained words and both cumulative budgets. -/
example {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    let out := (FixedLedgerCodecRun.runList C states hs letters hl A adj n Y h).val
    out.toFixed = CompactTailFixedLedger.runList states hs letters hl A adj n Y ∧
    out.paid.bits.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.bits.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.cells ≤ out.paid.work ∧ out.paid.work ≤ 140*n*(C.size+1)^2 ∧
    out.paid.codecWork ≤ 60*n*(C.size+1)^2 :=
  FixedLedgerCodecRun.runList_spec C states hs letters hl A adj n Y h

example {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    (FixedLedgerCodecRun.runList C states hs letters hl A adj n Y h).val.fixedAdds = 8*n :=
  FixedLedgerCodecRun.runList_fixedAdds C states hs letters hl A adj n Y h

/-- No supplied words or intermediate budgets occur in this original-input contract. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := workCap k r D (compactTailRunTraceExponent k r D*B.size+1)
    let out := FixedLedgerCodecDriver.indexedListDriver k r D v A B hB hv hA
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧ out.cells ≤ out.work ∧
    out.work ≤ 140*D*(C.size+1)^2 ∧ out.codecWork ≤ 60*D*(C.size+1)^2 :=
  FixedLedgerCodecDriver.indexedListDriver_spec k r D v A B hB hv hA

/-- The real successor keeps the entire paid join, including nonzero codec cells. -/
example {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj (n+1) Y C C) :
    let next := CompactTailFixedLedger.step states hs letters hl A adj Y
    let child := FixedLedgerCodecRun.runList C states hs letters hl A adj n
      next.value.arithmetic.value h.2.2.2
    let head := CompactTailObserved.tailAdd states hs Y
      child.val.paid.bits.observed.spine.arithmetic.value.head
    ∃ hw hc, (FixedLedgerCodecRun.runList C states hs letters hl A adj (n+1) Y h).val.paid =
      FixedLedgerCodecJoin.join C next child.val.paid head hw hc := by
  dsimp only
  refine ⟨?_,?_,rfl⟩
  · have hv := congrArg FixedLedger.Observed.value
      (FixedLedgerCodecRun.runList C states hs letters hl A adj n
        (CompactTailFixedLedger.step states hs letters hl A adj Y).value.arithmetic.value
        h.2.2.2).property.1
    dsimp only [FixedLedgerCodecRun.Result.toFixed] at hv
    simpa only [hv] using h.2.1
  · have hv := congrArg FixedLedger.Observed.value
      (FixedLedgerCodecRun.runList C states hs letters hl A adj n
        (CompactTailFixedLedger.step states hs letters hl A adj Y).value.arithmetic.value
        h.2.2.2).property.1
    dsimp only [FixedLedgerCodecRun.Result.toFixed] at hv
    simpa only [hv] using h.2.2.1

private def emptyV : Vector GaussianRational 0 := #v[]
private def emptyA : Vector (GaussianRationalTable 0) 0 := #v[]
private def emptyResult (D : ℕ) :=
  FixedLedgerCodecDriver.indexedListDriver 0 0 D emptyV emptyA 2 (by decide)
    (by intro i; exact Fin.elim0 i) (by intro j; exact Fin.elim0 j)

example : (emptyResult 0).observed.adds = 6 ∧
    (emptyResult 0).work = 0 ∧ (emptyResult 0).cells = 0 ∧
    (emptyResult 0).bitWork = 0 ∧ (emptyResult 0).codecWork = 0 := by
  decide +kernel

/-- Width zero pays all four encoder bases, two decoder bases and both bit kernels. -/
example : (emptyResult 1).observed.adds = 14 ∧
    (emptyResult 1).work = 18 ∧ (emptyResult 1).cells = 4 ∧
    (emptyResult 1).bitWork = 12 ∧ (emptyResult 1).codecWork = 6 := by
  decide +kernel

/-- Two actual levels check that the child's complete fee is inherited once. -/
example : (emptyResult 2).observed.adds = 22 ∧
    (emptyResult 2).work = 36 ∧ (emptyResult 2).cells = 8 ∧
    (emptyResult 2).bitWork = 24 ∧ (emptyResult 2).codecWork = 12 ∧
    (emptyResult 2).observed.value.observed.assembled.arithmetic.work = 0 ∧
    (emptyResult 2).observed.value.observed.assembled.arithmetic.cells = 0 := by
  decide +kernel

example : (emptyResult 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[] : GaussianRationalTable 0),#v[],#v[]] := by
  decide +kernel

private def nonemptyV : Vector GaussianRational 1 := #v[0]
private def noLetters : Vector (GaussianRationalTable 1) 0 := #v[]
private def nonemptyResult (D : ℕ) :=
  FixedLedgerCodecDriver.indexedListDriver 0 1 D nonemptyV noLetters 2 (by decide)
    (by intro i; have hi : i = 0 := Subsingleton.elim _ _; subst i; decide)
    (by intro j; exact Fin.elim0 j)
private def nonemptyBase := nonemptyResult 0

/-- The new return ledger is distinct from the old initialized scalar ledger. -/
example : 0 < nonemptyBase.observed.value.observed.assembled.arithmetic.work ∧
    nonemptyBase.observed.adds = 6 ∧ nonemptyBase.work = 0 ∧ nonemptyBase.cells = 0 ∧
    nonemptyBase.bitWork = 0 ∧ nonemptyBase.codecWork = 0 := by
  decide +kernel

private theorem encode_cells (n : ℕ) :
    (BinomialStructural.encode n).cells = n.size :=
  (BinomialStructural.encode_spec n).2.1

private theorem decode_cells (bs : List Bool) :
    (BinomialStructural.decode bs).cells = 0 :=
  (BinomialStructural.decode_spec bs).2.1

/-- Nonempty original inputs expose an actual codec allocation at the indexed output. -/
example : 0 < (nonemptyResult 1).codecCells := by
  simp only [nonemptyResult,FixedLedgerCodecDriver.indexedListDriver,
    FixedLedgerCodecDriver.listDriverUsing,FixedLedgerCodecRun.runList]
  decide +kernel

#print axioms FixedLedgerCodecRun.runList_spec
#print axioms FixedLedgerCodecRun.runList_fixedAdds
#print axioms FixedLedgerCodecDriver.indexedListDriver_value_eq
#print axioms FixedLedgerCodecDriver.indexedListDriver_spec

end Tests.MultivarNormFixedLedgerCodecRun
