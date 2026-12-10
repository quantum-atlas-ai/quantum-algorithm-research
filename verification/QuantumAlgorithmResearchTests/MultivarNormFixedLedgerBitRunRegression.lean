import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitDriver
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormFixedLedgerBitRun
open QuantumAlgorithmResearch.MultivarNorm
open GaussianTraversal CompactTailShared

example {C : ℕ} (supply : FixedLedgerBitRun.WordSupply C) (a b : ℕ)
    (ha : a ≤ C) (hb : b ≤ C) :
    (FixedLedgerBitRun.request supply a b ha hb).calls = 1 ∧
    (FixedLedgerBitRun.request supply a b ha hb).words = supply a b ha hb :=
  ⟨rfl,rfl⟩

/-- Literal consumer: compatibility, requests, physical widths and cumulative fees. -/
example {k r : ℕ} (C : ℕ) (supply : FixedLedgerBitRun.WordSupply C)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    let out := (FixedLedgerBitRun.runList C supply states hs letters hl A adj n Y h).val
    out.toFixed = CompactTailFixedLedger.runList states hs letters hl A adj n Y ∧
    out.wordRequests = 2*n ∧
    out.bits.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.bits.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.bits.bitCells ≤ out.bits.bitWork ∧ out.bits.bitWork ≤ 80*n*(C.size+1)^2 :=
  FixedLedgerBitRun.runList_spec C supply states hs letters hl A adj n Y h

example {k r : ℕ} (C : ℕ) (supply : FixedLedgerBitRun.WordSupply C)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    (FixedLedgerBitRun.runList C supply states hs letters hl A adj n Y h).val.fixedAdds = 8*n :=
  FixedLedgerBitRun.runList_fixedAdds C supply states hs letters hl A adj n Y h

/-- The indexed consumer assumes only original input heights and a legal word supplier. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (supply : FixedLedgerBitRun.WordSupply
      (workCap k r D (compactTailRunTraceExponent k r D*B.size+1))) :
    let C := workCap k r D (compactTailRunTraceExponent k r D*B.size+1)
    let out := FixedLedgerBitDriver.indexedListDriver k r D v A B hB hv hA supply
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧ out.wordRequests = 2*D ∧
    out.bitCells ≤ out.bitWork ∧ out.bitWork ≤ 80*D*(C.size+1)^2 :=
  FixedLedgerBitDriver.indexedListDriver_spec k r D v A B hB hv hA supply

private def emptyV : Vector GaussianRational 0 := #v[]
private def emptyA : Vector (GaussianRationalTable 0) 0 := #v[]

private def emptyResult (D : ℕ) :=
  FixedLedgerBitDriver.indexedListDriver 0 0 D emptyV emptyA 2 (by decide)
    (by intro i; exact Fin.elim0 i) (by intro j; exact Fin.elim0 j)
    (FixedLedgerBitRun.canonicalSupply _)

/-- The base has no return kernel or word request, but retains six root logical adds. -/
example : (emptyResult 0).observed.adds = 6 ∧
    (emptyResult 0).wordRequests = 0 ∧
    (emptyResult 0).bitWork = 0 ∧ (emptyResult 0).bitCells = 0 := by
  decide +kernel

/-- Width zero still has the kernel's terminal and traversal events. -/
example : (emptyResult 1).observed.adds = 14 ∧
    (emptyResult 1).wordRequests = 2 ∧
    (emptyResult 1).bitWork = 12 ∧ (emptyResult 1).bitCells = 4 := by
  decide +kernel

/-- Two levels catch either omission or duplication of the saved child fee. -/
example : (emptyResult 2).observed.adds = 22 ∧
    (emptyResult 2).wordRequests = 4 ∧
    (emptyResult 2).bitWork = 24 ∧ (emptyResult 2).bitCells = 8 ∧
    (emptyResult 2).observed.value.observed.assembled.arithmetic.work = 0 ∧
    (emptyResult 2).observed.value.observed.assembled.arithmetic.cells = 0 := by
  decide +kernel

example : (emptyResult 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[] : GaussianRationalTable 0),#v[],#v[]] := by
  decide +kernel

private def nonemptyV : Vector GaussianRational 1 := #v[0]
private def noLetters : Vector (GaussianRationalTable 1) 0 := #v[]

private def nonemptyBase :=
  FixedLedgerBitDriver.indexedListDriver 0 1 0 nonemptyV noLetters 2 (by decide)
    (by intro i; have hi : i = 0 := Subsingleton.elim _ _; subst i; decide)
    (by intro j; exact Fin.elim0 j) (FixedLedgerBitRun.canonicalSupply _)

/-- A zero return fee does not claim that initialization or root work is zero. -/
example : 0 < nonemptyBase.observed.value.observed.assembled.arithmetic.work ∧
    nonemptyBase.observed.adds = 6 ∧ nonemptyBase.wordRequests = 0 ∧
    nonemptyBase.bitWork = 0 ∧ nonemptyBase.bitCells = 0 := by
  decide +kernel

#print axioms FixedLedgerBitRun.runList_spec
#print axioms FixedLedgerBitRun.runList_fixedAdds
#print axioms FixedLedgerBitDriver.indexedListDriver_value_eq
#print axioms FixedLedgerBitDriver.indexedListDriver_spec

end Tests.MultivarNormFixedLedgerBitRun
