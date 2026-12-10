module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitRun
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # An indexed driver using the persistent bit-return recursion

Initialization, step/head producers and root merges retain their native source
implementations. Only the recursive-return bit kernels enter the new bit ledger.
No tail word is presented as a representation of the larger root scalar ledger.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitDriver

open GaussianTraversal CompactTailShared GaussianIndexGeneration

structure Result (α : Type) where
  observed : α
  bitWork : ℕ
  bitCells : ℕ
  wordRequests : ℕ

def listDriverUsing {k r : ℕ} (C : ℕ) (supply : FixedLedgerBitRun.WordSupply C)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    Result (FixedLedger.Observed
      (CompactTailObserved.DriverObserved (Vector (GaussianRationalTable r) (D+1)))) :=
  let cv := CompactTailObserved.conjugates states hs v
  let adj := CompactTailObserved.adjoints states hs letters hl A
  let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
  let tails := FixedLedgerBitRun.runList C supply states hs letters hl A adj.arithmetic.value
    D initial.arithmetic.value h.2.2
  let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.val.bits.observed.spine.arithmetic.value
  let work := FixedLedger.merge4 cv.arithmetic.work adj.arithmetic.work
    initial.arithmetic.work tails.val.bits.observed.spine.arithmetic.work
  let cells := FixedLedger.merge4 cv.arithmetic.cells adj.arithmetic.cells
    initial.arithmetic.cells tails.val.bits.observed.spine.arithmetic.cells
  ⟨⟨⟨⟨⟨out.value,work.value,cells.value⟩,
    ⟨tails.val.bits.observed.spine.packets,tails.val.bits.observed.spine.cons+1,
      out.calls,out.pushes,1,D+1⟩⟩,
    cv.counts+adj.counts+initial.counts+tails.val.bits.observed.counts⟩,
    tails.val.fixedAdds+work.adds+cells.adds⟩,
    tails.val.bits.bitWork,tails.val.bits.bitCells,tails.val.wordRequests⟩

theorem listDriverUsing_value_eq {k r : ℕ} (C : ℕ)
    (supply : FixedLedgerBitRun.WordSupply C)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    (listDriverUsing C supply states hs letters hl v A D h).observed =
      CompactTailFixedLedger.listDriverUsing states hs letters hl v A D := by
  let cv := CompactTailObserved.conjugates states hs v
  let adj := CompactTailObserved.adjoints states hs letters hl A
  let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
  let tails := FixedLedgerBitRun.runList C supply states hs letters hl A adj.arithmetic.value
    D initial.arithmetic.value h.2.2
  have hv := congrArg FixedLedger.Observed.value tails.property.1
  have ha := congrArg FixedLedger.Observed.adds tails.property.1
  change tails.val.bits.observed = _ at hv
  change tails.val.fixedAdds = _ at ha
  dsimp only [listDriverUsing,CompactTailFixedLedger.listDriverUsing]
  rw [hv,ha]

theorem listDriverUsing_spec {k r : ℕ} (C : ℕ)
    (supply : FixedLedgerBitRun.WordSupply C)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    let out := listDriverUsing C supply states hs letters hl v A D h
    out.observed = CompactTailFixedLedger.listDriverUsing states hs letters hl v A D ∧
    out.observed.adds = 8*D+6 ∧ out.wordRequests = 2*D ∧
    out.bitCells ≤ out.bitWork ∧ out.bitWork ≤ 80*D*(C.size+1)^2 := by
  let cv := CompactTailObserved.conjugates states hs v
  let adj := CompactTailObserved.adjoints states hs letters hl A
  let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
  have ht := (FixedLedgerBitRun.runList C supply states hs letters hl A adj.arithmetic.value
    D initial.arithmetic.value h.2.2).property
  refine ⟨listDriverUsing_value_eq C supply states hs letters hl v A D h,?_,
    ht.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2⟩
  rw [listDriverUsing_value_eq,CompactTailFixedLedger.listDriverUsing_adds]

abbrev inputCap (k r D B : ℕ) :=
  workCap k r D (compactTailRunTraceExponent k r D*B.size+1)

def indexedListDriver (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (supply : FixedLedgerBitRun.WordSupply (inputCap k r D B)) :
    Result (FixedLedger.Observed
      (CompactTailObserved.IndexedDriverObserved (Vector (GaussianRationalTable r) (D+1)))) :=
  let states := generate r
  let letters := generate k
  let core := listDriverUsing (inputCap k r D B) supply states.value (generate_value r)
    letters.value (generate_value k) v A D
    (CompactTailFixedLedger.indexedListDriver_ledgerBound k r D v A B hB hv hA)
  ⟨⟨⟨core.observed.value,states.checks+letters.checks,states.cons+letters.cons,
    states.tailCalls+letters.tailCalls⟩,core.observed.adds⟩,
    core.bitWork,core.bitCells,core.wordRequests⟩

theorem indexedListDriver_value_eq (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (supply : FixedLedgerBitRun.WordSupply (inputCap k r D B)) :
    (indexedListDriver k r D v A B hB hv hA supply).observed =
      CompactTailFixedLedger.indexedListDriver v A D := by
  simp only [indexedListDriver,listDriverUsing_value_eq,CompactTailFixedLedger.indexedListDriver]

theorem indexedListDriver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (supply : FixedLedgerBitRun.WordSupply (inputCap k r D B)) :
    let C := inputCap k r D B
    let out := indexedListDriver k r D v A B hB hv hA supply
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧ out.wordRequests = 2*D ∧
    out.bitCells ≤ out.bitWork ∧ out.bitWork ≤ 80*D*(C.size+1)^2 := by
  have h := CompactTailFixedLedger.indexedListDriver_spec k r D v A B hB hv hA
  have hr := listDriverUsing_spec (inputCap k r D B) supply
    (generate r).value (generate_value r) (generate k).value (generate_value k) v A D
    (CompactTailFixedLedger.indexedListDriver_ledgerBound k r D v A B hB hv hA)
  dsimp only
  refine ⟨indexedListDriver_value_eq k r D v A B hB hv hA supply,?_,?_,?_,?_,
    hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2⟩
  · rw [indexedListDriver_value_eq]; exact h.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.2.2.1

end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerBitDriver
