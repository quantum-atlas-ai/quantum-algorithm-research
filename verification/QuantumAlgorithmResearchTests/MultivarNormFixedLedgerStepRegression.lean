import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerStepDriver
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormFixedLedgerStep
open QuantumAlgorithmResearch.MultivarNorm
open GaussianTraversal CompactTailShared GaussianIndexGeneration

/-- Original inputs supply every cap; no words or intermediate bounds are requested. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := workCap k r D (compactTailRunTraceExponent k r D*B.size+1)
    let out := FixedLedgerStepDriver.indexedListDriver k r D v A B hB hv hA
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ (280*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ (120*D+80)*(C.size+1)^2 :=
  FixedLedgerStepDriver.indexedListDriver_spec k r D v A B hB hv hA

private theorem saved_word_fields {w : ℕ} {α : Type} {workOf cellsOf : α → ℕ}
    (out : FixedLedgerRootDriver.Result w α workOf cellsOf) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.workBits = workOf out.observed ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.cellsBits = cellsOf out.observed ∧
    out.words.workBits = out.ledger.words.workBits ∧
    out.words.cellsBits = out.ledger.words.cellsBits :=
  ⟨out.words.workValue,out.words.cellsValue,rfl,rfl⟩

/-- These are root words, bound to the final indexed scalar ledger. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let out := FixedLedgerStepDriver.indexedListDriver k r D v A B hB hv hA
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.workBits = out.observed.value.observed.assembled.arithmetic.work ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.cellsBits = out.observed.value.observed.assembled.arithmetic.cells ∧
    out.words.workBits = out.ledger.words.workBits ∧
    out.words.cellsBits = out.ledger.words.cellsBits :=
  saved_word_fields (FixedLedgerStepDriver.indexedListDriver k r D v A B hB hv hA)

/-- The actual list entry retains the whole root result, not merely its total fee. -/
example {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    let cv := CompactTailObserved.conjugates states hs v
    let adj := CompactTailObserved.adjoints states hs letters hl A
    let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
    let tails := FixedLedgerStepRun.runList C states hs letters hl A adj.arithmetic.value
      D initial.arithmetic.value h.2.2
    ∃ hw hc, (FixedLedgerStepDriver.listDriverUsing C states hs letters hl v A D h).ledger =
      FixedLedgerCodecRoot.join C cv.arithmetic.work cv.arithmetic.cells
        adj.arithmetic.work adj.arithmetic.cells initial.arithmetic.work initial.arithmetic.cells
        tails.val.paid hw hc := by
  dsimp only
  refine ⟨?_,?_,rfl⟩
  all_goals
    have hv := congrArg FixedLedger.Observed.value
      (FixedLedgerStepRun.runList C states hs letters hl A
        (CompactTailObserved.adjoints states hs letters hl A).arithmetic.value D
        (CompactTailObserved.outer states hs v
          (CompactTailObserved.conjugates states hs v).arithmetic.value).arithmetic.value
        h.2.2).property.1
    dsimp only [FixedLedgerCodecRun.Result.toFixed] at hv
    rw [hv]
  · exact h.1.2.2.2.1
  · exact h.2.1.2.2.2.1

/-- Indexing reuses the complete list root, including all four fee fields. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (FixedLedgerStepDriver.indexedListDriver k r D v A B hB hv hA).ledger =
      (FixedLedgerStepDriver.listDriverUsing (FixedLedgerStepDriver.inputCap k r D B)
        (generate r).value (generate_value r) (generate k).value (generate_value k) v A D
        (CompactTailFixedLedger.indexedListDriver_ledgerBound k r D v A B hB hv hA)).ledger := rfl

private def emptyV : Vector GaussianRational 0 := #v[]
private def emptyA : Vector (GaussianRationalTable 0) 0 := #v[]
private def emptyResult (D : ℕ) :=
  FixedLedgerStepDriver.indexedListDriver 0 0 D emptyV emptyA 2 (by decide)
    (by intro i; exact Fin.elim0 i) (by intro j; exact Fin.elim0 j)

example : (emptyResult 0).observed.adds = 6 ∧
    (emptyResult 0).work = 26 ∧ (emptyResult 0).cells = 6 ∧
    (emptyResult 0).ledger.bitWork = 18 ∧ (emptyResult 0).ledger.codecWork = 8 ∧
    (emptyResult 0).ledger.bitCells = 6 ∧ (emptyResult 0).ledger.codecCells = 0 := by
  decide +kernel

example : (emptyResult 1).observed.adds = 14 ∧
    (emptyResult 1).work = 62 ∧ (emptyResult 1).cells = 14 ∧
    (emptyResult 1).ledger.bitWork = 42 ∧ (emptyResult 1).ledger.codecWork = 20 ∧
    (emptyResult 1).ledger.bitCells = 14 ∧ (emptyResult 1).ledger.codecCells = 0 := by
  decide +kernel

example : (emptyResult 2).observed.adds = 22 ∧
    (emptyResult 2).work = 98 ∧ (emptyResult 2).cells = 22 ∧
    (emptyResult 2).ledger.bitWork = 66 ∧ (emptyResult 2).ledger.codecWork = 32 ∧
    (emptyResult 2).ledger.bitCells = 22 ∧ (emptyResult 2).ledger.codecCells = 0 ∧
    (emptyResult 2).ledger.workValue = 0 ∧ (emptyResult 2).ledger.cellsValue = 0 ∧
    (emptyResult 2).words.workBits = [] ∧ (emptyResult 2).words.cellsBits = [] := by
  decide +kernel

example : (emptyResult 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[] : GaussianRationalTable 0),#v[],#v[]] := by
  decide +kernel

/-- The complete saved step, not just the final letter table, receives the words. -/
example {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound states hs letters hl A adj Y C C) :
    let out := FixedLedgerCodecStep.step C states hs letters hl A adj Y h
    out.observed = CompactTailFixedLedger.step states hs letters hl A adj Y ∧
    out.observed.adds = 4 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ 160*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ 80*(C.size+1)^2 :=
  FixedLedgerCodecStep.step_spec C states hs letters hl A adj Y h

example {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    let out := (FixedLedgerStepRun.runList C states hs letters hl A adj n Y h).val
    out.toFixed = CompactTailFixedLedger.runList states hs letters hl A adj n Y ∧
    out.paid.bits.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.bits.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.cells ≤ out.paid.work ∧ out.paid.work ≤ 280*n*(C.size+1)^2 ∧
    out.paid.codecWork ≤ 120*n*(C.size+1)^2 :=
  FixedLedgerStepRun.runList_spec C states hs letters hl A adj n Y h

private def oneY : GaussianRationalTable 1 := #v[#v[0]]
private def noLetters : Vector (GaussianRationalTable 1) 0 := #v[]
private def oneStep : FixedLedgerCodecStep.StepResult 1 (GaussianRationalTable 1) :=
  FixedLedgerCodecStep.step 1 [0] (by decide) [] rfl noLetters noLetters oneY
    (by
      dsimp only [CompactTailFixedLedger.stepLedgerBound,FixedLedger.Merge3Bound,
        FixedLedger.AddBound,CompactTailObserved.LedgerWordBound]
      decide +kernel)
private def zeroChild := (FixedLedgerCodecRun.zero (r:=1) 1).paid
private def zeroHead : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (GaussianRationalTable 1) :=
  ⟨⟨oneY,0,0⟩,0⟩
private def reused :=
  FixedLedgerStepJoin.join 1 oneStep zeroChild zeroHead
    (FixedLedger.merge3_bound_of_total (by decide +kernel))
    (FixedLedger.merge3_bound_of_total (by decide +kernel))
private def reencoded :=
  FixedLedgerCodecJoin.join 1 oneStep.observed zeroChild zeroHead
    (FixedLedger.merge3_bound_of_total (by decide +kernel))
    (FixedLedger.merge3_bound_of_total (by decide +kernel))

/-- Even with no letters, the nonempty step's empty sum has work one. -/
example : oneStep.observed.value.arithmetic.work = 1 ∧
    oneStep.observed.value.arithmetic.cells = 0 ∧
    oneStep.words.workBits = [true] ∧ oneStep.words.cellsBits = [false] := by
  decide +kernel

/-- Re-encoding the actual step would add work 9 and one fresh Bool cons. -/
example : reused.codecWork+9 = oneStep.ledger.codecWork+reencoded.codecWork ∧
    reused.codecCells+1 = oneStep.ledger.codecCells+reencoded.codecCells ∧
    reused.bits.observed = reencoded.bits.observed := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · have hn : oneStep.cells ≤ oneStep.work := by decide +kernel
    have hz : zeroChild.cells ≤ zeroChild.work := by decide +kernel
    exact (FixedLedgerStepJoin.join_spec 1 oneStep zeroChild zeroHead
      (FixedLedger.merge3_bound_of_total (by decide +kernel))
      (FixedLedger.merge3_bound_of_total (by decide +kernel)) hn hz).1.trans
      (FixedLedgerCodecJoin.join_spec 1 oneStep.observed zeroChild zeroHead
        (FixedLedger.merge3_bound_of_total (by decide +kernel))
        (FixedLedger.merge3_bound_of_total (by decide +kernel)) hz).1.symm

private def positiveV : Vector GaussianRational 1 := #v[1]
private def positiveA : Vector (GaussianRationalTable 1) 1 := #v[#v[#v[2]]]
private theorem positiveHV : ∀ i : Fin 1, compactGaussianHeight positiveV[i] ≤ 4 := by
  intro i; have hi : i = 0 := Subsingleton.elim _ _; subst i; decide
private theorem positiveHA : ∀ j : Fin 1, ∀ i l : Fin 1,
    compactGaussianHeight positiveA[j][i][l] ≤ 4 := by
  intro j i l
  have hj : j = 0 := Subsingleton.elim _ _
  have hi : i = 0 := Subsingleton.elim _ _
  have hl : l = 0 := Subsingleton.elim _ _
  subst j; subst i; subst l; decide
private def positive := FixedLedgerStepDriver.indexedListDriver 1 1 2
  positiveV positiveA 4 (by decide) positiveHV positiveHA

/-- Nonempty values survive the new paid step and actual two-level recurrence. -/
example : positive.observed.value.observed.assembled.arithmetic.value =
    #v[(#v[#v[5]] : GaussianRationalTable 1),#v[#v[4]],#v[#v[0]]] := by
  have h := FixedLedgerStepDriver.indexedListDriver_value_eq 1 1 2
    positiveV positiveA 4 (by decide) positiveHV positiveHA
  change positive.observed = _ at h
  rw [h]
  decide +kernel

#print axioms FixedLedgerCodecStep.step_spec
#print axioms FixedLedgerStepJoin.join_spec
#print axioms FixedLedgerStepRun.runList_spec
#print axioms FixedLedgerStepDriver.indexedListDriver_spec

end Tests.MultivarNormFixedLedgerStep
