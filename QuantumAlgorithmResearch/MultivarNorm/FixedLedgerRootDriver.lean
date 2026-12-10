module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecDriver
public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecRoot
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Original-input driver with actual paid root words

The root reuses the actual paid tail result and encodes each initialization
ledger pair separately. Its two decoded values become the final scalar fields.
The retained words represent those fields, and all fees are source tariffs.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedgerRootDriver

open GaussianTraversal CompactTailShared GaussianIndexGeneration

structure Result (w : ℕ) (α : Type) (workOf cellsOf : α → ℕ) where
  observed : α
  ledger : FixedLedgerCodecRoot.Result w
  workValue_eq : ledger.workValue = workOf observed
  cellsValue_eq : ledger.cellsValue = cellsOf observed

def Result.words {w : ℕ} {α : Type} {workOf cellsOf : α → ℕ}
    (out : Result w α workOf cellsOf) :
    FixedLedgerBitJoin.Words w (workOf out.observed) (cellsOf out.observed) :=
  ⟨out.ledger.words.workBits,out.ledger.words.cellsBits,
    out.ledger.words.workLength,out.ledger.words.cellsLength,
    out.ledger.words.workValue.trans out.workValue_eq,
    out.ledger.words.cellsValue.trans out.cellsValue_eq⟩

def Result.work {w : ℕ} {α : Type} {workOf cellsOf : α → ℕ}
    (out : Result w α workOf cellsOf) : ℕ := out.ledger.work
def Result.cells {w : ℕ} {α : Type} {workOf cellsOf : α → ℕ}
    (out : Result w α workOf cellsOf) : ℕ := out.ledger.cells

abbrev ListResult (w : ℕ) (α : Type) :=
  Result w (FixedLedger.Observed (CompactTailObserved.DriverObserved α))
    (fun x => x.value.assembled.arithmetic.work)
    (fun x => x.value.assembled.arithmetic.cells)

abbrev IndexedResult (w : ℕ) (α : Type) :=
  Result w (FixedLedger.Observed (CompactTailObserved.IndexedDriverObserved α))
    (fun x => x.value.observed.assembled.arithmetic.work)
    (fun x => x.value.observed.assembled.arithmetic.cells)

def listDriverUsing {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    ListResult C.size (Vector (GaussianRationalTable r) (D+1)) :=
  let cv := CompactTailObserved.conjugates states hs v
  let adj := CompactTailObserved.adjoints states hs letters hl A
  let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
  let tails := FixedLedgerCodecRun.runList C states hs letters hl A adj.arithmetic.value
    D initial.arithmetic.value h.2.2
  have hv := congrArg FixedLedger.Observed.value tails.property.1
  let ledger := FixedLedgerCodecRoot.join C cv.arithmetic.work cv.arithmetic.cells
    adj.arithmetic.work adj.arithmetic.cells initial.arithmetic.work initial.arithmetic.cells
    tails.val.paid
    (by rw [show tails.val.paid.bits.observed = _ from hv]
        exact h.1.2.2.2.1)
    (by rw [show tails.val.paid.bits.observed = _ from hv]
        exact h.2.1.2.2.2.1)
  let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.val.paid.bits.observed.spine.arithmetic.value
  ⟨⟨⟨⟨⟨out.value,ledger.workValue,ledger.cellsValue⟩,
    ⟨tails.val.paid.bits.observed.spine.packets,tails.val.paid.bits.observed.spine.cons+1,
      out.calls,out.pushes,1,D+1⟩⟩,
    cv.counts+adj.counts+initial.counts+tails.val.paid.bits.observed.counts⟩,
    tails.val.fixedAdds+6⟩,ledger,rfl,rfl⟩

theorem listDriverUsing_value_eq {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    (listDriverUsing C states hs letters hl v A D h).observed =
      CompactTailFixedLedger.listDriverUsing states hs letters hl v A D := by
  let cv := CompactTailObserved.conjugates states hs v
  let adj := CompactTailObserved.adjoints states hs letters hl A
  let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
  let tails := FixedLedgerCodecRun.runList C states hs letters hl A adj.arithmetic.value
    D initial.arithmetic.value h.2.2
  have hv := congrArg FixedLedger.Observed.value tails.property.1
  have ha := congrArg FixedLedger.Observed.adds tails.property.1
  change tails.val.paid.bits.observed = _ at hv
  change tails.val.fixedAdds = _ at ha
  have hw : cv.arithmetic.work+adj.arithmetic.work+initial.arithmetic.work+
      tails.val.paid.bits.observed.spine.arithmetic.work ≤ C := by
    rw [hv]; exact h.1.2.2.2.1
  have hc : cv.arithmetic.cells+adj.arithmetic.cells+initial.arithmetic.cells+
      tails.val.paid.bits.observed.spine.arithmetic.cells ≤ C := by
    rw [hv]; exact h.2.1.2.2.2.1
  have hj := FixedLedgerCodecRoot.join_spec C cv.arithmetic.work cv.arithmetic.cells
    adj.arithmetic.work adj.arithmetic.cells initial.arithmetic.work initial.arithmetic.cells
    tails.val.paid hw hc tails.property.2.2.2.1
  dsimp only [listDriverUsing,CompactTailFixedLedger.listDriverUsing]
  rw [hj.1,hj.2.1,hv,ha]
  rfl

theorem listDriverUsing_spec {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    let out := listDriverUsing C states hs letters hl v A D h
    out.observed = CompactTailFixedLedger.listDriverUsing states hs letters hl v A D ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ (140*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ (60*D+80)*(C.size+1)^2 := by
  let cv := CompactTailObserved.conjugates states hs v
  let adj := CompactTailObserved.adjoints states hs letters hl A
  let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
  let tails := FixedLedgerCodecRun.runList C states hs letters hl A adj.arithmetic.value
    D initial.arithmetic.value h.2.2
  have hv := congrArg FixedLedger.Observed.value tails.property.1
  change tails.val.paid.bits.observed = _ at hv
  have hw : cv.arithmetic.work+adj.arithmetic.work+initial.arithmetic.work+
      tails.val.paid.bits.observed.spine.arithmetic.work ≤ C := by
    rw [hv]; exact h.1.2.2.2.1
  have hc : cv.arithmetic.cells+adj.arithmetic.cells+initial.arithmetic.cells+
      tails.val.paid.bits.observed.spine.arithmetic.cells ≤ C := by
    rw [hv]; exact h.2.1.2.2.2.1
  have hj := FixedLedgerCodecRoot.join_spec C cv.arithmetic.work cv.arithmetic.cells
    adj.arithmetic.work adj.arithmetic.cells initial.arithmetic.work initial.arithmetic.cells
    tails.val.paid hw hc tails.property.2.2.2.1
  have hb := FixedLedgerCodecRoot.join_bound C cv.arithmetic.work cv.arithmetic.cells
    adj.arithmetic.work adj.arithmetic.cells initial.arithmetic.work initial.arithmetic.cells
    tails.val.paid hw hc tails.property.2.2.2.1 tails.property.2.2.2.2.1
  dsimp only
  refine ⟨listDriverUsing_value_eq C states hs letters hl v A D h,?_,
    hj.2.2.1,hj.2.2.2.1,hb.1,hb.2,?_⟩
  · rw [listDriverUsing_value_eq,CompactTailFixedLedger.listDriverUsing_adds]
  · change (FixedLedgerCodecRoot.join C _ _ _ _ _ _ tails.val.paid hw hc).codecWork ≤ _
    calc
      _ ≤ tails.val.paid.codecWork+80*(C.size+1)^2 := hj.2.2.2.2.2.1
      _ ≤ 60*D*(C.size+1)^2+80*(C.size+1)^2 :=
        Nat.add_le_add_right tails.property.2.2.2.2.2 _
      _ = (60*D+80)*(C.size+1)^2 := by ring

abbrev inputCap (k r D B : ℕ) := FixedLedgerCodecDriver.inputCap k r D B

def indexedListDriver (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    IndexedResult (inputCap k r D B).size
      (Vector (GaussianRationalTable r) (D+1)) :=
  let states := generate r
  let letters := generate k
  let core := listDriverUsing (inputCap k r D B) states.value (generate_value r)
    letters.value (generate_value k) v A D
    (CompactTailFixedLedger.indexedListDriver_ledgerBound k r D v A B hB hv hA)
  ⟨⟨⟨core.observed.value,states.checks+letters.checks,states.cons+letters.cons,
    states.tailCalls+letters.tailCalls⟩,core.observed.adds⟩,
    core.ledger,core.workValue_eq,core.cellsValue_eq⟩

theorem indexedListDriver_value_eq (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (indexedListDriver k r D v A B hB hv hA).observed =
      CompactTailFixedLedger.indexedListDriver v A D := by
  simp only [indexedListDriver,listDriverUsing_value_eq,CompactTailFixedLedger.indexedListDriver]

theorem indexedListDriver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := inputCap k r D B
    let out := indexedListDriver k r D v A B hB hv hA
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ (140*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ (60*D+80)*(C.size+1)^2 := by
  have h := CompactTailFixedLedger.indexedListDriver_spec k r D v A B hB hv hA
  have hr := listDriverUsing_spec (inputCap k r D B)
    (generate r).value (generate_value r) (generate k).value (generate_value k) v A D
    (CompactTailFixedLedger.indexedListDriver_ledgerBound k r D v A B hB hv hA)
  dsimp only
  refine ⟨indexedListDriver_value_eq k r D v A B hB hv hA,?_,?_,?_,?_,
    hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2⟩
  · rw [indexedListDriver_value_eq]; exact h.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.2.2.1

end QuantumAlgorithmResearch.MultivarNorm.FixedLedgerRootDriver
