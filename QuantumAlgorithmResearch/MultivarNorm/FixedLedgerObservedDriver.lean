module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerAddition
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # A tail driver whose fixed scalar ledgers consume observed additions -/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailFixedLedger

open GaussianTraversal CompactTailShared GaussianIndexGeneration
open FixedLedger (merge3 merge4)

def step {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :
    FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (GaussianRationalTable r)) :=
  let left := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => A[j][i][h]) (fun h => Y[h][l]) states)))
  let terms := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => left.arithmetic.value[j][i][h])
        (fun h => adj[j][h][l]) states)))
  let next := tableUsing states hs (fun i l =>
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.sum (fun j => terms.arithmetic.value[j][i][l]) letters))
  let work := merge3 left.arithmetic.work terms.arithmetic.work next.arithmetic.work
  let cells := merge3 left.arithmetic.cells terms.arithmetic.cells next.arithmetic.cells
  ⟨⟨⟨next.arithmetic.value,work.value,cells.value⟩,
    left.counts+terms.counts+next.counts⟩,work.adds+cells.adds⟩

theorem step_value_eq {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :
    (step states hs letters hl A adj Y).value = CompactTailObserved.step states hs letters hl A adj Y := rfl

theorem step_adds {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :
    (step states hs letters hl A adj Y).adds = 4 := rfl

def join {α : Type} {n : ℕ} (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n)) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) :
    FixedLedger.Observed (CompactTailObserved.SpineObserved α (n+1)) :=
  let work := merge3 next.value.arithmetic.work child.value.spine.arithmetic.work head.arithmetic.work
  let cells := merge3 next.value.arithmetic.cells child.value.spine.arithmetic.cells head.arithmetic.cells
  ⟨⟨⟨⟨child.value.spine.arithmetic.value.prepend head.arithmetic.value,work.value,cells.value⟩,
    child.value.spine.packets+1,child.value.spine.cons+1⟩,
    next.value.counts+child.value.counts+head.counts⟩,
    next.adds+child.adds+work.adds+cells.adds⟩

theorem join_value {α : Type} {n : ℕ} (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n)) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) :
    (join next child head).value =
      ⟨⟨⟨child.value.spine.arithmetic.value.prepend head.arithmetic.value,
        next.value.arithmetic.work+child.value.spine.arithmetic.work+head.arithmetic.work,
        next.value.arithmetic.cells+child.value.spine.arithmetic.cells+head.arithmetic.cells⟩,
        child.value.spine.packets+1,child.value.spine.cons+1⟩,
        next.value.counts+child.value.counts+head.counts⟩ := rfl

theorem join_adds {α : Type} {n : ℕ} (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n)) (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) :
    (join next child head).adds = next.adds+child.adds+4 := by
  change next.adds+child.adds+2+2 = next.adds+child.adds+4
  omega

def runList {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → GaussianRationalTable r →
      FixedLedger.Observed (CompactTailObserved.SpineObserved (GaussianRationalTable r) n)
  | 0, _ => ⟨⟨⟨⟨⟨gaussianRationalTable 0,[],rfl⟩,0,0⟩,1,0⟩,0⟩,0⟩
  | n+1, Y =>
    let next := step states hs letters hl A adj Y
    let child := runList states hs letters hl A adj n next.value.arithmetic.value
    let head := CompactTailObserved.tailAdd states hs Y child.value.spine.arithmetic.value.head
    join next child head

theorem runList_value_eq {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r) :
    (runList states hs letters hl A adj n Y).value =
      CompactTailObserved.runList states hs letters hl A adj n Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    change (join (step states hs letters hl A adj Y)
      (runList states hs letters hl A adj n (step states hs letters hl A adj Y).value.arithmetic.value)
      (CompactTailObserved.tailAdd states hs Y
        (runList states hs letters hl A adj n
          (step states hs letters hl A adj Y).value.arithmetic.value).value.spine.arithmetic.value.head)).value = _
    rw [join_value]
    simp only [step_value_eq,ih]
    rfl

theorem runList_adds {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r) :
    (runList states hs letters hl A adj n Y).adds = 8*n := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    change (join (step states hs letters hl A adj Y)
      (runList states hs letters hl A adj n (step states hs letters hl A adj Y).value.arithmetic.value)
      (CompactTailObserved.tailAdd states hs Y
        (runList states hs letters hl A adj n
          (step states hs letters hl A adj Y).value.arithmetic.value).value.spine.arithmetic.value.head)).adds = _
    rw [join_adds,step_adds,ih]
    omega

def listDriverUsing {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    FixedLedger.Observed (CompactTailObserved.DriverObserved (Vector (GaussianRationalTable r) (D+1))) :=
  let cv := CompactTailObserved.conjugates states hs v
  let adj := CompactTailObserved.adjoints states hs letters hl A
  let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
  let tails := runList states hs letters hl A adj.arithmetic.value D initial.arithmetic.value
  let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.value.spine.arithmetic.value
  let work := merge4 cv.arithmetic.work adj.arithmetic.work initial.arithmetic.work
    tails.value.spine.arithmetic.work
  let cells := merge4 cv.arithmetic.cells adj.arithmetic.cells initial.arithmetic.cells
    tails.value.spine.arithmetic.cells
  ⟨⟨⟨⟨out.value,work.value,cells.value⟩,
    ⟨tails.value.spine.packets,tails.value.spine.cons+1,out.calls,out.pushes,1,D+1⟩⟩,
    cv.counts+adj.counts+initial.counts+tails.value.counts⟩,tails.adds+work.adds+cells.adds⟩

theorem listDriverUsing_value_eq {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriverUsing states hs letters hl v A D).value = CompactTailObserved.listDriverUsing states hs letters hl v A D := by
  simp only [listDriverUsing,runList_value_eq,FixedLedger.merge4_spec]
  rfl

theorem listDriverUsing_adds {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriverUsing states hs letters hl v A D).adds = 8*D+6 := by
  simp only [listDriverUsing,runList_adds,FixedLedger.merge4_spec]

def indexedListDriver {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    FixedLedger.Observed (CompactTailObserved.IndexedDriverObserved (Vector (GaussianRationalTable r) (D+1))) :=
  let states := generate r
  let letters := generate k
  let core := listDriverUsing states.value (generate_value r) letters.value (generate_value k) v A D
  ⟨⟨core.value,states.checks+letters.checks,states.cons+letters.cons,
    states.tailCalls+letters.tailCalls⟩,core.adds⟩

theorem indexedListDriver_value_eq {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (indexedListDriver v A D).value = CompactTailObserved.indexedListDriver v A D := by
  simp only [indexedListDriver,listDriverUsing_value_eq,CompactTailObserved.indexedListDriver]

theorem indexedListDriver_adds {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (indexedListDriver v A D).adds = 8*D+6 :=
  listDriverUsing_adds _ _ _ _ v A D

theorem indexedListDriver_selected_events {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    let out := indexedListDriver v A D
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal out.value.observed.counts+out.value.observed.assembled.assembly.events+
      out.value.indexEvents+out.adds =
      (2*D+1)*(14*k+6)+(1+(2*D+1)*(k+1)*(r+1))*(14*r+6)+
        (4*D+6)+(3*(r+k)+2)+(8*D+6) := by
  dsimp only
  rw [indexedListDriver_value_eq,CompactTailObserved.indexedListDriver_selected_events,indexedListDriver_adds]

end QuantumAlgorithmResearch.MultivarNorm.CompactTailFixedLedger
