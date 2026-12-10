module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerObservedDriver
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Operand bounds following the actual fixed-addition driver

These are proof-only predicates. They cover semantic Nat sizes, not the physical
representation of native Nat or the length of an arbitrary supplied bit list.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailFixedLedger

open GaussianTraversal CompactTailShared GaussianIndexGeneration

def stepLedgerBound {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (BW BC : ℕ) : Prop :=
  let left := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => A[j][i][h]) (fun h => Y[h][l]) states)))
  let terms := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => left.arithmetic.value[j][i][h])
        (fun h => adj[j][h][l]) states)))
  let next := tableUsing states hs (fun i l =>
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.sum (fun j => terms.arithmetic.value[j][i][l]) letters))
  FixedLedger.Merge3Bound BW left.arithmetic.work terms.arithmetic.work next.arithmetic.work ∧
    FixedLedger.Merge3Bound BC left.arithmetic.cells terms.arithmetic.cells next.arithmetic.cells

theorem stepLedgerBound_iff {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) (BW BC : ℕ) :
    stepLedgerBound states hs letters hl A adj Y BW BC ↔
      CompactTailObserved.stepLedgerBound states hs letters hl A adj Y BW BC := by
  simp only [stepLedgerBound,CompactTailObserved.stepLedgerBound,FixedLedger.merge3_bound_iff]

def runLedgerBound {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → GaussianRationalTable r → ℕ → ℕ → Prop
  | 0, _, _, _ => True
  | n+1, Y, BW, BC =>
    let next := step states hs letters hl A adj Y
    let child := runList states hs letters hl A adj n next.value.arithmetic.value
    let head := CompactTailObserved.tailAdd states hs Y child.value.spine.arithmetic.value.head
    stepLedgerBound states hs letters hl A adj Y BW BC ∧
      FixedLedger.Merge3Bound BW next.value.arithmetic.work child.value.spine.arithmetic.work head.arithmetic.work ∧
      FixedLedger.Merge3Bound BC next.value.arithmetic.cells child.value.spine.arithmetic.cells head.arithmetic.cells ∧
      runLedgerBound states hs letters hl A adj n next.value.arithmetic.value BW BC

theorem runLedgerBound_iff {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r) (BW BC : ℕ) :
    runLedgerBound states hs letters hl A adj n Y BW BC ↔
      CompactTailObserved.runLedgerBound states hs letters hl A adj n Y BW BC := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    let next := step states hs letters hl A adj Y
    let child := runList states hs letters hl A adj n next.value.arithmetic.value
    let head := CompactTailObserved.tailAdd states hs Y child.value.spine.arithmetic.value.head
    change (stepLedgerBound states hs letters hl A adj Y BW BC ∧
      FixedLedger.Merge3Bound BW next.value.arithmetic.work child.value.spine.arithmetic.work head.arithmetic.work ∧
      FixedLedger.Merge3Bound BC next.value.arithmetic.cells child.value.spine.arithmetic.cells head.arithmetic.cells ∧
      runLedgerBound states hs letters hl A adj n next.value.arithmetic.value BW BC) ↔ _
    dsimp only [next,child,head]
    simp only [stepLedgerBound_iff,step_value_eq,runList_value_eq,FixedLedger.merge3_bound_iff,ih]
    rfl

def driverLedgerBound {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (D BW BC : ℕ) : Prop :=
  let cv := CompactTailObserved.conjugates states hs v
  let adj := CompactTailObserved.adjoints states hs letters hl A
  let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
  let tails := runList states hs letters hl A adj.arithmetic.value D initial.arithmetic.value
  FixedLedger.Merge4Bound BW cv.arithmetic.work adj.arithmetic.work initial.arithmetic.work
      tails.value.spine.arithmetic.work ∧
    FixedLedger.Merge4Bound BC cv.arithmetic.cells adj.arithmetic.cells initial.arithmetic.cells
      tails.value.spine.arithmetic.cells ∧
    runLedgerBound states hs letters hl A adj.arithmetic.value D initial.arithmetic.value BW BC

theorem driverLedgerBound_iff {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D BW BC : ℕ) :
    driverLedgerBound states hs letters hl v A D BW BC ↔
      CompactTailObserved.driverLedgerBound states hs letters hl v A D BW BC := by
  simp only [driverLedgerBound,CompactTailObserved.driverLedgerBound,
    runList_value_eq,FixedLedger.merge4_bound_iff,runLedgerBound_iff]

theorem indexedListDriver_ledgerBound (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := workCap k r D (compactTailRunTraceExponent k r D*B.size+1)
    driverLedgerBound (generate r).value (generate_value r)
      (generate k).value (generate_value k) v A D C C := by
  exact (driverLedgerBound_iff _ _ _ _ _ _ _ _ _).mpr
    (CompactTailObserved.indexedListDriver_ledgerBound k r D v A B hB hv hA)

theorem indexedListDriver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := workCap k r D (compactTailRunTraceExponent k r D*B.size+1)
    let out := indexedListDriver v A D
    out.value = CompactTailObserved.indexedListDriver v A D ∧
    out.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.value.observed.assembled.arithmetic.cells ≤ out.value.observed.assembled.arithmetic.work ∧
    out.value.observed.assembled.arithmetic.work ≤ C ∧
    out.adds = 8*D+6 ∧
    driverLedgerBound (generate r).value (generate_value r)
      (generate k).value (generate_value k) v A D C C := by
  have h := CompactTailObserved.indexedListDriver_spec k r D v A B hB hv hA
  refine ⟨indexedListDriver_value_eq v A D,?_,?_,?_,
    indexedListDriver_adds v A D,indexedListDriver_ledgerBound k r D v A B hB hv hA⟩
  · rw [indexedListDriver_value_eq]; exact h.1
  · rw [indexedListDriver_value_eq]; exact h.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.1

end QuantumAlgorithmResearch.MultivarNorm.CompactTailFixedLedger
