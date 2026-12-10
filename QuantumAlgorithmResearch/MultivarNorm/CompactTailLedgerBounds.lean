module

public import QuantumAlgorithmResearch.MultivarNorm.IndexedTailObservedDriver
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Operand and prefix-sum widths at the actual fixed scalar-ledger merges

These are proof-only properties of the saved source records. They add no
runtime trace and do not price natural-number addition or observer arithmetic.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved

open GaussianTraversal CompactTailShared GaussianIndexGeneration

def LedgerWordBound (B x : ℕ) : Prop :=
  x ≤ B ∧ x.size ≤ B.size

def Merge3Bound (B a b c : ℕ) : Prop :=
  LedgerWordBound B a ∧ LedgerWordBound B b ∧ LedgerWordBound B c ∧
    LedgerWordBound B (a+b) ∧ LedgerWordBound B (a+b+c)

def Merge4Bound (B a b c d : ℕ) : Prop :=
  LedgerWordBound B a ∧ LedgerWordBound B b ∧ LedgerWordBound B c ∧
    LedgerWordBound B d ∧ LedgerWordBound B (a+b) ∧
    LedgerWordBound B (a+b+c) ∧ LedgerWordBound B (a+b+c+d)

theorem ledgerWordBound_of_le {B x : ℕ} (h : x ≤ B) : LedgerWordBound B x :=
  ⟨h,Nat.size_le_size h⟩

theorem merge3Bound_of_total {B a b c : ℕ} (h : a+b+c ≤ B) :
    Merge3Bound B a b c := by
  refine ⟨ledgerWordBound_of_le ?_,ledgerWordBound_of_le ?_,
    ledgerWordBound_of_le ?_,ledgerWordBound_of_le ?_,ledgerWordBound_of_le h⟩ <;> omega

theorem merge4Bound_of_total {B a b c d : ℕ} (h : a+b+c+d ≤ B) :
    Merge4Bound B a b c d := by
  refine ⟨ledgerWordBound_of_le ?_,ledgerWordBound_of_le ?_,
    ledgerWordBound_of_le ?_,ledgerWordBound_of_le ?_,ledgerWordBound_of_le ?_,
    ledgerWordBound_of_le ?_,ledgerWordBound_of_le h⟩ <;> omega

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
  Merge3Bound BW left.arithmetic.work terms.arithmetic.work next.arithmetic.work ∧
    Merge3Bound BC left.arithmetic.cells terms.arithmetic.cells next.arithmetic.cells

theorem stepLedgerBound_of_le {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k) (A adj : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) (BW BC : ℕ)
    (hw : (step states hs letters hl A adj Y).arithmetic.work ≤ BW)
    (hc : (step states hs letters hl A adj Y).arithmetic.cells ≤ BC) :
    stepLedgerBound states hs letters hl A adj Y BW BC := by
  exact ⟨merge3Bound_of_total hw,merge3Bound_of_total hc⟩

def runLedgerBound {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → GaussianRationalTable r → ℕ → ℕ → Prop
  | 0, _, _, _ => True
  | n+1, Y, BW, BC =>
    let next := step states hs letters hl A adj Y
    let child := runList states hs letters hl A adj n next.arithmetic.value
    let head := tailAdd states hs Y child.spine.arithmetic.value.head
    stepLedgerBound states hs letters hl A adj Y BW BC ∧
      Merge3Bound BW next.arithmetic.work child.spine.arithmetic.work head.arithmetic.work ∧
      Merge3Bound BC next.arithmetic.cells child.spine.arithmetic.cells head.arithmetic.cells ∧
      runLedgerBound states hs letters hl A adj n next.arithmetic.value BW BC

theorem runLedgerBound_of_le {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k) (A adj : Vector (GaussianRationalTable r) k)
    (n : ℕ) (Y : GaussianRationalTable r) (BW BC : ℕ)
    (hw : (runList states hs letters hl A adj n Y).spine.arithmetic.work ≤ BW)
    (hc : (runList states hs letters hl A adj n Y).spine.arithmetic.cells ≤ BC) :
    runLedgerBound states hs letters hl A adj n Y BW BC := by
  induction n generalizing Y BW BC with
  | zero => trivial
  | succ n ih =>
    let next := step states hs letters hl A adj Y
    let child := runList states hs letters hl A adj n next.arithmetic.value
    let head := tailAdd states hs Y child.spine.arithmetic.value.head
    change next.arithmetic.work+child.spine.arithmetic.work+head.arithmetic.work ≤ BW at hw
    change next.arithmetic.cells+child.spine.arithmetic.cells+head.arithmetic.cells ≤ BC at hc
    change stepLedgerBound states hs letters hl A adj Y BW BC ∧
      Merge3Bound BW next.arithmetic.work child.spine.arithmetic.work head.arithmetic.work ∧
      Merge3Bound BC next.arithmetic.cells child.spine.arithmetic.cells head.arithmetic.cells ∧
      runLedgerBound states hs letters hl A adj n next.arithmetic.value BW BC
    refine ⟨?_,merge3Bound_of_total hw,merge3Bound_of_total hc,?_⟩
    · exact stepLedgerBound_of_le states hs letters hl A adj Y BW BC
        (by change next.arithmetic.work ≤ BW; omega)
        (by change next.arithmetic.cells ≤ BC; omega)
    · exact ih next.arithmetic.value BW BC
        (by change child.spine.arithmetic.work ≤ BW; omega)
        (by change child.spine.arithmetic.cells ≤ BC; omega)

def driverLedgerBound {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (D BW BC : ℕ) : Prop :=
  let cv := conjugates states hs v
  let adj := adjoints states hs letters hl A
  let initial := outer states hs v cv.arithmetic.value
  let tails := runList states hs letters hl A adj.arithmetic.value D initial.arithmetic.value
  Merge4Bound BW cv.arithmetic.work adj.arithmetic.work initial.arithmetic.work
      tails.spine.arithmetic.work ∧
    Merge4Bound BC cv.arithmetic.cells adj.arithmetic.cells initial.arithmetic.cells
      tails.spine.arithmetic.cells ∧
    runLedgerBound states hs letters hl A adj.arithmetic.value D initial.arithmetic.value BW BC

theorem driverLedgerBound_of_le {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D BW BC : ℕ)
    (hw : (listDriverUsing states hs letters hl v A D).assembled.arithmetic.work ≤ BW)
    (hc : (listDriverUsing states hs letters hl v A D).assembled.arithmetic.cells ≤ BC) :
    driverLedgerBound states hs letters hl v A D BW BC := by
  let cv := conjugates states hs v
  let adj := adjoints states hs letters hl A
  let initial := outer states hs v cv.arithmetic.value
  let tails := runList states hs letters hl A adj.arithmetic.value D initial.arithmetic.value
  change cv.arithmetic.work+adj.arithmetic.work+initial.arithmetic.work+
    tails.spine.arithmetic.work ≤ BW at hw
  change cv.arithmetic.cells+adj.arithmetic.cells+initial.arithmetic.cells+
    tails.spine.arithmetic.cells ≤ BC at hc
  change Merge4Bound BW cv.arithmetic.work adj.arithmetic.work initial.arithmetic.work
      tails.spine.arithmetic.work ∧
    Merge4Bound BC cv.arithmetic.cells adj.arithmetic.cells initial.arithmetic.cells
      tails.spine.arithmetic.cells ∧
    runLedgerBound states hs letters hl A adj.arithmetic.value D initial.arithmetic.value BW BC
  refine ⟨merge4Bound_of_total hw,merge4Bound_of_total hc,?_⟩
  exact runLedgerBound_of_le states hs letters hl A adj.arithmetic.value D
    initial.arithmetic.value BW BC
    (by change tails.spine.arithmetic.work ≤ BW; omega)
    (by change tails.spine.arithmetic.cells ≤ BC; omega)

theorem listDriverUsing_ledgerBound {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    driverLedgerBound states hs letters hl v A D
      (listDriverUsing states hs letters hl v A D).assembled.arithmetic.work
      (listDriverUsing states hs letters hl v A D).assembled.arithmetic.cells :=
  driverLedgerBound_of_le states hs letters hl v A D _ _ le_rfl le_rfl

theorem indexedListDriver_ledgerBound (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := workCap k r D (compactTailRunTraceExponent k r D*B.size+1)
    driverLedgerBound (generate r).value (generate_value r)
      (generate k).value (generate_value k) v A D C C := by
  have h := indexedListDriver_spec k r D v A B hB hv hA
  exact driverLedgerBound_of_le (generate r).value (generate_value r)
    (generate k).value (generate_value k) v A D _ _ h.2.2.1 (h.2.1.trans h.2.2.1)

end QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved
