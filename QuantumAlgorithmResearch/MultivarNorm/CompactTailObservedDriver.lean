module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailObservedStages
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailList
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # One List driver with scalar, table traversal and tail assembly records

Cached values carry no historical creation observations into their consumers.
Each producer record is saved once and its observations are accumulated once.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved

open GaussianTraversal CompactTailShared

structure SpineObserved (α : Type) (n : ℕ) where
  spine : SpineRun α n
  counts : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Counts

def runList {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → GaussianRationalTable r → SpineObserved (GaussianRationalTable r) n
  | 0, _ => ⟨⟨⟨⟨gaussianRationalTable 0,[],rfl⟩,0,0⟩,1,0⟩,0⟩
  | n+1, Y =>
    let next := step states hs letters hl A adj Y
    let child := runList states hs letters hl A adj n next.arithmetic.value
    let head := tailAdd states hs Y child.spine.arithmetic.value.head
    ⟨⟨⟨child.spine.arithmetic.value.prepend head.arithmetic.value,
      next.arithmetic.work+child.spine.arithmetic.work+head.arithmetic.work,
      next.arithmetic.cells+child.spine.arithmetic.cells+head.arithmetic.cells⟩,
      child.spine.packets+1,child.spine.cons+1⟩,
      next.counts+child.counts+head.counts⟩

private def spineJoin {α : Type} {n : ℕ}
    (next : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) (child : SpineRun α n)
    (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) : SpineRun α (n+1) :=
  ⟨⟨child.arithmetic.value.prepend head.value,
    next.work+child.arithmetic.work+head.work,
    next.cells+child.arithmetic.cells+head.cells⟩,child.packets+1,child.cons+1⟩

private theorem runList_spine_succ {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r) :
    (runList states hs letters hl A adj (n+1) Y).spine =
      spineJoin (step states hs letters hl A adj Y).arithmetic
        (runList states hs letters hl A adj n (step states hs letters hl A adj Y).arithmetic.value).spine
        (tailAdd states hs Y
          (runList states hs letters hl A adj n (step states hs letters hl A adj Y).arithmetic.value).spine.arithmetic.value.head).arithmetic := rfl

private theorem runList_counts_succ {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (runList states hs letters hl A adj (n+1) Y).counts e =
      (step states hs letters hl A adj Y).counts e+
      (runList states hs letters hl A adj n (step states hs letters hl A adj Y).arithmetic.value).counts e+
      (tailAdd states hs Y
        (runList states hs letters hl A adj n (step states hs letters hl A adj Y).arithmetic.value).spine.arithmetic.value.head).counts e := rfl

theorem runList_spine_eq {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r) :
    (runList states hs letters hl A adj n Y).spine =
      CompactTailShared.runList A adj states letters n Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    rw [runList_spine_succ,tailAdd_arithmetic_eq,step_arithmetic_eq,ih]
    rfl

theorem runList_counts {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (runList states hs letters hl A adj n Y).counts e =
      n*(2*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+(2*k+2)*((r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e)) := by
  induction n generalizing Y with
  | zero =>
    change 0 = 0*_
    exact (Nat.zero_mul _).symm
  | succ n ih =>
    rw [runList_counts_succ,tailAdd_counts,ih,step_counts]
    ring

structure DriverObserved (α : Type) where
  assembled : AssembledRun α
  counts : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Counts

def listDriver {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    DriverObserved (Vector (GaussianRationalTable r) (D+1)) :=
  let states := List.finRange r
  let letters := List.finRange k
  let cv := conjugates states rfl v
  let adj := adjoints states rfl letters rfl A
  let initial := outer states rfl v cv.arithmetic.value
  let tails := runList states rfl letters rfl A adj.arithmetic.value D initial.arithmetic.value
  let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.spine.arithmetic.value
  ⟨⟨⟨out.value,cv.arithmetic.work+adj.arithmetic.work+initial.arithmetic.work+
      tails.spine.arithmetic.work,
    cv.arithmetic.cells+adj.arithmetic.cells+initial.arithmetic.cells+
      tails.spine.arithmetic.cells⟩,
    ⟨tails.spine.packets,tails.spine.cons+1,out.calls,out.pushes,1,D+1⟩⟩,
    cv.counts+adj.counts+initial.counts+tails.counts⟩

theorem listDriver_assembled_eq {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriver v A D).assembled = CompactTailShared.listDriver v A D := by
  simp only [listDriver,conjugates_arithmetic_eq,adjoints_arithmetic_eq,
    outer_arithmetic_eq,runList_spine_eq,CompactTailShared.listDriver]

theorem listDriver_arithmetic_eq {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriver v A D).assembled.arithmetic = indexedDriver v A D := by
  rw [listDriver_assembled_eq,CompactTailShared.listDriver_arithmetic_eq]

theorem listDriver_counts {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (listDriver v A D).counts e =
      (2*D+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+(1+(2*D+1)*(k+1)*(r+1))*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  simp only [listDriver,Pi.add_apply,conjugates_counts,adjoints_counts,
    outer_counts,runList_counts]
  ring

theorem listDriver_assembly {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriver v A D).assembled.assembly = ⟨D+1,D+1,D+2,D+1,1,D+1⟩ := by
  rw [listDriver_assembled_eq,CompactTailShared.listDriver_counts]

theorem listDriver_table_events {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (listDriver v A D).counts =
      (2*D+1)*(14*k+6)+(1+(2*D+1)*(k+1)*(r+1))*(14*r+6) := by
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal,listDriver_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]
  ring

theorem listDriver_selected_events {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (listDriver v A D).counts+(listDriver v A D).assembled.assembly.events =
      (2*D+1)*(14*k+6)+(1+(2*D+1)*(k+1)*(r+1))*(14*r+6)+(4*D+6) := by
  rw [listDriver_table_events,listDriver_assembled_eq,CompactTailShared.listDriver_events]

theorem listDriver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (listDriver v A D).assembled.arithmetic.value = compactTailTables v A D ∧
    (listDriver v A D).assembled.arithmetic.cells ≤ (listDriver v A D).assembled.arithmetic.work ∧
    (listDriver v A D).assembled.arithmetic.work ≤
      workCap k r D (compactTailRunTraceExponent k r D*B.size+1) ∧
    (listDriver v A D).assembled.assembly = ⟨D+1,D+1,D+2,D+1,1,D+1⟩ ∧
    ∀ e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event, (listDriver v A D).counts e =
      (2*D+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+(1+(2*D+1)*(k+1)*(r+1))*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  have h := CompactTailShared.listDriver_spec k r D v A B hB hv hA
  rw [listDriver_assembled_eq]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,listDriver_counts v A D⟩

end QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved
