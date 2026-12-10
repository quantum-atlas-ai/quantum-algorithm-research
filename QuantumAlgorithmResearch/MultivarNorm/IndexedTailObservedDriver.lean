module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianIndexGeneration
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailObservedDriver
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # The observed tail driver consuming its two actual generated index lists -/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved

open GaussianTraversal CompactTailShared GaussianIndexGeneration

def listDriverUsing {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    DriverObserved (Vector (GaussianRationalTable r) (D+1)) :=
  let cv := conjugates states hs v
  let adj := adjoints states hs letters hl A
  let initial := outer states hs v cv.arithmetic.value
  let tails := runList states hs letters hl A adj.arithmetic.value D initial.arithmetic.value
  let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.spine.arithmetic.value
  ⟨⟨⟨out.value,cv.arithmetic.work+adj.arithmetic.work+initial.arithmetic.work+
      tails.spine.arithmetic.work,
    cv.arithmetic.cells+adj.arithmetic.cells+initial.arithmetic.cells+
      tails.spine.arithmetic.cells⟩,
    ⟨tails.spine.packets,tails.spine.cons+1,out.calls,out.pushes,1,D+1⟩⟩,
    cv.counts+adj.counts+initial.counts+tails.counts⟩

theorem listDriverUsing_eq {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    listDriverUsing states hs letters hl v A D = listDriver v A D := by
  subst states
  subst letters
  rfl

structure IndexedDriverObserved (α : Type) where
  observed : DriverObserved α
  indexChecks : ℕ
  indexCons : ℕ
  indexTailCalls : ℕ

def indexedListDriver {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    IndexedDriverObserved (Vector (GaussianRationalTable r) (D+1)) :=
  let states := generate r
  let letters := generate k
  let core := listDriverUsing states.value (generate_value r)
    letters.value (generate_value k) v A D
  ⟨core,states.checks+letters.checks,states.cons+letters.cons,
    states.tailCalls+letters.tailCalls⟩

theorem indexedListDriver_observed_eq {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (indexedListDriver v A D).observed = listDriver v A D := by
  exact listDriverUsing_eq (generate r).value (generate_value r)
    (generate k).value (generate_value k) v A D

theorem indexedListDriver_indexCounts {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (indexedListDriver v A D).indexChecks = r+k+2 ∧
    (indexedListDriver v A D).indexCons = r+k ∧
    (indexedListDriver v A D).indexTailCalls = r+k := by
  change (generate r).checks+(generate k).checks = r+k+2 ∧
    (generate r).cons+(generate k).cons = r+k ∧
    (generate r).tailCalls+(generate k).tailCalls = r+k
  rw [generate_spec,generate_spec]
  refine ⟨?_,rfl,rfl⟩
  change r+1+(k+1) = r+k+2
  omega

theorem indexedListDriver_assembled_eq {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (indexedListDriver v A D).observed.assembled = CompactTailShared.listDriver v A D := by
  rw [indexedListDriver_observed_eq,listDriver_assembled_eq]

theorem indexedListDriver_counts {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (indexedListDriver v A D).observed.counts e =
      (2*D+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+(1+(2*D+1)*(k+1)*(r+1))*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  rw [indexedListDriver_observed_eq,listDriver_counts]

def IndexedDriverObserved.indexEvents {α : Type} (out : IndexedDriverObserved α) : ℕ :=
  out.indexChecks+out.indexCons+out.indexTailCalls

theorem indexedListDriver_indexEvents {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (indexedListDriver v A D).indexEvents = 3*(r+k)+2 := by
  obtain ⟨hc,hn,ht⟩ := indexedListDriver_indexCounts v A D
  simp only [IndexedDriverObserved.indexEvents,hc,hn,ht]
  omega

theorem indexedListDriver_selected_events {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (indexedListDriver v A D).observed.counts+
      (indexedListDriver v A D).observed.assembled.assembly.events+
      (indexedListDriver v A D).indexEvents =
      (2*D+1)*(14*k+6)+(1+(2*D+1)*(k+1)*(r+1))*(14*r+6)+
        (4*D+6)+(3*(r+k)+2) := by
  rw [indexedListDriver_observed_eq,listDriver_selected_events,indexedListDriver_indexEvents]

theorem indexedListDriver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (indexedListDriver v A D).observed.assembled.arithmetic.value = compactTailTables v A D ∧
    (indexedListDriver v A D).observed.assembled.arithmetic.cells ≤
      (indexedListDriver v A D).observed.assembled.arithmetic.work ∧
    (indexedListDriver v A D).observed.assembled.arithmetic.work ≤
      workCap k r D (compactTailRunTraceExponent k r D*B.size+1) ∧
    (indexedListDriver v A D).observed.assembled.assembly = ⟨D+1,D+1,D+2,D+1,1,D+1⟩ ∧
    (∀ e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event, (indexedListDriver v A D).observed.counts e =
      (2*D+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+(1+(2*D+1)*(k+1)*(r+1))*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e) ∧
    (indexedListDriver v A D).indexChecks = r+k+2 ∧
    (indexedListDriver v A D).indexCons = r+k ∧
    (indexedListDriver v A D).indexTailCalls = r+k := by
  have h := listDriver_spec k r D v A B hB hv hA
  rw [indexedListDriver_observed_eq]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,indexedListDriver_indexCounts v A D⟩

end QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved
