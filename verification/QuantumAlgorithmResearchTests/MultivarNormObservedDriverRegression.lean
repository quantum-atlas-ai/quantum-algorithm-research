import QuantumAlgorithmResearch.MultivarNorm.CompactTailObservedDriver
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Consumers bind saved inputs, actual children, complete ledgers and literal counts. -/
namespace Tests.MultivarNormObservedDriver
open Matrix QuantumAlgorithmResearch.MultivarNorm
open QuantumAlgorithmResearch.MultivarNorm.GaussianTraversal
open QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved

example {α : Type} {n : ℕ} (indices : List (Fin n))
    (h : indices = List.finRange n) (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing indices h f =
      let saved := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate f indices
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble saved (by simp [saved,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,h]) := rfl

example {r : ℕ} (states : List (Fin r)) (h : states = List.finRange r)
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) :
    tableUsing states h f =
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing states h (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing states h (f i)) := rfl

example {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r) :
    let next := step states hs letters hl A adj Y
    let child := runList states hs letters hl A adj n next.arithmetic.value
    let head := tailAdd states hs Y child.spine.arithmetic.value.head
    let q := runList states hs letters hl A adj (n+1) Y
    q.spine.arithmetic.value.head = head.arithmetic.value ∧
    q.spine.arithmetic.value.rest =
      child.spine.arithmetic.value.head :: child.spine.arithmetic.value.rest ∧
    q.spine.arithmetic.work = next.arithmetic.work+child.spine.arithmetic.work+head.arithmetic.work ∧
    q.spine.arithmetic.cells = next.arithmetic.cells+child.spine.arithmetic.cells+head.arithmetic.cells ∧
    q.counts = next.counts+child.counts+head.counts :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    let states := List.finRange r
    let letters := List.finRange k
    let cv := conjugates states rfl v
    let adj := adjoints states rfl letters rfl A
    let initial := outer states rfl v cv.arithmetic.value
    let tails := runList states rfl letters rfl A adj.arithmetic.value D initial.arithmetic.value
    let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.spine.arithmetic.value
    (listDriver v A D).assembled.arithmetic.value = out.value ∧
    (listDriver v A D).assembled.arithmetic.work =
      cv.arithmetic.work+adj.arithmetic.work+initial.arithmetic.work+tails.spine.arithmetic.work ∧
    (listDriver v A D).assembled.arithmetic.cells =
      cv.arithmetic.cells+adj.arithmetic.cells+initial.arithmetic.cells+tails.spine.arithmetic.cells ∧
    (listDriver v A D).assembled.assembly =
      ⟨tails.spine.packets,tails.spine.cons+1,out.calls,out.pushes,1,D+1⟩ ∧
    (listDriver v A D).counts = cv.counts+adj.counts+initial.counts+tails.counts :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriver v A D).assembled = CompactTailShared.listDriver v A D :=
  listDriver_assembled_eq v A D

/-- Independent literal expansion of every event category. -/
example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    let a := 2*D+1
    let b := 1+a*(k+1)*(r+1)
    let entries := a*k+b*r
    let calls := a+b
    (listDriver v A D).counts e = match e with
      | .child => entries
      | .check => 5*(entries+calls)
      | .cons => 2*entries
      | .field => 3*entries
      | .ledgerAdd => 2*entries
      | .reserve => calls
      | .push => entries
      | .slot => entries := by
  dsimp only
  cases e <;> simp only [listDriver_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost] <;> ring

example :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    let w := (3*(D+1)*(4*(r+k*r^2)+k+2*r+6)+1)*
      (86400*(k+1)*(r+1)^2)*B.size+1
    let G := 100000000000*(w+1)^4
    (listDriver v A D).assembled.arithmetic.value = compactTailTables v A D ∧
    (listDriver v A D).assembled.arithmetic.cells ≤ (listDriver v A D).assembled.arithmetic.work ∧
    (listDriver v A D).assembled.arithmetic.work ≤ (r+k*r^2+r^2)*G+
      D*(2*k*r^2*(r*(2*G+3)+1)+r^2*(k*(G+3)+1)+r^2*G) ∧
    (listDriver v A D).assembled.assembly = ⟨D+1,D+1,D+2,D+1,1,D+1⟩ ∧
    ∀ e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event, (listDriver v A D).counts e =
      (2*D+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+(1+(2*D+1)*(k+1)*(r+1))*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  simpa only [compactTailRunTraceExponent,compactTailHeightExponent,
    compactTailStepTraceExponent,CompactTailShared.workCap,CompactTailShared.stepWorkCap,
    GaussianStructural.workCap,GaussianStructural.dotWorkCap,
    GaussianStructural.sumWorkCap] using listDriver_spec

example (k D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) k) :
    (listDriver v A D).assembled.arithmetic.work = 0 ∧
    (listDriver v A D).assembled.arithmetic.cells = 0 ∧
    (listDriver v A D).counts .slot = (2*D+1)*k := by
  rw [listDriver_arithmetic_eq,CompactTailShared.indexedDriver_eq]
  refine ⟨(CompactTailShared.driver_zero_dimension k D v A).1,
    (CompactTailShared.driver_zero_dimension k D v A).2,?_⟩
  simp [listDriver_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

example (D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) 0) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (listDriver v A D).counts = 24*D+18 ∧
    (listDriver v A D).assembled.assembly.events = 4*D+6 := by
  rw [listDriver_table_events,listDriver_assembled_eq,CompactTailShared.listDriver_events]
  constructor <;> ring

private def tally (c : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Counts) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (c .child,c .check,c .cons,c .field,c .ledgerAdd,c .reserve,c .push,c .slot)

private def vOne : Vector GaussianRational 1 := #v[1]
private def aTwoLetters : Vector (GaussianRationalTable 1) 2 :=
  #v[gaussianRationalTable !![2],gaussianRationalTable !![3]]
private def noTerms : Vector (GaussianRationalTable 1) 0 := #v[]

example : tally (listDriver vOne aTwoLetters 0).counts = (9,85,18,27,18,8,9,9) := by
  simp only [tally,listDriver_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

example : tally (listDriver vOne aTwoLetters 2).counts = (41,385,82,123,82,36,41,41) := by
  simp only [tally,listDriver_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

/-- Two letters expose a mistaken reuse of the state list as the letter list. -/
example : (listDriver vOne aTwoLetters 2).assembled.arithmetic.value =
    #v[gaussianRationalTable !![14],gaussianRationalTable !![13],gaussianRationalTable 0] := by
  rw [listDriver_arithmetic_eq,CompactTailShared.indexedDriver_eq,CompactTailShared.driver_value]
  decide +kernel

example : (listDriver vOne noTerms 1).assembled.arithmetic.value =
    #v[gaussianRationalTable !![1],gaussianRationalTable 0] ∧
    (GaussianStructural.sum (fun j : Fin 0 => noTerms[j][0][0]) []).work = 1 := by
  rw [listDriver_arithmetic_eq,CompactTailShared.indexedDriver_eq,CompactTailShared.driver_value]
  decide +kernel

example : tally (listDriver vOne noTerms 1).counts = (7,85,14,21,14,10,7,7) := by
  simp only [tally,listDriver_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

#print axioms tabulateUsing_arithmetic_eq
#print axioms runList_spine_eq
#print axioms listDriver_assembled_eq
#print axioms listDriver_counts
#print axioms listDriver_spec
#print axioms listDriver_selected_events

end Tests.MultivarNormObservedDriver
