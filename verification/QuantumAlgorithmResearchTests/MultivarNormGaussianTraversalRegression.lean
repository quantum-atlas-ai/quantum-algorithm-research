import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceTabulate
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Strict consumers for saved children, literal traversals and nested events. -/
namespace Tests.MultivarNormGaussianTraversal
open QuantumAlgorithmResearch.MultivarNorm
open QuantumAlgorithmResearch.MultivarNorm.GaussianTraversal

private def tally (c : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Counts) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (c .child,c .check,c .cons,c .field,c .ledgerAdd,c .reserve,c .push,c .slot)

example {ι α : Type} (f : ι → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) (i : ι) (is : List ι) :
    let child := f i
    let tail := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate f is
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate f (i::is) =
      ⟨child.arithmetic::tail.runs,child.counts+tail.nested,
        tail.checks+1,tail.items+1⟩ := rfl

/-- All three consumers receive the saved runs, and the collector receives values. -/
example {α : Type} {n : ℕ} (saved : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Generated α) (h : saved.runs.length=n) :
    let values := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.project saved.runs
    let work := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) saved.runs
    let cells := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) saved.runs
    let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect values.values (Array.emptyWithCapacity n)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble saved h).arithmetic.value.toArray = out.value ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble saved h).arithmetic.work = work.value ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble saved h).arithmetic.cells = cells.value := ⟨rfl,rfl,rfl⟩

example {α : Type} {n : ℕ} (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate f).arithmetic =
      GaussianStructural.tabulate (fun i => (f i).arithmetic) :=
  tabulate_arithmetic_eq f

example {α : Type} {n : ℕ} (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate f).counts e = (∑ i : Fin n, (f i).counts e)+
      (match e with
      | .child => n | .check => 5*(n+1) | .cons => 2*n | .field => 3*n
      | .ledgerAdd => 2*n | .reserve => 1 | .push => n | .slot => n) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate_counts f e

example {α : Type} {n : ℕ} (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) :
    tally (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain f).counts = (n,5*(n+1),2*n,3*n,2*n,1,n,n) := by
  simp only [tally,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

example {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) :
    (table f).arithmetic =
      GaussianStructural.table (fun i l => (f i l).arithmetic) :=
  table_arithmetic_eq f

example {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (table f).counts e =
      (∑ i : Fin r, ∑ l : Fin r, (f i l).counts e)+(r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e :=
  table_counts f e

example {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) :
    tally (plainTable f).counts =
      ((r+1)*r,(r+1)*(5*(r+1)),(r+1)*(2*r),(r+1)*(3*r),
        (r+1)*(2*r),r+1,(r+1)*r,(r+1)*r) := by
  simp [tally,plainTable_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

example {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational)
    (C : ℕ) (h : ∀ i l, (f i l).cells ≤ (f i l).work ∧ (f i l).work ≤ C) :
    (plainTable f).arithmetic.cells ≤ (plainTable f).arithmetic.work ∧
    (plainTable f).arithmetic.work ≤ r^2*C := plainTable_bound f C h

example {α : Type} {n : ℕ} (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain f).counts = 14*n+6 := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain_eventTotal f

example {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (plainTable f).counts = (r+1)*(14*r+6) := plainTable_eventTotal f

example {α : Type} (field : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α → ℕ)
    (pre suffix : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α)) (C : ℕ)
    (h : ∀ q ∈ pre++suffix, field q ≤ C) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField field suffix).value ≤ (pre++suffix).length*C ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField field suffix).value.size ≤ ((pre++suffix).length*C).size :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField_suffix_bound field (pre++suffix) suffix C h ⟨pre,rfl⟩

example {α : Type} {n : ℕ} (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) (C : ℕ)
    (h : ∀ i, (f i).arithmetic.cells ≤ (f i).arithmetic.work ∧
      (f i).arithmetic.work ≤ C)
    (suffix : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α))
    (hs : ∃ pre, pre++suffix=(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate f (List.finRange n)).runs) :
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) suffix).value ≤ n*C ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) suffix).value.size ≤ (n*C).size) ∧
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) suffix).value ≤ n*C ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) suffix).value.size ≤ (n*C).size) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate_ledger_suffix_bound f C h suffix hs

example {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) (C : ℕ)
    (h : ∀ i l, (f i l).arithmetic.cells ≤ (f i l).arithmetic.work ∧
      (f i l).arithmetic.work ≤ C)
    (suffix : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Vector GaussianRational r)))
    (hs : ∃ pre,
      pre++suffix=(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate (f i)) (List.finRange r)).runs) :
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) suffix).value ≤ r^2*C ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) suffix).value.size ≤ (r^2*C).size) ∧
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) suffix).value ≤ r^2*C ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) suffix).value.size ≤ (r^2*C).size) :=
  table_ledger_suffix_bound f C h suffix hs

private def mixedChild (i : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ :=
  ⟨(#v[17,4,29])[i],(#v[2,7,11])[i],(#v[13,3,5])[i]⟩

/-- Cells deliberately exceed work: compatibility has no budget hypothesis. -/
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain mixedChild).arithmetic.value = #v[17,4,29] ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain mixedChild).arithmetic.work = 20 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain mixedChild).arithmetic.cells = 21 := by
  simp only [plain_arithmetic_eq]
  decide +kernel

example : tally (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain mixedChild).counts = (3,20,6,9,6,1,3,3) := by
  simp [tally,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

private def tableValues : GaussianRationalTable 2 :=
  #v[#v[⟨1,1⟩,⟨0,-1⟩],#v[2,0]]

private def tableChild (i l : Fin 2) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational :=
  ⟨tableValues[i][l],(#v[#v[2,7],#v[11,13]])[i][l],
    (#v[#v[1,3],#v[5,6]])[i][l]⟩

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain (tableChild 0)).arithmetic.value = tableValues[0] ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain (tableChild 0)).arithmetic.work = 9 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain (tableChild 0)).arithmetic.cells = 4 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain (tableChild 1)).arithmetic.value = tableValues[1] ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain (tableChild 1)).arithmetic.work = 24 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain (tableChild 1)).arithmetic.cells = 11 := by
  simp only [plain_arithmetic_eq]
  decide +kernel

example : (plainTable tableChild).arithmetic.value = tableValues ∧
    (plainTable tableChild).arithmetic.work = 33 ∧
    (plainTable tableChild).arithmetic.cells = 15 := by
  simp only [plainTable_arithmetic_eq]
  decide +kernel

example : tally (plainTable tableChild).counts = (6,45,12,18,12,3,6,6) := by
  simp [tally,plainTable_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

private def inherited (_ : Fin 1) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ :=
  ⟨⟨17,2,13⟩,fun
    | .child => 2 | .check => 7 | .cons => 3 | .field => 11
    | .ledgerAdd => 5 | .reserve => 13 | .push => 17 | .slot => 19⟩

example : tally (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate inherited).counts = (3,17,5,14,7,14,18,20) := by
  simp [tally,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate_counts,inherited,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

private def emptyChild : Fin 0 → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ := fun i => Fin.elim0 i
private def emptyTableChild :
    Fin 0 → Fin 0 → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational := fun i => Fin.elim0 i

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain emptyChild).arithmetic.value = #v[] ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain emptyChild).arithmetic.work = 0 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain emptyChild).arithmetic.cells = 0 ∧
    (plainTable emptyTableChild).arithmetic.value = #v[] ∧
    (plainTable emptyTableChild).arithmetic.work = 0 ∧
    (plainTable emptyTableChild).arithmetic.cells = 0 := by
  simp only [plain_arithmetic_eq,plainTable_arithmetic_eq]
  decide +kernel

example : tally (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain emptyChild).counts = (0,5,0,0,0,1,0,0) ∧
    tally (plainTable emptyTableChild).counts = (0,5,0,0,0,1,0,0) := by
  simp [tally,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain_counts,plainTable_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble_fields
#print axioms tabulate_arithmetic_eq
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate_counts
#print axioms table_arithmetic_eq
#print axioms table_counts
#print axioms plainTable_eventTotal
#print axioms plainTable_bound
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField_suffix_bound
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate_ledger_suffix_bound
#print axioms table_ledger_suffix_bound

end Tests.MultivarNormGaussianTraversal
