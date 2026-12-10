module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
public import Mathlib.Data.List.FinRange
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailSharedIndices

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Saved-child tabulation with inherited and local traversal observations -/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianTraversal
set_option backward.isDefEq.respectTransparency false

open CompactTailShared


private theorem run_ext {α : Type} (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α)
    (hv : a.value=b.value) (hw : a.work=b.work) (hc : a.cells=b.cells) : a=b := by
  cases a
  cases b
  simp_all

theorem tabulate_arithmetic_eq {α : Type} {n : ℕ} (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate f).arithmetic = GaussianStructural.tabulate (fun i => (f i).arithmetic) := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble_fields (n := n) (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate f (List.finRange n))
    (by simp [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs])
  apply run_ext
  · apply Vector.toList_inj.mp
    dsimp only [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate]
    rw [h.1]
    simp [GaussianStructural.tabulate,Vector.toList_ofFn,
      List.ofFn_eq_map,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,List.map_map]
  · rw [GaussianStructural.tabulate_work]
    simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate,
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,List.map_map,
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sum_finRange,Function.comp_apply] using h.2.1
  · rw [GaussianStructural.tabulate_cells]
    simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate,
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,List.map_map,
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sum_finRange,Function.comp_apply] using h.2.2

theorem plain_arithmetic_eq {α : Type} {n : ℕ}
    (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain f).arithmetic = GaussianStructural.tabulate f := by
  simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.plain,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift] using tabulate_arithmetic_eq (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (f i))

def table {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (GaussianRationalTable r) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate (f i))

theorem table_arithmetic_eq {r : ℕ}
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) :
    (table f).arithmetic = GaussianStructural.table (fun i l => (f i l).arithmetic) := by
  simp only [table,tabulate_arithmetic_eq,GaussianStructural.table]

theorem table_counts {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational)
    (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (table f).counts e =
      (∑ i : Fin r, ∑ l : Fin r, (f i l).counts e)+(r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  simp [table,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate_counts,Finset.sum_add_distrib,add_mul,Nat.add_assoc]


def plainTable {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) :=
  table (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (f i l))

theorem plainTable_arithmetic_eq {r : ℕ}
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) :
    (plainTable f).arithmetic = GaussianStructural.table f := by
  simpa only [plainTable,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift] using table_arithmetic_eq (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (f i l))

theorem plainTable_counts {r : ℕ}
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (plainTable f).counts e = (r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  simp [plainTable,table_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift]

theorem plainTable_eventTotal {r : ℕ}
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (plainTable f).counts = (r+1)*(14*r+6) := by
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal,plainTable_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost]
  ring

theorem plainTable_bound {r : ℕ}
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) (C : ℕ)
    (h : ∀ i l, (f i l).cells ≤ (f i l).work ∧ (f i l).work ≤ C) :
    (plainTable f).arithmetic.cells ≤ (plainTable f).arithmetic.work ∧
    (plainTable f).arithmetic.work ≤ r^2*C := by
  rw [plainTable_arithmetic_eq]
  exact GaussianStructural.table_bound f C h


/-- The outer table reduction consumes saved row Runs, with cap r*C per row. -/
theorem table_ledger_suffix_bound {r : ℕ}
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) (C : ℕ)
    (h : ∀ i l, (f i l).arithmetic.cells ≤ (f i l).arithmetic.work ∧
      (f i l).arithmetic.work ≤ C)
    (suffix : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Vector GaussianRational r)))
    (hSuffix : ∃ pre,
      pre++suffix=(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate (f i)) (List.finRange r)).runs) :
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) suffix).value ≤ r^2*C ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) suffix).value.size ≤ (r^2*C).size) ∧
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) suffix).value ≤ r^2*C ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) suffix).value.size ≤ (r^2*C).size) := by
  have hr : ∀ i, (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate (f i)).arithmetic.cells ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate (f i)).arithmetic.work ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate (f i)).arithmetic.work ≤ r*C := by
    intro i
    rw [tabulate_arithmetic_eq]
    exact GaussianStructural.tabulate_bound (fun l => (f i l).arithmetic) C (h i)
  simpa only [pow_two,Nat.mul_assoc] using
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate_ledger_suffix_bound (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate (f i)) (r*C) hr suffix hSuffix

end QuantumAlgorithmResearch.MultivarNorm.GaussianTraversal
