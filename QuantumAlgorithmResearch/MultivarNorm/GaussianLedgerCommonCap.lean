module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerTabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Actual saved-list tabulation at a common scalar cap
The cap bounds old scalar totals, never the new fee counters. All folds
actually execute at this width; no saved word is relabelled or resized.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerCommonCap

open GaussianLedgerAssembly (Producer Result)

def Caps {α : Type} (C : ℕ) (out : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) : Prop :=
  out.arithmetic.work ≤ C ∧ out.arithmetic.cells ≤ C

private theorem saved_totals {α : Type} {n : ℕ}
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α) :
    ((GaussianLedgerAssembly.generate f is).observed.runs.map (fun q => q.work)).sum =
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun i => (f i).observed)).arithmetic.work ∧
    ((GaussianLedgerAssembly.generate f is).observed.runs.map (fun q => q.cells)).sum =
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun i => (f i).observed)).arithmetic.cells := by
  simp only [GaussianLedgerAssembly.generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,
    List.map_map,hi,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sum_finRange,
    GaussianTraversal.tabulateUsing_arithmetic_eq,GaussianStructural.tabulate_work,
    GaussianStructural.tabulate_cells]
  exact ⟨rfl,rfl⟩

def tabulate {α : Type} {n : ℕ} (C : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α)
    (h : Caps C (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun i => (f i).observed))) :
    Result C.size (Vector α n) :=
  let saved := GaussianLedgerAssembly.generate f is
  GaussianLedgerAssembly.assemble C saved
    (by simp [saved,GaussianLedgerAssembly.generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,hi])
    (by rw [(saved_totals is hi f).1]; exact h.1)
    (by rw [(saved_totals is hi f).2]; exact h.2)

theorem tabulate_observed {α : Type} {n : ℕ} (C : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α)
    (h : Caps C (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun i => (f i).observed))) :
    (tabulate C is hi f h).observed =
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun i => (f i).observed) := by
  simp only [tabulate,GaussianLedgerAssembly.assemble_observed,
    GaussianLedgerAssembly.generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing]

theorem tabulate_bound {α : Type} {n : ℕ} (C P : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α)
    (h : Caps C (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun i => (f i).observed)))
    (hp : ∀ i, (f i).cells ≤ (f i).work ∧ (f i).work ≤ P) :
    (tabulate C is hi f h).cells ≤ (tabulate C is hi f h).work ∧
    (tabulate C is hi f h).work ≤ n*P+80*n*(C.size+1)^2 := by
  have hg := GaussianLedgerAssembly.generate_bound f is P (fun i _ => hp i)
  have hn : (GaussianLedgerAssembly.generate f is).observed.runs.length = n := by
    simp [GaussianLedgerAssembly.generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,hi]
  have ha := GaussianLedgerAssembly.assemble_spec C (GaussianLedgerAssembly.generate f is) hn
    (by rw [(saved_totals is hi f).1]; exact h.1)
    (by rw [(saved_totals is hi f).2]; exact h.2) hg.1
  have hs : (GaussianLedgerAssembly.generate f is).work ≤ n*P :=
    by simpa only [hi,List.length_finRange] using hg.2
  exact ⟨ha.2.2.2.1,ha.2.2.2.2.1.trans (Nat.add_le_add_right hs _)⟩

/-- Every child total is bounded by the nonnegative enclosing total. -/
theorem component_caps {α : Type} {n : ℕ} (C : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n)
    (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (h : Caps C (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi f)) (i : Fin n) : Caps C (f i) := by
  rcases h with ⟨hw,hc⟩
  rw [GaussianTraversal.tabulateUsing_arithmetic_eq,GaussianStructural.tabulate_work] at hw
  rw [GaussianTraversal.tabulateUsing_arithmetic_eq,GaussianStructural.tabulate_cells] at hc
  exact ⟨(Finset.single_le_sum (fun j _ => Nat.zero_le (f j).arithmetic.work)
    (Finset.mem_univ i)).trans hw,
    (Finset.single_le_sum (fun j _ => Nat.zero_le (f j).arithmetic.cells)
    (Finset.mem_univ i)).trans hc⟩

def table {r : ℕ} (C : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → Producer GaussianRational)
    (h : Caps C (GaussianTraversal.tableUsing is hi (fun i j => (f i j).observed))) :
    Result C.size (GaussianRationalTable r) :=
  let rows := fun i => GaussianLedgerAssembly.toProducer
    (tabulate C is hi (f i) (component_caps C is hi
      (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun j => (f i j).observed)) h i))
  tabulate C is hi rows (by
    simpa only [rows,GaussianLedgerAssembly.toProducer,tabulate_observed,
      GaussianTraversal.tableUsing] using h)

theorem table_observed {r : ℕ} (C : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → Producer GaussianRational)
    (h : Caps C (GaussianTraversal.tableUsing is hi (fun i j => (f i j).observed))) :
    (table C is hi f h).observed = GaussianTraversal.tableUsing is hi (fun i j => (f i j).observed) := by
  simp only [table,tabulate_observed,GaussianLedgerAssembly.toProducer,GaussianTraversal.tableUsing]

theorem table_bound {r : ℕ} (C P : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → Producer GaussianRational)
    (h : Caps C (GaussianTraversal.tableUsing is hi (fun i j => (f i j).observed)))
    (hp : ∀ i j, (f i j).cells ≤ (f i j).work ∧ (f i j).work ≤ P) :
    (table C is hi f h).cells ≤ (table C is hi f h).work ∧
    (table C is hi f h).work ≤ r^2*P+80*r*(r+1)*(C.size+1)^2 := by
  let hc := fun i => component_caps C is hi
    (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun j => (f i j).observed)) h i
  have hr := fun i => tabulate_bound C P is hi (f i) (hc i) (hp i)
  have ho := tabulate_bound C (r*P+80*r*(C.size+1)^2) is hi
    (fun i => GaussianLedgerAssembly.toProducer (tabulate C is hi (f i) (hc i)))
    (by simpa only [GaussianLedgerAssembly.toProducer,tabulate_observed,
      GaussianTraversal.tableUsing] using h) hr
  refine ⟨ho.1,ho.2.trans_eq ?_⟩
  ring

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerCommonCap
