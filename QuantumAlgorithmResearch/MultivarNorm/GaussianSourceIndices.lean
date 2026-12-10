module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceTabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Saved-index tabulation

The executable producer consumes the supplied index list. Its equality with
finRange is proof-only; neither validation nor regeneration runs here.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianTraversal

theorem tabulateUsing_arithmetic_eq {α : Type} {n : ℕ}
    (indices : List (Fin n)) (h : indices = List.finRange n)
    (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing indices h f).arithmetic =
      GaussianStructural.tabulate (fun i => (f i).arithmetic) := by
  rw [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_eq,tabulate_arithmetic_eq]

def tableUsing {r : ℕ} (states : List (Fin r))
    (h : states = List.finRange r)
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (GaussianRationalTable r) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing states h (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing states h (f i))

theorem tableUsing_eq {r : ℕ} (states : List (Fin r))
    (h : states = List.finRange r)
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) :
    tableUsing states h f = table f := by
  simp only [tableUsing,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_eq,table]

theorem tableUsing_arithmetic_eq {r : ℕ} (states : List (Fin r))
    (h : states = List.finRange r)
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) :
    (tableUsing states h f).arithmetic =
      GaussianStructural.table (fun i l => (f i l).arithmetic) := by
  rw [tableUsing_eq,table_arithmetic_eq]

theorem tableUsing_counts {r : ℕ} (states : List (Fin r))
    (h : states = List.finRange r)
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (tableUsing states h f).counts e =
      (∑ i : Fin r, ∑ l : Fin r, (f i l).counts e)+(r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  rw [tableUsing_eq,table_counts]

end QuantumAlgorithmResearch.MultivarNorm.GaussianTraversal
