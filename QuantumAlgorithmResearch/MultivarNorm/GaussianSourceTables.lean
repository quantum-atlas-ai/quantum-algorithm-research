module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailSourceProducts
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Materialized source runs and their arithmetic ledgers

The vector of child runs is constructed once. Values and charges are projections
from that stored vector. Table construction and lookup have no tariff here.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianStructural


def tabulate {α : Type} {n : ℕ} (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Vector α n) :=
  let runs := Vector.ofFn f
  ⟨runs.map (fun a => a.value), ∑ i : Fin n, runs[i].work,
    ∑ i : Fin n, runs[i].cells⟩

theorem tabulate_value {α : Type} {n : ℕ}
    (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) (i : Fin n) :
    (tabulate f).value[i]=(f i).value := by
  simp [tabulate]

@[simp] theorem tabulate_work {α : Type} {n : ℕ}
    (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) :
    (tabulate f).work=∑ i : Fin n, (f i).work := by
  simp [tabulate]

@[simp] theorem tabulate_cells {α : Type} {n : ℕ}
    (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) :
    (tabulate f).cells=∑ i : Fin n, (f i).cells := by
  simp [tabulate]

theorem tabulate_bound {α : Type} {n : ℕ}
    (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) (C : ℕ)
    (h : ∀ i, (f i).cells ≤ (f i).work ∧ (f i).work ≤ C) :
    (tabulate f).cells ≤ (tabulate f).work ∧ (tabulate f).work ≤ n*C := by
  simp only [tabulate_work,tabulate_cells]
  constructor
  · exact Finset.sum_le_sum (fun i _ => (h i).1)
  · calc
      (∑ i : Fin n, (f i).work) ≤ ∑ _i : Fin n, C :=
        Finset.sum_le_sum (fun i _ => (h i).2)
      _ = n*C := by simp

def table {r : ℕ} (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (GaussianRationalTable r) :=
  tabulate (fun i => tabulate (f i))

theorem table_value {r : ℕ}
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) (i l : Fin r) :
    (table f).value[i][l]=(f i l).value := by
  simp [table,tabulate]

theorem table_bound {r : ℕ}
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) (C : ℕ)
    (h : ∀ i l, (f i l).cells ≤ (f i l).work ∧ (f i l).work ≤ C) :
    (table f).cells ≤ (table f).work ∧ (table f).work ≤ r^2*C := by
  have hh := tabulate_bound (fun i => tabulate (f i)) (r*C)
    (fun i => tabulate_bound (f i) C (h i))
  simpa [table,pow_two,Nat.mul_assoc] using hh

/-- Value semantics do not require a supplied height budget. -/
theorem dot_value {I : Type} [DecidableEq I]
    (x y : I → GaussianRational) (is : List I) (hn : is.Nodup) :
    (dot x y is).value=∑ i ∈ is.toFinset, x i*y i := by
  induction is with
  | nil => simp [dot]
  | cons i is ih =>
    have hi := List.nodup_cons.mp hn
    simp only [dot,add_value,mul_value,ih hi.2,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hi.1)]

theorem sum_value {I : Type} [DecidableEq I]
    (x : I → GaussianRational) (is : List I) (hn : is.Nodup) :
    (sum x is).value=∑ i ∈ is.toFinset, x i := by
  induction is with
  | nil => simp [sum]
  | cons i is ih =>
    have hi := List.nodup_cons.mp hn
    simp only [sum,add_value,ih hi.2,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hi.1)]

@[simp] theorem dot_finRange_value {r : ℕ} (x y : Fin r → GaussianRational) :
    (dot x y (List.finRange r)).value=∑ i : Fin r, x i*y i := by
  simpa using dot_value x y (List.finRange r) (List.nodup_finRange r)

@[simp] theorem sum_finRange_value {k : ℕ} (x : Fin k → GaussianRational) :
    (sum x (List.finRange k)).value=∑ i : Fin k, x i := by
  simpa using sum_value x (List.finRange k) (List.nodup_finRange k)

end QuantumAlgorithmResearch.MultivarNorm.GaussianStructural
