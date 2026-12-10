module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceIndices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Observed table producers using the driver's saved index lists -/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved

open GaussianTraversal

def conjugates {r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (v : Vector GaussianRational r) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (Vector GaussianRational r) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing states hs (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.conj v[i]))

def adjoints {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A : Vector (GaussianRationalTable r) k) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (Vector (GaussianRationalTable r) k) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.conj A[j][l][i])))

def outer {r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (v cv : Vector GaussianRational r) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (GaussianRationalTable r) :=
  tableUsing states hs (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.mul v[i] cv[l]))

def step {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (GaussianRationalTable r) :=
  let left := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => A[j][i][h]) (fun h => Y[h][l]) states)))
  let terms := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing letters hl (fun j =>
    tableUsing states hs (fun i l =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.dot (fun h => left.arithmetic.value[j][i][h])
        (fun h => adj[j][h][l]) states)))
  let next := tableUsing states hs (fun i l =>
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.sum (fun j => terms.arithmetic.value[j][i][l]) letters))
  ⟨⟨next.arithmetic.value,left.arithmetic.work+terms.arithmetic.work+next.arithmetic.work,
    left.arithmetic.cells+terms.arithmetic.cells+next.arithmetic.cells⟩,
    left.counts+terms.counts+next.counts⟩

def tailAdd {r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (X Y : GaussianRationalTable r) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (GaussianRationalTable r) :=
  tableUsing states hs (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (GaussianStructural.add X[i][l] Y[i][l]))

theorem conjugates_arithmetic_eq {r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (v : Vector GaussianRational r) :
    (conjugates states hs v).arithmetic = CompactTailShared.conjugates v := by
  simp only [conjugates,tabulateUsing_arithmetic_eq,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,CompactTailShared.conjugates]

theorem adjoints_arithmetic_eq {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k) (A : Vector (GaussianRationalTable r) k) :
    (adjoints states hs letters hl A).arithmetic = CompactTailShared.adjoints A := by
  simp only [adjoints,tabulateUsing_arithmetic_eq,tableUsing_arithmetic_eq,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,CompactTailShared.adjoints]

theorem outer_arithmetic_eq {r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (v cv : Vector GaussianRational r) :
    (outer states hs v cv).arithmetic = CompactTailShared.outer v cv := by
  simp only [outer,tableUsing_arithmetic_eq,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,CompactTailShared.outer]

theorem step_arithmetic_eq {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :
    (step states hs letters hl A adj Y).arithmetic =
      CompactTailShared.stepWithIndices A adj states letters Y := by
  simp only [step,tabulateUsing_arithmetic_eq,tableUsing_arithmetic_eq,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,
    CompactTailShared.stepWithIndices]

theorem tailAdd_arithmetic_eq {r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (X Y : GaussianRationalTable r) :
    (tailAdd states hs X Y).arithmetic = CompactTailShared.tailAdd X Y := by
  simp only [tailAdd,tableUsing_arithmetic_eq,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,CompactTailShared.tailAdd]

theorem conjugates_counts {r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (v : Vector GaussianRational r) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (conjugates states hs v).counts e = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  simp [conjugates,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift]

theorem adjoints_counts {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k) (A : Vector (GaussianRationalTable r) k) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (adjoints states hs letters hl A).counts e =
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+k*((r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e) := by
  simp [adjoints,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_counts,tableUsing_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,Nat.add_comm]

theorem outer_counts {r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (v cv : Vector GaussianRational r) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (outer states hs v cv).counts e = (r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  simp [outer,tableUsing_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift]

theorem step_counts {k r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (letters : List (Fin k))
    (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (step states hs letters hl A adj Y).counts e =
      2*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+(2*k+1)*((r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e) := by
  simp [step,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_counts,tableUsing_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift]
  ring

theorem tailAdd_counts {r : ℕ} (states : List (Fin r))
    (hs : states = List.finRange r) (X Y : GaussianRationalTable r) (e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event) :
    (tailAdd states hs X Y).counts e = (r+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e := by
  simp [tailAdd,tableUsing_counts,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift]

end QuantumAlgorithmResearch.MultivarNorm.CompactTailObserved
