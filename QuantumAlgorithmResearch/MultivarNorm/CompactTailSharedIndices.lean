module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailSharedCost
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Hoisted index lists with exact preservation of the complete Run record

The driver creates the state and letter index lists once, then passes the same
saved lists through every step. List construction still has no structural tariff.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailShared
open GaussianStructural

def stepWithIndices {k r : ℕ} (A adj : Vector (GaussianRationalTable r) k)
    (stateIndices : List (Fin r)) (letterIndices : List (Fin k))
    (Y : GaussianRationalTable r) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (GaussianRationalTable r) :=
  let left := tabulate (fun j : Fin k => table (fun i l : Fin r =>
    dot (fun h => A[j][i][h]) (fun h => Y[h][l]) stateIndices))
  let terms := tabulate (fun j : Fin k => table (fun i l : Fin r =>
    dot (fun h => left.value[j][i][h]) (fun h => adj[j][h][l]) stateIndices))
  let next := table (fun i l : Fin r =>
    GaussianStructural.sum (fun j => terms.value[j][i][l]) letterIndices)
  ⟨next.value,left.work+terms.work+next.work,left.cells+terms.cells+next.cells⟩

def runWithIndices {k r : ℕ} (A adj : Vector (GaussianRationalTable r) k)
    (stateIndices : List (Fin r)) (letterIndices : List (Fin k)) :
    (n : ℕ) → GaussianRationalTable r →
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Vector (GaussianRationalTable r) (n+1))
  | 0, _ => ⟨Vector.singleton (gaussianRationalTable 0),0,0⟩
  | n+1, Y =>
    let next := stepWithIndices A adj stateIndices letterIndices Y
    let tails := runWithIndices A adj stateIndices letterIndices n next.value
    let head := tailAdd Y tails.value[0]
    ⟨tails.value.insertIdx 0 head.value,
      next.work+tails.work+head.work,next.cells+tails.cells+head.cells⟩

def indexedDriver {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Vector (GaussianRationalTable r) (D+1)) :=
  let stateIndices := List.finRange r
  let letterIndices := List.finRange k
  let cv := conjugates v
  let adj := adjoints A
  let initial := outer v cv.value
  let tails := runWithIndices A adj.value stateIndices letterIndices D initial.value
  ⟨tails.value,cv.work+adj.work+initial.work+tails.work,
    cv.cells+adj.cells+initial.cells+tails.cells⟩

theorem stepWithIndices_finRange_eq {k r : ℕ}
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :
    stepWithIndices A adj (List.finRange r) (List.finRange k) Y=step A adj Y := rfl

theorem runWithIndices_finRange_eq {k r : ℕ}
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r) :
    runWithIndices A adj (List.finRange r) (List.finRange k) n Y=run A adj n Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    simp only [runWithIndices,run,stepWithIndices_finRange_eq,ih]

/-- The hoisted-index execution preserves value, work and cells together. -/
theorem indexedDriver_eq {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    indexedDriver v A D=driver v A D := by
  simp only [indexedDriver,driver,runWithIndices_finRange_eq]

theorem indexedDriver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (indexedDriver v A D).value=compactTailTables v A D ∧
    (indexedDriver v A D).cells ≤ (indexedDriver v A D).work ∧
    (indexedDriver v A D).work ≤
      workCap k r D (compactTailRunTraceExponent k r D*B.size+1) := by
  simpa only [indexedDriver_eq] using driver_spec k r D v A B hB hv hA

end QuantumAlgorithmResearch.MultivarNorm.CompactTailShared
