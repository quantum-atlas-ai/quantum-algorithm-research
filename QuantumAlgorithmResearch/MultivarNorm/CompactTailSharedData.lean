module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceTables
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # A cached tail driver carrying its actual arithmetic-run ledger

Each let-bound child produces the values used by the next stage. The collector
and recursion add no structural tariff; work counts the scalar kernels only.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailShared

open GaussianStructural

def conjugates {r : ℕ} (v : Vector GaussianRational r) :=
  tabulate (fun i : Fin r => conj v[i])

def adjoints {k r : ℕ} (A : Vector (GaussianRationalTable r) k) :=
  tabulate (fun j : Fin k => table (fun i l : Fin r => conj A[j][l][i]))

def outer {r : ℕ} (v cv : Vector GaussianRational r) :=
  table (fun i l : Fin r => mul v[i] cv[l])

def lefts {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :=
  tabulate (fun j : Fin k => table (fun i l : Fin r =>
    dot (fun h => A[j][i][h]) (fun h => Y[h][l]) (List.finRange r)))

def products {k r : ℕ} (left adj : Vector (GaussianRationalTable r) k) :=
  tabulate (fun j : Fin k => table (fun i l : Fin r =>
    dot (fun h => left[j][i][h]) (fun h => adj[j][h][l]) (List.finRange r)))

def letters {k r : ℕ} (terms : Vector (GaussianRationalTable r) k) :=
  table (fun i l : Fin r => GaussianStructural.sum
    (fun j => terms[j][i][l]) (List.finRange k))

def step {k r : ℕ} (A adj : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (GaussianRationalTable r) :=
  let left := lefts A Y
  let terms := products left.value adj
  let next := letters terms.value
  ⟨next.value, left.work+terms.work+next.work, left.cells+terms.cells+next.cells⟩

def tailAdd {r : ℕ} (X Y : GaussianRationalTable r) :=
  table (fun i l : Fin r => add X[i][l] Y[i][l])

def run {k r : ℕ} (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → GaussianRationalTable r →
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Vector (GaussianRationalTable r) (n+1))
  | 0, _ => ⟨Vector.singleton (gaussianRationalTable 0),0,0⟩
  | n+1, Y =>
    let next := step A adj Y
    let tails := run A adj n next.value
    let head := tailAdd Y tails.value[0]
    ⟨tails.value.insertIdx 0 head.value,
      next.work+tails.work+head.work, next.cells+tails.cells+head.cells⟩

def driver {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Vector (GaussianRationalTable r) (D+1)) :=
  let cv := conjugates v
  let adj := adjoints A
  let initial := outer v cv.value
  let tails := run A adj.value D initial.value
  ⟨tails.value,cv.work+adj.work+initial.work+tails.work,
    cv.cells+adj.cells+initial.cells+tails.cells⟩

def stepWorkCap (k r w : ℕ) : ℕ :=
  2*k*r^2*dotWorkCap r w+r^2*sumWorkCap k w

def workCap (k r D w : ℕ) : ℕ :=
  (r+k*r^2+r^2)*GaussianStructural.workCap w+
    D*(stepWorkCap k r w+r^2*GaussianStructural.workCap w)

end QuantumAlgorithmResearch.MultivarNorm.CompactTailShared
