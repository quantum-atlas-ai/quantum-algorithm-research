import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreRaw
import Mathlib.Data.Finset.Card
set_option backward.isDefEq.respectTransparency false
/-!
# An input-list neighborhood scan with exact classical access charging

Frozen auxiliary contract `SW-HC-NEIGHBORS`:

* `hcNeighborRead x u : StateM ℕ Bool` returns the bit `x u` and charges one read.
* `hcNeighborScanProgram x L` reads the head and executes the complete tail
  before combining their booleans. It does not short-circuit on an occupied bit.
* Its exact run from counter `k` is
  `(L.all (fun u => !(x u)), k + L.length)`.
* If the supplied input list satisfies `∀ u, u ∈ L ↔ G.Adj v u`, its result
  equals `hcFreeBit G v x`. If additionally `L.Nodup`, its exact access count is
  `L.length = G.degree v`.
* The resulting list-based literal update equals `hcRawUpdate`, providing a
  consumer of the input list rather than an unused predicate equivalence.

The executable definitions below never construct `G.neighborFinset` or enumerate
legal configurations. `neighborFinset` appears only in the cardinality proof.
The state is the declared classical bit-read counter: this is an exact access
model, not a claim about Turing bit time, coherent query access, or a quantum gate
word. A coherent clean-AND compiler is a separate obligation.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.CouplingWarmStart

variable {n : ℕ}

/-- One explicit classical configuration-bit read, charged once. -/
def hcNeighborRead (x : Fin n → Bool) (u : Fin n) : StateM ℕ Bool :=
  fun k => (x u, k+1)

/-- Full input-list scan. The recursive action runs even if `bit = true`. -/
def hcNeighborScanProgram (x : Fin n → Bool) : List (Fin n) → StateM ℕ Bool
  | [] => pure true
  | u :: tail => do
    let bit ← hcNeighborRead x u
    let rest ← hcNeighborScanProgram x tail
    pure ((!bit) && rest)

/-- The actual result and total charged reads, starting from zero. -/
def hcNeighborScan (x : Fin n → Bool) (L : List (Fin n)) : Bool × ℕ :=
  (hcNeighborScanProgram x L).run 0

/-- Complete result-and-cost semantics from any initial access counter. -/
theorem hcNeighborScanProgram_run (x : Fin n → Bool) (L : List (Fin n)) (k : ℕ) :
    (hcNeighborScanProgram x L).run k =
      (L.all (fun u => !(x u)), k + L.length) := by
  induction L generalizing k with
  | nil => rfl
  | cons u tail ih =>
    change (let r := (hcNeighborScanProgram x tail).run (k+1);
      ((!x u) && r.1, r.2)) = _
    rw [ih]
    simp [List.all_cons, Nat.add_comm, Nat.add_left_comm]

/-- The scanner computes the conjunction of emptiness of precisely the listed
configuration bits. -/
theorem hcNeighborScan_result (x : Fin n → Bool) (L : List (Fin n)) :
    (hcNeighborScan x L).1 = L.all (fun u => !(x u)) := by
  simp [hcNeighborScan, hcNeighborScanProgram_run]

/-- Every list entry incurs exactly one read, including after an occupied bit. -/
theorem hcNeighborScan_visits (x : Fin n → Bool) (L : List (Fin n)) :
    (hcNeighborScan x L).2 = L.length := by
  simp [hcNeighborScan, hcNeighborScanProgram_run]

/-- The computed boolean is true exactly when all supplied neighbors are empty. -/
theorem hcNeighborScan_true_iff (x : Fin n → Bool) (L : List (Fin n)) :
    (hcNeighborScan x L).1 = true ↔ ∀ u ∈ L, x u = false := by
  rw [hcNeighborScan_result]
  simp only [List.all_eq_true, Bool.not_eq_true']

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Membership completeness and soundness, not a graph-enumeration procedure,
connect the execution input to the graph predicate. Duplicates do not alter the
boolean meaning. -/
theorem hcNeighborScan_eq_free (v : Fin n) (L : List (Fin n))
    (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (x : Fin n → Bool) :
    (hcNeighborScan x L).1 = hcFreeBit G v x := by
  apply Bool.eq_iff_iff.mpr
  change ((hcNeighborScan x L).1 = true) ↔ (hcFreeBit G v x = true)
  rw [hcNeighborScan_true_iff]
  simp only [hcFreeBit, decide_eq_true_eq, hcFree]
  constructor
  · intro h u hu
    exact h u ((hmem u).mpr hu)
  · intro h u hu
    exact h u ((hmem u).mp hu)

/-- A duplicate-free complete input list has exactly the graph degree. The
neighbor finset is used solely in this proof, never to generate execution input. -/
theorem hcNeighborList_length_eq_degree (v : Fin n) (L : List (Fin n))
    (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup) :
    L.length = G.degree v := by
  have hfin : L.toFinset = G.neighborFinset v := by
    ext u
    simp only [List.mem_toFinset, G.mem_neighborFinset, hmem]
  calc
    L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = G.degree v := by rw [hfin, G.card_neighborFinset_eq_degree]

/-- The full exact execution specification, with no assumed output or cost
certificate beyond correctness and nonduplication of the input adjacency list. -/
theorem hcNeighborScan_spec (v : Fin n) (L : List (Fin n))
    (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup) (x : Fin n → Bool) :
    hcNeighborScan x L = (hcFreeBit G v x, G.degree v) := by
  apply Prod.ext
  · exact hcNeighborScan_eq_free G v L hmem x
  · rw [hcNeighborScan_visits, hcNeighborList_length_eq_degree G v L hmem hnd]

/-- The input-list version of the actual raw update. It uses the supplied list,
not a universal quantifier over all vertices, in its execution body. -/
def hcListedRawUpdate (L : List (Fin n)) (v : Fin n) (b : Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x v (b && (hcNeighborScan x L).1)

/-- Real update consumer: complete list membership suffices for equality with
the original raw shared update; `Nodup` is only needed for the degree cost. -/
theorem hcListedRawUpdate_eq_raw (v : Fin n) (L : List (Fin n))
    (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (b : Bool) (x : Fin n → Bool) :
    hcListedRawUpdate L v b x = hcRawUpdate G v b x := by
  unfold hcListedRawUpdate hcRawUpdate
  rw [hcNeighborScan_eq_free G v L hmem x]

/-- The degree cap is consumed by the actual scanner's read count. -/
theorem hcNeighborScan_visits_le (Δ : ℕ) (v : Fin n) (L : List (Fin n))
    (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup)
    (hdeg : G.degree v ≤ Δ) (x : Fin n → Bool) :
    (hcNeighborScan x L).2 ≤ Δ := by
  rw [hcNeighborScan_visits, hcNeighborList_length_eq_degree G v L hmem hnd]
  exact hdeg

end QuantumAlgorithmResearch.CouplingWarmStart
