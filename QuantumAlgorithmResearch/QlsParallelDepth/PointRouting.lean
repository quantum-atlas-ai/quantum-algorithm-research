module

public import QuantumAlgorithmResearch.QlsParallelDepth.SparsePointWalk
import Mathlib.Data.List.OfFn

/-!

The sparse preparation router uses the first matching location slot. Shared
keys erase that slot and private failure keys retain it. These two actions
extend to a single reversible basis action on both banks of the workspace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PointRouting

open SparsePointWalk

/-- Endpoint, location slot, quadrature channel, and comparison tick. -/
abbrev Source (aw s T : ℕ) := BitVec aw × Fin s × Fin 4 × Fin T

/-- A public key stores the two endpoints. Each side uses a different bank
for failure, and preserves the old slot there. -/
abbrev Key (aw s T : ℕ) :=
  (BitVec aw × BitVec aw × Fin 4 × Fin T) ⊕ (Bool × Source aw s T)

/-- Row and column tables of a padded address space. -/
abbrev Access (aw s T vw : ℕ) := PointAccess (BitVec aw) s T aw vw

/-- The appropriate location query for each side of the preparation. -/
def location {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) :
    BitVec aw × Fin s → BitVec aw :=
  if side then D.col else D.row


private theorem run_addressed_reads {aw s : ℕ} (table : BitVec aw × Fin s → BitVec aw)
    (endpoint : BitVec aw) (slots : List (Fin s)) (hs : slots.Nodup)
    (scratch : Fin s → BitVec aw) (i : Fin s) :
    runRequests table (slots.map (fun j => Request.mk (endpoint, j) j)) scratch i =
      if i ∈ slots then pointXor table (endpoint, i) (scratch i) else scratch i := by
  induction slots generalizing scratch with
  | nil => simp [runRequests]
  | cons j slots ih =>
    have hnd := List.nodup_cons.mp hs
    change runRequests table (slots.map (fun j => Request.mk (endpoint, j) j))
      (Function.update scratch j (pointXor table (endpoint, j) (scratch j))) i = _
    rw [ih hnd.2]
    by_cases he : i = j
    · subst i
      simp [hnd.1]
    · simp [he, Function.update_of_ne]

/-- Execute the generated scan into the actual answer register for each slot. -/
theorem scan_answer {aw s : ℕ} (table : BitVec aw × Fin s → BitVec aw)
    (endpoint : BitVec aw) (scratch : Fin s → BitVec aw) (i : Fin s) :
    runRequests table (scan (fun j => (endpoint, j))) scratch i =
      pointXor table (endpoint, i) (scratch i) := by
  unfold scan
  rw [List.ofFn_eq_map, run_addressed_reads table endpoint _ (List.nodup_finRange s)]
  simp

/-- The canonical slot for an endpoint pair. The scan starts at slot zero
and a duplicate occurrence can never become a second shared key. -/
def firstSlot {aw s : ℕ} (table : BitVec aw × Fin s → BitVec aw)
    (endpoint neighbor : BitVec aw) : Option (Fin s) :=
  let answers := runRequests table (scan (fun j => (endpoint, j))) (fun _ => 0#aw)
  (List.finRange s).find? (fun slot => answers slot == neighbor)

/-- Uncomputing a known canonical slot reproduces its addressed answer. -/
theorem firstSlot_answer {aw s : ℕ} (table : BitVec aw × Fin s → BitVec aw)
    (endpoint neighbor : BitVec aw) (slot : Fin s)
    (h : firstSlot table endpoint neighbor = some slot) :
    pointXor table (endpoint, slot) 0#aw = neighbor := by
  have hx := List.find?_some h
  change (runRequests table (scan (fun j => (endpoint, j))) (fun _ => 0#aw) slot == neighbor) = true at hx
  simpa only [scan_answer, beq_iff_eq] using hx


/-- All the scan answers can be cleared by the reverse word after selecting
the canonical slot. Its charged length is twice the number of slots. -/
theorem firstSlot_scan_cleanup {aw s : ℕ} (table : BitVec aw × Fin s → BitVec aw)
    (endpoint : BitVec aw) (scratch : Fin s → BitVec aw) :
    let read := scan (fun j : Fin s => (endpoint, j))
    runRequests table read.reverse (runRequests table read scratch) = scratch ∧
      (read ++ read.reverse).length = 2 * s :=
  ⟨runRequests_reverse _ _ _, scan_roundtrip_count _⟩

/-- A duplicate-padded location can use the public key precisely when the
canonical scan selects the current slot. Columns additionally test the digit. -/
def route {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) (src : Source aw s T) :
    Key aw s T :=
  let (i, slot, c, t) := src
  let table := location D side
  let j := pointXor table (i, slot) 0#aw
  if firstSlot table i j = some slot then
    if side then
      if t.val < (D.thresholdRead j i c).val then .inl (j, i, c, t) else .inr (side, src)
    else .inl (i, j, c, t)
  else .inr (side, src)

/-- The candidate inverse clears the neighbor pair by looking up its old slot.
Failure keys need no location read to recover the source. -/
def candidate {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) :
    Key aw s T → Option (Source aw s T)
  | .inl (i, j, c, t) =>
    let (a, b) := if side then (j, i) else (i, j)
    (firstSlot (location D side) a b).map (fun slot => (a, slot, c, t))
  | .inr (bank, src) => if bank = side then some src else none

/-- A public key retains the address and the canonical scan recovers its slot. -/
theorem candidate_route {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool)
    (src : Source aw s T) : candidate D side (route D side src) = some src := by
  obtain ⟨i, slot, c, t⟩ := src
  cases side with
  | false =>
    by_cases h : firstSlot D.row i (pointXor D.row (i, slot) 0#aw) = some slot <;>
      simp [route, candidate, location, h]
  | true =>
    by_cases h : firstSlot D.col i (pointXor D.col (i, slot) 0#aw) = some slot
    · by_cases ht : t.val < (D.thresholdRead (pointXor D.col (i, slot) 0#aw) i c).val <;>
        simp [route, candidate, location, h, ht]
    · simp [route, candidate, location, h]

/-- Reject unallocated output keys on arbitrary workspace states. -/
def unroute {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) (key : Key aw s T) :
    Option (Source aw s T) :=
  (candidate D side key).filter (fun src => decide (route D side src = key))

/-- On the allocated branch, the reverse computation recovers every input bit. -/
theorem unroute_route {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool)
    (src : Source aw s T) : unroute D side (route D side src) = some src := by
  simp [unroute, candidate_route]

private theorem route_of_unroute {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool)
    (key : Key aw s T) (src : Source aw s T) (h : unroute D side key = some src) :
    route D side src = key := by
  unfold unroute at h
  cases hv : candidate D side key with
  | none => simp [hv] at h
  | some v =>
    simp only [hv, Option.filter_some, decide_eq_true_eq] at h
    by_cases he : route D side v = key
    · have hv' : v = src := by simpa [he] using h
      exact hv' ▸ he
    · simp [he] at h

/-- The full-space routing action swaps the allocated source and key banks
and acts as the identity on every unallocated key. -/
def basisStep {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) :
    Source aw s T ⊕ Key aw s T → Source aw s T ⊕ Key aw s T
  | .inl src => .inr (route D side src)
  | .inr key => match unroute D side key with
    | some src => .inl src
    | none => .inr key

/-- The full-space action is reversible even on dirty and unallocated inputs. -/
theorem basisStep_involutive {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) :
    Function.Involutive (basisStep D side) := by
  intro v
  cases v with
  | inl src => simp [basisStep, unroute_route]
  | inr key =>
    cases h : unroute D side key with
    | none => simp [basisStep, h]
    | some src => simpa only [basisStep, h, Sum.inr.injEq] using route_of_unroute D side key src h

/-- The permutation produced by the reversible sparse router. -/
def router {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) :
    Equiv.Perm (Source aw s T ⊕ Key aw s T) :=
  (basisStep_involutive D side).toPerm (basisStep D side)

/-- On prepared source states the full-space permutation implements the same
shared-key or private-key decision as the point lookups. -/
theorem router_source {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool)
    (src : Source aw s T) : router D side (.inl src) = .inr (route D side src) := rfl

end QuantumAlgorithmResearch.QlsParallelDepth.PointRouting
