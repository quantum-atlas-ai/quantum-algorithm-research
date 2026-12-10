module

public import Mathlib.Data.BitVec
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.GetD

/-!

# Finite-word draws and exact conductance tickets
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- Choose the first valid random word, recording the exact list of words consumed. The
call cannot exceed its supplied finite tape. -/
def boundedDraw {b : ℕ} (bound : ℕ) : List (BitVec b) → Option (Fin bound) × List (BitVec b)
  | [] => (none, [])
  | word :: words =>
    if h : word.toNat < bound then (some ⟨word.toNat, h⟩, [word]) else
      let (result, consumed) := boundedDraw bound words
      (result, word :: consumed)

/-- The actual tape usage is a prefix, and unsuccessful draws have read the whole tape. -/
theorem boundedDraw_prefix {b : ℕ} (bound : ℕ) (tape : List (BitVec b)) :
    (boundedDraw bound tape).2 <+: tape ∧
      ((boundedDraw bound tape).1 = none → (boundedDraw bound tape).2 = tape) := by
  induction tape with
  | nil => simp [boundedDraw]
  | cons word words ih =>
    by_cases h : word.toNat < bound
    · simp only [boundedDraw, h, ↓reduceDIte, Option.some_ne_none, false_implies, and_true]
      exact ⟨words, rfl⟩
    · simp only [boundedDraw, h, ↓reduceDIte]
      obtain ⟨rest, hRest⟩ := ih.1
      exact ⟨⟨rest, congrArg (List.cons word) hRest⟩,
        fun hn => congrArg (List.cons word) (ih.2 hn)⟩

/-- The exact ticket interval begins at the weight of the preceding records. -/
def ticketStart (weights : List ℕ) (i : Fin weights.length) : ℕ :=
  (weights.take i.val).sum

/-- Lookup using subtraction on unsigned tickets. It preserves separate occurrences
of identical edge records and never selects zero-weight occurrences. -/
def locateTicket : (weights : List ℕ) → ℕ → Option (Fin weights.length)
  | [], _ => none
  | weight :: weights, ticket => if ticket < weight then some ⟨0, Nat.zero_lt_succ weights.length⟩ else
      (locateTicket weights (ticket - weight)).map Fin.succ

/-- An occurrence is selected exactly by its half-open interval of integer tickets. -/
theorem locateTicket_iff (weights : List ℕ) (ticket : ℕ) (i : Fin weights.length) :
    locateTicket weights ticket = some i ↔
      ticketStart weights i ≤ ticket ∧ ticket < ticketStart weights i + weights.get i := by
  induction weights generalizing ticket with
  | nil => exact Fin.elim0 i
  | cons w weights ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · by_cases ht : ticket < w
      · simp [locateTicket, ht, ticketStart]
      · cases he : locateTicket weights (ticket - w) <;>
          simp [locateTicket, ht, he, ticketStart]
    · have hStart : ticketStart (w :: weights) j.succ = w + ticketStart weights j := by
        rfl
      have hGet : (w :: weights).get j.succ = weights.get j := rfl
      rw [hStart, hGet, locateTicket]
      by_cases ht : ticket < w
      · rw [ite_eq_left ht]
        have hne : (0 : Fin (w :: weights).length) ≠ j.succ := by
          intro h
          have he := congrArg Fin.val h
          simp at he
        constructor
        · intro he
          exact (hne (Option.some.inj he)).elim
        · intro he
          have hh := he.1
          omega
      · rw [ite_eq_right ht]
        have he : (locateTicket weights (ticket - w)).map Fin.succ = some j.succ ↔
            locateTicket weights (ticket - w) = some j := by
          cases locateTicket weights (ticket - w) <;> simp
        rw [he, ih]
        omega

/-- The whole ticket interval of every occurrence lies within the sum of the input weights. -/
theorem ticketEnd_le_sum (weights : List ℕ) (i : Fin weights.length) :
    ticketStart weights i + weights.get i ≤ weights.sum := by
  induction weights with
  | nil => exact Fin.elim0 i
  | cons w weights ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ticketStart]
    · change (w + ticketStart weights j) + weights.get j ≤ w + weights.sum
      have h := ih j
      omega

/-- There are exactly as many tickets for an edge occurrence as its stored conductance. -/
theorem ticket_multiplicity (weights : List ℕ) (i : Fin weights.length) :
    ((univ : Finset (Fin weights.sum)).filter
      (fun j => locateTicket weights j.val = some i)).card = weights.get i := by
  let start := ticketStart weights i
  let selected := (univ : Finset (Fin weights.sum)).filter
    (fun j => locateTicket weights j.val = some i)
  let e : selected ≃ Fin (weights.get i) :=
    { toFun := fun j => ⟨j.val.val - start, by
        have h := (locateTicket_iff weights j.val.val i).mp (mem_filter.mp j.property).2
        change j.val.val - ticketStart weights i < weights.get i
        omega⟩
      invFun := fun k =>
        ⟨⟨start + k.val, by
          have h := ticketEnd_le_sum weights i
          have hk : k.val < weights.get i := k.isLt
          change ticketStart weights i + k.val < weights.sum
          omega⟩, mem_filter.mpr ⟨mem_univ _, (locateTicket_iff weights (start + k.val) i).mpr
            (show start ≤ start + k.val ∧ start + k.val < start + weights.get i by omega)⟩⟩
      left_inv := fun j => by
        apply Subtype.ext
        apply Fin.ext
        have h := (locateTicket_iff weights j.val.val i).mp (mem_filter.mp j.property).2
        change start + (j.val.val - start) = j.val.val
        dsimp [start]
        omega
      right_inv := fun k => by
        apply Fin.ext
        change start + k.val - start = k.val
        omega }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fin] at h
  exact h

/-- Every in-range ticket resolves. The zero-weight list has no in-range tickets. -/
theorem locateTicket_exists (weights : List ℕ) (ticket : ℕ) (ht : ticket < weights.sum) :
    ∃ i, locateTicket weights ticket = some i := by
  induction weights generalizing ticket with
  | nil => simp at ht
  | cons w weights ih =>
    by_cases hw : ticket < w
    · exact ⟨0, by simp [locateTicket, hw]⟩
    · have hTail : ticket - w < weights.sum := by simp only [List.sum_cons] at ht; omega
      obtain ⟨i, hi⟩ := ih _ hTail
      exact ⟨i.succ, by simp [locateTicket, hw, hi]⟩

/-- The literal ticket lookup has the same multiplicity on operator-valued scores
as on scalar scores. -/
theorem ticket_sum_nsmul {M : Type} [AddCommMonoid M] (weights : List ℕ)
    (f : Fin weights.length → M) :
    (∑ r : Fin weights.sum, (locateTicket weights r.val).elim 0 f) =
      ∑ i : Fin weights.length, weights.get i • f i := by
  have score (r : Fin weights.sum) : (locateTicket weights r.val).elim 0 f =
      ∑ i, if locateTicket weights r.val = some i then f i else 0 := by
    cases locateTicket weights r.val <;> simp
  simp_rw [score]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, ticket_multiplicity]

/-- Summation over accepted uniform tickets is literal summation with weight multiplicity.
This applies to arbitrary real scores of the selected record, including energy changes. -/
theorem ticket_sum_weighted (weights : List ℕ) (f : Fin weights.length → ℝ) :
    (∑ r : Fin weights.sum, (locateTicket weights r.val).elim 0 f) =
      ∑ i : Fin weights.length, (weights.get i : ℝ) * f i := by
  simpa only [nsmul_eq_mul] using ticket_sum_nsmul weights f

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
