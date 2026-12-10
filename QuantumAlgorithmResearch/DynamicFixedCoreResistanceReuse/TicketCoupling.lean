module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BoundedTicketLaw
import Mathlib.Tactic.FieldSimp

/-!

# Common and residual tickets for a coupled weight draw
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {n b : ℕ}

/-- The ticket total is the sum of an actual finite list of scores. -/
def ticketTotal (scores : Fin n → ℕ) : ℕ := (List.ofFn scores).sum

/-- The exact sum identity is used only in proofs. -/
theorem ticketTotal_eq (scores : Fin n → ℕ) : ticketTotal scores = ∑ i, scores i := by
  rw [ticketTotal, List.ofFn_eq_map]
  rfl

/-- Interpret the returned occurrence as an address in the given score table. -/
def decodeScores (scores : Fin n → ℕ) (ticket : ℕ) : Option (Fin n) :=
  (locateTicket (List.ofFn scores) ticket).map (Fin.cast List.length_ofFn)

/-- Actual scores have their exact ticket multiplicity, including repeated scores. -/
theorem decodeScores_sum (scores : Fin n → ℕ) (f : Option (Fin n) → ℝ) :
    (∑ t : Fin (ticketTotal scores), f (decodeScores scores t.val)) =
      ∑ i, (scores i : ℝ) * f (some i) := by
  let xs := List.ofFn scores
  let e : Fin xs.length ≃ Fin n := finCongr List.length_ofFn
  have hFun (t : Fin xs.sum) :
      f (decodeScores scores t.val) = (locateTicket xs t.val).elim 0 (fun i => f (some (e i))) := by
    obtain ⟨i, hi⟩ := locateTicket_exists xs t.val t.isLt
    change f ((locateTicket xs t.val).map (Fin.cast List.length_ofFn)) = _
    rw [hi]
    rfl
  change (∑ t : Fin xs.sum, f (decodeScores scores t.val)) = _
  simp only [hFun, ticket_sum_weighted]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hGet : xs.get i = scores (e i) := by
    change (List.ofFn scores)[i.val] = _
    rw [List.getElem_ofFn]
    rfl
  rw [hGet]

/-- Lift both weight tables to the common denominator. The overlap is the
pointwise minimum on the same edge occurrence. -/
def overlapScores (left right : Fin n → ℕ) : Fin n → ℕ :=
  let P := ticketTotal left
  let Q := ticketTotal right
  fun i => min (left i * Q) (right i * P)

def leftOnlyScores (left right : Fin n → ℕ) : Fin n → ℕ :=
  let shared := overlapScores left right
  let Q := ticketTotal right
  fun i => left i * Q - shared i

def rightOnlyScores (left right : Fin n → ℕ) : Fin n → ℕ :=
  let shared := overlapScores left right
  let P := ticketTotal left
  fun i => right i * P - shared i

private theorem left_scores_add (left right : Fin n → ℕ) (i : Fin n) :
    overlapScores left right i + leftOnlyScores left right i = left i * ticketTotal right :=
  Nat.add_sub_of_le (Nat.min_le_left _ _)

private theorem right_scores_add (left right : Fin n → ℕ) (i : Fin n) :
    overlapScores left right i + rightOnlyScores left right i = right i * ticketTotal left :=
  Nat.add_sub_of_le (Nat.min_le_right _ _)

/-- The overlap and either residual have the same total product count. -/
theorem coupling_total (left right : Fin n → ℕ) :
    ticketTotal (overlapScores left right) + ticketTotal (leftOnlyScores left right) =
        ticketTotal left * ticketTotal right ∧
      ticketTotal (overlapScores left right) + ticketTotal (rightOnlyScores left right) =
        ticketTotal left * ticketTotal right := by
  simp only [ticketTotal_eq, ← sum_add_distrib, left_scores_add, right_scores_add, ← sum_mul]
  exact ⟨trivial, mul_comm _ _⟩

/-- Execute one coupled draw. A ticket in the shared prefix causes the same
literal decoder result in both runs. The counter comes from the computed
overlap sum. -/
def drawCoupledTicket (left right : Fin n → ℕ) (ticket : ℕ) : Option (Fin n) × Option (Fin n) :=
  let shared := overlapScores left right
  let cutoff := ticketTotal shared
  if ticket < cutoff then
    let i := decodeScores shared ticket
    (i, i)
  else
    (decodeScores (leftOnlyScores left right) (ticket - cutoff),
      decodeScores (rightOnlyScores left right) (ticket - cutoff))

/-- Splitting a ticket interval into two blocks preserves its discrete sum. -/
theorem splitTicket_sum (a c : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin (a + c), f j.val) = (∑ j : Fin a, f j.val) + (∑ j : Fin c, f (a + j.val)) := by
  rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]

/-- The left projection of the actual coupling has the original weight law. -/
theorem drawCoupledTicket_left (left right : Fin n → ℕ) (f : Option (Fin n) → ℝ) :
    (∑ t : Fin (ticketTotal left * ticketTotal right), f (drawCoupledTicket left right t.val).1) =
      (ticketTotal right : ℝ) * ∑ i, (left i : ℝ) * f (some i) := by
  let a := ticketTotal (overlapScores left right)
  let c := ticketTotal (leftOnlyScores left right)
  have ht : a + c = ticketTotal left * ticketTotal right := (coupling_total left right).1
  rw [← ht, splitTicket_sum a c (fun t => f (drawCoupledTicket left right t).1)]
  have hL (t : Fin a) :
      (drawCoupledTicket left right t.val).1 = decodeScores (overlapScores left right) t.val := by
    simp [drawCoupledTicket, show t.val < ticketTotal (overlapScores left right) from t.isLt]
  have hR (t : Fin c) :
      (drawCoupledTicket left right (a + t.val)).1 = decodeScores (leftOnlyScores left right) t.val := by
    have h : ¬a + t.val < a := by omega
    simp [drawCoupledTicket, ← show a = ticketTotal (overlapScores left right) from rfl, h]
  simp only [hL, hR]
  rw [decodeScores_sum, decodeScores_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul, ← Nat.cast_add, left_scores_add, Nat.cast_mul]
  ring

/-- The right projection of the same draw has its own weight law. -/
theorem drawCoupledTicket_right (left right : Fin n → ℕ) (f : Option (Fin n) → ℝ) :
    (∑ t : Fin (ticketTotal left * ticketTotal right), f (drawCoupledTicket left right t.val).2) =
      (ticketTotal left : ℝ) * ∑ i, (right i : ℝ) * f (some i) := by
  let a := ticketTotal (overlapScores left right)
  let c := ticketTotal (rightOnlyScores left right)
  have ht : a + c = ticketTotal left * ticketTotal right := (coupling_total left right).2
  rw [← ht, splitTicket_sum a c (fun t => f (drawCoupledTicket left right t).2)]
  have hL (t : Fin a) :
      (drawCoupledTicket left right t.val).2 = decodeScores (overlapScores left right) t.val := by
    simp [drawCoupledTicket, show t.val < ticketTotal (overlapScores left right) from t.isLt]
  have hR (t : Fin c) :
      (drawCoupledTicket left right (a + t.val)).2 = decodeScores (rightOnlyScores left right) t.val := by
    have h : ¬a + t.val < a := by omega
    simp [drawCoupledTicket, ← show a = ticketTotal (overlapScores left right) from rfl, h]
  simp only [hL, hR]
  rw [decodeScores_sum, decodeScores_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul, ← Nat.cast_add, right_scores_add, Nat.cast_mul]
  ring

def ticketDisagrees {n : ℕ} (pair : Option (Fin n) × Option (Fin n)) : Prop := pair.1 ≠ pair.2

/-- The exact overlap of the two ticket tables controls disagreement. -/
theorem drawCoupledTicket_failure_from_mass (left right : Fin n → ℕ) (κ : ℝ)
    (hL : 0 < ticketTotal left) (hR : 0 < ticketTotal right)
    (hMass : κ * ((ticketTotal left * ticketTotal right : ℕ) : ℝ) ≤
      (ticketTotal (overlapScores left right) : ℝ)) :
    seedChance (fun t : Fin (ticketTotal left * ticketTotal right) =>
      ticketDisagrees (drawCoupledTicket left right t.val)) ≤ 1 - κ := by
  let a := ticketTotal (overlapScores left right)
  let c := ticketTotal (leftOnlyScores left right)
  let N := ticketTotal left * ticketTotal right
  have ht : a + c = N := (coupling_total left right).1
  have hAgreement (t : Fin N) (h : ticketDisagrees (drawCoupledTicket left right t.val)) : a ≤ t.val := by
    by_contra! hn
    simp only [ticketDisagrees, drawCoupledTicket, show t.val < ticketTotal (overlapScores left right) from hn,
      ↓reduceIte, ne_eq, not_true_eq_false] at h
  have hTail : seedChance (fun t : Fin N => a ≤ t.val) = (c : ℝ) / (N : ℝ) := by
    classical
    rw [← ht]
    unfold seedChance seedMean
    let mark (value : ℕ) : ℝ := @ite ℝ (a ≤ value) (Classical.propDecidable _) 1 0
    change (∑ j : Fin (a + c), mark j.val) / (Fintype.card (Fin (a + c)) : ℝ) =
      (c : ℝ) / ((a + c : ℕ) : ℝ)
    rw [Fintype.card_fin, splitTicket_sum a c mark]
    have h1 : (∑ j : Fin a, mark j.val) = 0 := by
      simp only [mark, Nat.not_le.mpr (Fin.isLt _), ↓reduceIte, sum_const_zero]
    have h2 : (∑ j : Fin c, mark (a + j.val)) = (c : ℝ) := by
      simp [mark]
    rw [h1, h2, zero_add]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.mul_pos hL hR
  refine (seedChance_mono hAgreement).trans (hTail.trans_le ((div_le_iff₀ hN).mpr ?_))
  have hCast : (a : ℝ) + (c : ℝ) = (N : ℝ) := by exact_mod_cast ht
  linarith only [hMass, hCast]

/-- A disagreement can only use a residual ticket. If every normalized
right score dominates a fixed fraction of its left score, that fraction
lower bounds the common mass. -/
theorem drawCoupledTicket_failure (left right : Fin n → ℕ) (κ : ℝ)
    (hL : 0 < ticketTotal left) (hR : 0 < ticketTotal right) (hκ : κ ≤ 1)
    (hRatio : ∀ i, κ * ((left i : ℝ) * (ticketTotal right : ℝ)) ≤
      (right i : ℝ) * (ticketTotal left : ℝ)) :
    seedChance (fun t : Fin (ticketTotal left * ticketTotal right) =>
      ticketDisagrees (drawCoupledTicket left right t.val)) ≤ 1 - κ := by
  apply drawCoupledTicket_failure_from_mass left right κ hL hR
  simp only [ticketTotal_eq (overlapScores left right), Nat.cast_sum]
  have hFactor : (∑ i, (left i : ℝ) * (ticketTotal right : ℝ)) =
      ((ticketTotal left * ticketTotal right : ℕ) : ℝ) := by
    rw [← sum_mul, ← Nat.cast_sum, ← ticketTotal_eq, Nat.cast_mul]
  rw [← hFactor, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [overlapScores, Nat.cast_min, Nat.cast_mul]
  exact le_min (by simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right hκ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) (hRatio i)

/-- A bounded tape produces the same coupling on accepted tickets. A
rejected tape is an additional failed draw, with its exact failure mass. -/
theorem boundedCoupledTicket_failure (left right : Fin n → ℕ) (κ : ℝ)
    (hL : 0 < ticketTotal left) (hR : 0 < ticketTotal right) (hκ : κ ≤ 1)
    (hRatio : ∀ i, κ * ((left i : ℝ) * (ticketTotal right : ℝ)) ≤
      (right i : ℝ) * (ticketTotal left : ℝ))
    (hb : ticketTotal left * ticketTotal right ≤ 2 ^ b) (d : ℕ) :
    let N := ticketTotal left * ticketTotal right
    let ρ : ℝ := ((2 ^ b - N : ℕ) : ℝ) / (2 ^ b : ℝ)
    seedChance (fun seed : Fin d → Fin (2 ^ b) =>
      ((boundedDraw N (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))).1).elim
        True (fun t => ticketDisagrees (drawCoupledTicket left right t.val))) ≤
      (1 - ρ ^ d) * (1 - κ) + ρ ^ d := by
  classical
  let N := ticketTotal left * ticketTotal right
  let ρ : ℝ := ((2 ^ b - N : ℕ) : ℝ) / (2 ^ b : ℝ)
  let fail (t : Option (Fin N)) : Prop := t.elim True (fun j => ticketDisagrees (drawCoupledTicket left right j.val))
  let f (t : Option (Fin N)) : ℝ := if fail t then 1 else 0
  have hlaw := boundedDraw_mean N (Nat.mul_pos hL hR) hb d f
  have hρ : ρ ≤ 1 := by
    refine (div_le_one (by positivity)).mpr ?_
    exact_mod_cast Nat.sub_le (2 ^ b) N
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  change seedMean (fun seed : Fin d → Fin (2 ^ b) =>
    f (boundedDraw N (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))).1) ≤
      (1 - ρ ^ d) * (1 - κ) + ρ ^ d
  rw [hlaw, show f none = 1 by simp [f, fail], mul_one]
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (drawCoupledTicket_failure left right κ hL hR hκ hRatio)
    (sub_nonneg.mpr (pow_le_one₀ hρ0 hρ))

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
