module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.TicketCoupling
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CoupledElimination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-!

# Exact rational and rounded word tickets on aligned occurrences
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {n w b : ℕ} {V : Type}

/-- Clear all denominator factors from one rational incidence table. -/
def rationalTicketScale (x : Fin n → ℚ) : ℕ := ∏ i, (x i).den

/-- Each exact rational score is multiplied by the same integer scale.
The common product is computed when the table is formed. -/
def rationalTickets (x : Fin n → ℚ) : Fin n → ℕ :=
  let scale := rationalTicketScale x
  fun i => (x i).num.natAbs * (scale / (x i).den)

/-- Rational scores are preserved exactly after integer denominator clearing. -/
theorem rationalTickets_exact (x : Fin n → ℚ) (h : ∀ i, 0 ≤ x i) (i : Fin n) :
    (rationalTickets x i : ℝ) = (rationalTicketScale x : ℝ) * (x i : ℝ) := by
  have hDiv : (x i).den ∣ rationalTicketScale x :=
    Finset.dvd_prod_of_mem _ (mem_univ i)
  have hDen : ((x i).den : ℝ) ≠ 0 := by exact_mod_cast (x i).den_nz
  have hNum : (0 : ℤ) ≤ (x i).num := Rat.num_nonneg.mpr (h i)
  have hQ : (x i : ℝ) = ((x i).num : ℝ) / ((x i).den : ℝ) := by
    nth_rw 1 [← Rat.num_div_den (x i)]
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [rationalTickets, Nat.cast_mul, Nat.cast_div hDiv (by exact_mod_cast (x i).den_nz),
    Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hNum), hQ]
  ring

/-- The exact table and its rounded version use literal shared occurrence
positions. This is the actual program consuming a joint bounded word tape. -/
def coupledWeightDraw (edges : Fin n → CoupledEdge V w) (tape : List (BitVec b)) :
    (Option (Fin n) × Option (Fin n)) × List (BitVec b) :=
  let left := rationalTickets (fun i => (edges i).ideal)
  let right i := (edges i).rounded.toNat
  let (result, read) := boundedDraw (ticketTotal left * ticketTotal right) tape
  (result.elim (none, none) (fun t => drawCoupledTicket left right t.val), read)

/-- Rounding down and preserving a common fraction of every conductance
preserves at least that fraction of the normalized ticket mass. -/
theorem coupledWeight_ratio (edges : Fin n → CoupledEdge V w) (s : ℕ) (l : ℝ)
    (h : ∀ i, (edges i).close s l) :
    let left := rationalTickets (fun i => (edges i).ideal)
    let right i := (edges i).rounded.toNat
    (∀ i, l * ((left i : ℝ) * (ticketTotal right : ℝ)) ≤
      (right i : ℝ) * (ticketTotal left : ℝ)) := by
  let ideal (i : Fin n) := (edges i).ideal
  let left := rationalTickets ideal
  let right (i : Fin n) := (edges i).rounded.toNat
  let D : ℝ := rationalTicketScale ideal
  have hNonneg (i : Fin n) : 0 ≤ ideal i := by
    have hr : (0 : ℝ) ≤ (ideal i : ℝ) := (Nat.cast_nonneg _).trans (h i).2.2
    exact_mod_cast hr
  have hTotal : (ticketTotal left : ℝ) = D * ∑ j, (ideal j : ℝ) := by
    rw [ticketTotal_eq, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun j _ => rationalTickets_exact ideal hNonneg j
  have hSum : (ticketTotal right : ℝ) ≤ ∑ j, (ideal j : ℝ) := by
    rw [ticketTotal_eq, Nat.cast_sum]
    exact sum_le_sum fun j _ => (h j).2.2
  change ∀ i, l * ((left i : ℝ) * (ticketTotal right : ℝ)) ≤
    (right i : ℝ) * (ticketTotal left : ℝ)
  intro i
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hWeighted := mul_le_mul (h i).2.1 hSum (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hLift := mul_le_mul_of_nonneg_left hWeighted hD
  rw [hTotal, rationalTickets_exact ideal hNonneg i]
  convert hLift using 1 <;> ring

/-- When the two prefix executions agree on their occurrence history, the
next weighted draw fails with the explicitly bounded mismatch plus the
bounded tape's rejection mass. This uses their computed score tables. -/
theorem coupledWeight_failure (edges : Fin n → CoupledEdge V w) (s : ℕ) (l : ℝ)
    (hl₁ : l ≤ 1) (h : ∀ i, (edges i).close s l)
    (d : ℕ)
    (hP : 0 < ticketTotal (rationalTickets (fun i => (edges i).ideal)))
    (hQ : 0 < ticketTotal (fun i => (edges i).rounded.toNat))
    (hb : ticketTotal (rationalTickets (fun i => (edges i).ideal)) *
      ticketTotal (fun i => (edges i).rounded.toNat) ≤ 2 ^ b) :
    let N := ticketTotal (rationalTickets (fun i => (edges i).ideal)) *
      ticketTotal (fun i => (edges i).rounded.toNat)
    let ρ : ℝ := ((2 ^ b - N : ℕ) : ℝ) / (2 ^ b : ℝ)
    seedChance (fun seed : Fin d → Fin (2 ^ b) =>
      let result := coupledWeightDraw edges (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))
      result.1.1 = none ∨ result.1.2 = none ∨ ticketDisagrees result.1) ≤
      (1 - ρ ^ d) * (1 - l) + ρ ^ d := by
  let left := rationalTickets (fun i => (edges i).ideal)
  let right i := (edges i).rounded.toNat
  let N := ticketTotal left * ticketTotal right
  have hRatio := coupledWeight_ratio edges s l h
  refine (seedChance_mono ?_).trans (boundedCoupledTicket_failure (b := b) left right l hP hQ hl₁ hRatio hb d)
  intro seed hBad
  let tape := List.ofFn (fun i => (BitVec.equivFin (m := b)).symm (seed i))
  change ((boundedDraw N tape).1).elim True (fun t => ticketDisagrees (drawCoupledTicket left right t.val))
  cases ht : (boundedDraw N tape).1 with
  | none => trivial
  | some t =>
    let shared := overlapScores left right
    let a := ticketTotal shared
    have hSome (weights : Fin n → ℕ) (j : ℕ) (hj : j < ticketTotal weights) :
        (decodeScores weights j).isSome := by
      obtain ⟨i, hi⟩ := locateTicket_exists (List.ofFn weights) j hj
      simp [decodeScores, hi]
    have hlaw (weights : Fin n → ℕ) (i : ℕ) (hi : i < ticketTotal weights) : decodeScores weights i ≠ none :=
      Option.isSome_iff_ne_none.mp (hSome weights i hi)
    change (coupledWeightDraw edges tape).1.1 = none ∨
      (coupledWeightDraw edges tape).1.2 = none ∨ ticketDisagrees (coupledWeightDraw edges tape).1 at hBad
    have hResult : (coupledWeightDraw edges tape).1 = drawCoupledTicket left right t.val := by
      change ((boundedDraw N tape).1).elim (none, none) (fun j => drawCoupledTicket left right j.val) = _
      rw [ht]
      rfl
    rw [hResult] at hBad
    by_cases ha : t.val < a
    · have hleft : (drawCoupledTicket left right t.val).1 ≠ none := by simpa [drawCoupledTicket, a, shared, ha] using hlaw shared t.val ha
      have hright : (drawCoupledTicket left right t.val).2 ≠ none := by simpa [drawCoupledTicket, a, shared, ha] using hlaw shared t.val ha
      exact hBad.resolve_left hleft |>.resolve_left hright
    · obtain ⟨hLeft, hRight⟩ := coupling_total left right
      have hT : t.val < N := t.isLt
      have h1 : t.val - a < ticketTotal (leftOnlyScores left right) := by
        change a + _ = N at hLeft
        omega
      have h2 : t.val - a < ticketTotal (rightOnlyScores left right) := by
        change a + _ = N at hRight
        omega
      have hleft : (drawCoupledTicket left right t.val).1 ≠ none := by
        simpa [drawCoupledTicket, a, shared, ha] using hlaw _ _ h1
      have hright : (drawCoupledTicket left right t.val).2 ≠ none := by
        simpa [drawCoupledTicket, a, shared, ha] using hlaw _ _ h2
      exact hBad.resolve_left hleft |>.resolve_left hright

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
