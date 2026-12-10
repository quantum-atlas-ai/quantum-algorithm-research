module

public import Init.Data.Rat.Lemmas
import Lean.Elab.Tactic.Grind

/-! Cut energy and the scalar bounds behind the parity trace-moment argument. -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.Round3

/-- Square energy of the summands, of the oriented flow across a cut. -/
def squareSum : List Rat → Rat
  | [] => 0
  | x :: xs => x * x + squareSum xs

/-- A list of rational squares has nonnegative energy. -/
private theorem squareSum_nonneg (xs : List Rat) : 0 ≤ squareSum xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : 0 ≤ x * x := by
      by_cases h : 0 ≤ x
      · exact Rat.mul_nonneg h h
      · have hneg : 0 ≤ -x := by grind
        have hh := Rat.mul_nonneg hneg hneg
        grind
    simp only [squareSum]
    grind

/-- The discrete Cauchy-Schwarz bound for the flow across an oriented cut. -/
private theorem sum_square_le (xs : List Rat) :
    xs.sum * xs.sum ≤ (xs.length : Rat) * squareSum xs := by
  induction xs with
  | nil => simp [squareSum]
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, squareSum]
    have hm : 0 ≤ (xs.length : Rat) := by grind
    have hm1 : 0 ≤ (xs.length : Rat) + 1 := by grind
    let m : Rat := xs.length
    let u := xs.sum
    let d := squareSum xs
    change u * u ≤ m * d at ih
    have h₁ := Rat.mul_le_mul_of_nonneg_left ih hm1
    have hw := squareSum_nonneg [u - m * x]
    simp only [squareSum] at hw
    have hgoal : m * ((x + u) * (x + u)) ≤ m * ((m + 1) * (x * x + d)) := by
      grind
    by_cases h : xs.length = 0
    · simp [List.eq_nil_of_length_eq_zero h, squareSum, Rat.add_zero]
    · have hpos : 0 < xs.length := Nat.pos_of_ne_zero h
      have hp : 0 < m := by
        simpa [m] using (Rat.natCast_lt_natCast.mpr hpos)
      have hc : (x + u) * (x + u) ≤ (m + 1) * (x * x + d) := by
        exact Rat.le_of_mul_le_mul_left hgoal hp
      simpa [Rat.natCast_add, m, u, d] using hc

/-- A unit net flow across equally weighted spokes forces a cut energy lower bound. -/
theorem unit_cut_energy (xs : List Rat) (h : xs.sum = 1) :
    1 ≤ (xs.length : Rat) * squareSum xs := by
  simpa [h] using sum_square_le xs

/-- Sum after partitioning the missing-bit configurations into opposite-sign
pairs. Each coefficient can be a matrix entry or a trace coefficient. -/
theorem cancellation (coeffs : List Rat) :
    (coeffs.flatMap fun c => [c, -c]).sum = 0 := by
  induction coeffs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.sum_cons, ih]
    grind

/-- The trace moment after comparing the bases and clearing denominators. -/
theorem trace_moment_memory (r s base : Nat) (hb : 0 < base)
    (hm : (2 * base) ^ r ≤ 2 ^ s * base ^ r) : r ≤ s := by
  rw [Nat.mul_pow] at hm
  have hpos : 0 < base ^ r := Nat.pow_pos hb
  have h := Nat.le_of_mul_le_mul_right hm hpos
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.Round3
