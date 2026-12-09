module

public import Init.Data.Rat.Lemmas
import Lean.Elab.Tactic.Grind

/-! Pinned-history coercivity and the constants separating the two precision regimes. -/

public section

set_option autoImplicit false

namespace SumQLSRound3

/-- Square energy of the summands, for a list of rational increments or endpoint values. -/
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

/-- The discrete Cauchy-Schwarz bound. Apply to a path pin plus edge
increments, or to the flow across an oriented cut. -/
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

/-- Pointwise pinned-path bound, for any list of increments representing a
path from the pin. In the application the sum telescopes to the endpoint. -/
theorem pinned_point (pin : Rat) (increments : List Rat) :
    (pin + increments.sum) * (pin + increments.sum) ≤
      ((increments.length + 1 : Nat) : Rat) * (pin * pin + squareSum increments) := by
  exact sum_square_le (pin :: increments)

/-- A pointwise square bound controls the sum by the list length. -/
private theorem squareSum_le_of_each (xs : List Rat) (b : Rat)
    (hb : ∀ x ∈ xs, x * x ≤ b) : squareSum xs ≤ (xs.length : Rat) * b := by
  induction xs with
  | nil => simp [squareSum, Rat.zero_mul]
  | cons x xs ih =>
    have hx := hb x (by simp)
    have hs := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    simp only [squareSum, List.length_cons, Rat.natCast_add]
    grind

/-- When the endpoints range over vertices of a pinned path, the lists are
their oriented increments from the pin. The witness supplies the common
energy budget and the number of vertices bounds both list length and count. -/
theorem pinned_coercivity (paths : List (List Rat)) (pin E : Rat) (n : Nat)
    (he : 0 ≤ E) (hn : paths.length ≤ n)
    (hp : ∀ inc ∈ paths, inc.length + 1 ≤ n ∧ pin * pin + squareSum inc ≤ E) :
    squareSum (paths.map fun inc => pin + inc.sum) ≤ (n : Rat) * ((n : Rat) * E) := by
  have hn0 : 0 ≤ (n : Rat) := by grind
  have hnE := Rat.mul_nonneg hn0 he
  have hcap : ∀ y ∈ paths.map (fun inc => pin + inc.sum), y * y ≤ (n : Rat) * E := by
    intro y hy
    obtain ⟨inc, hmem, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hlen, heng⟩ := hp inc hmem
    have hlen' : ((inc.length + 1 : Nat) : Rat) ≤ n :=
      Rat.natCast_le_natCast.mpr hlen
    have hlen0 : 0 ≤ ((inc.length + 1 : Nat) : Rat) := by grind
    exact Rat.le_trans (pinned_point pin inc)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left heng hlen0)
        (Rat.mul_le_mul_of_nonneg_right hlen' he))
  have hbound := squareSum_le_of_each _ _ hcap
  have hcount : (paths.length : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  rw [List.length_map] at hbound
  exact Rat.le_trans hbound (Rat.mul_le_mul_of_nonneg_right hcount hnE)

/-- At the low-error scale, two preparation errors leave a positive state-distance gap. -/
theorem separating_precision (t eta : Rat)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ eta) (h : 128 * eta ≤ t) :
    64 * eta * (t * t + eta) ≤ t * t := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg ht ht)
  have h₂ := Rat.mul_le_mul_of_nonneg_right ht1 (Rat.mul_nonneg ht ht)
  have h₃ := Rat.le_trans h₁ h₂
  have h₄ := Rat.mul_le_mul_of_nonneg_right h he
  have hte : eta ≤ t := by grind
  have h₅ := Rat.mul_le_mul_of_nonneg_left hte ht
  have h₆ : 128 * eta * eta ≤ t * t := by grind
  have hadd : 128 * eta * (t * t) + 128 * eta * eta ≤ t * t + t * t := by grind
  grind

/-- At the high-error scale, the squared low-mode contribution fits the error budget. -/
theorem masking_precision (t eta : Rat) (ht : 0 ≤ t) (h : 2 * t ≤ eta) :
    2 * t * t ≤ eta * eta := by
  have hp : 0 ≤ 2 * t := by grind
  have hq : 0 ≤ eta := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left h hp
  have h₂ := Rat.mul_le_mul_of_nonneg_right h hq
  have h₃ := Rat.mul_nonneg ht ht
  grind

end SumQLSRound3
