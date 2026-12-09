module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Finite triangular solution and adversary progress

The progress bound assumes the edgewise readout inequality and the
per-query progress loss. The quantum query model supplies those hypotheses
in the analytic argument.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace ExplicitQLS

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A block acts on an explicit bottom vector by the usual row sum. -/
def blockMul (E : ι → ι → ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, E i j * u j

/-- The action of the scaled triangular block on its top and bottom coordinates. -/
def triangularAction (a : ℝ) (E : ι → ι → ℝ)
    (x : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => a * (x.1 i + blockMul E x.2 i), fun i => a * x.2 i)

/-- The explicit solution for a right-hand side supported on the bottom coordinates. -/
def triangularSolution (a : ℝ) (E : ι → ι → ℝ) (u : ι → ℝ) :
    (ι → ℝ) × (ι → ℝ) :=
  (fun i => -blockMul E (fun j => u j / a) i, fun i => u i / a)

/-- The triangular hard instance really has the displayed solution. -/
theorem triangular_solution (a : ℝ) (ha : a ≠ 0) (E : ι → ι → ℝ) (u : ι → ℝ) :
    triangularAction a E (triangularSolution a E u) = (fun _ => 0, u) := by
  apply Prod.ext
  · funext i
    simp [triangularAction, triangularSolution]
  · funext i
    exact mul_div_cancel₀ (u i) ha

/-- A wrong sign on any coordinate of magnitude `s` costs at least `s^2`. -/
theorem wrong_sign_charge {s x y : ℝ} (hs : 0 ≤ s) (hx : x = s ∨ x = -s)
    (hwrong : x * y ≤ 0) : s ^ 2 ≤ (y - x) ^ 2 := by
  have hsq : x ^ 2 = s ^ 2 := by rcases hx with rfl | rfl <;> ring
  nlinarith [sq_nonneg y, hsq, hwrong, hs]

/-- Each misdecoded row charges a disjoint coordinate of the squared vector error. -/
theorem sign_error_budget (s : ℝ) (hs : 0 ≤ s) (x y : ι → ℝ)
    (hsignal : ∀ i, x i = s ∨ x i = -s) (bad : Finset ι)
    (hbad : ∀ i ∈ bad, x i * y i ≤ 0) :
    (bad.card : ℝ) * s ^ 2 ≤ ∑ i, (y i - x i) ^ 2 := by
  calc
    (bad.card : ℝ) * s ^ 2 = ∑ _i ∈ bad, s ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ bad, (y i - x i) ^ 2 :=
      sum_le_sum fun i hi => wrong_sign_charge hs (hsignal i) (hbad i hi)
    _ ≤ ∑ i, (y i - x i) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _

variable {Edge : Type*}

/-- One outcome of the bit readout, averaged across oriented edges. -/
private theorem half_edge_overlap (edges : Finset Edge) (w f g : Edge → ℝ)
    (hw : ∀ t ∈ edges, 0 ≤ w t)
    (hf : ∀ t ∈ edges, 0 ≤ f t) (hg : ∀ t ∈ edges, 0 ≤ g t) :
    (∑ t ∈ edges, w t * √(f t * g t)) ^ 2 ≤
      (∑ t ∈ edges, w t * f t) * ∑ t ∈ edges, w t * g t := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul edges
    (fun t ht => mul_nonneg (hw t ht) (hf t ht))
    (fun t ht => mul_nonneg (hw t ht) (hg t ht)) ?_
  intro t ht
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (hf t ht) (hg t ht))]
  exact le_of_eq (by ring)

/-- An affine calculation converts error at most three eighths into an overlap gap. -/
private theorem half_gap {e z : ℝ} (he : e ≤ 3 / 8) (hz : z ^ 2 ≤ e * (1 - e)) :
    z ≤ 31 / 64 := by
  have he' : e * (1 - e) ≤ 15 / 64 := by
    nlinarith [mul_nonneg (show 0 ≤ 3 / 8 - e by linarith)
      (show 0 ≤ 5 / 8 - e by linarith)]
  by_contra! hz'
  nlinarith [sq_nonneg (z - 31 / 64)]

/-- Opposite endpoint bits force average overlap loss when the marginal bit error is small. -/
theorem final_overlap_bound (edges : Finset Edge) (w p q ov : Edge → ℝ) (e : ℝ)
    (hw : ∀ t ∈ edges, 0 ≤ w t) (hmass : ∑ t ∈ edges, w t = 1)
    (hp : ∀ t ∈ edges, p t ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t ∈ edges, q t ∈ Set.Icc (0 : ℝ) 1)
    (hpavg : ∑ t ∈ edges, w t * p t = e)
    (hqavg : ∑ t ∈ edges, w t * q t = e)
    (he : e ≤ 3 / 8)
    (hov : ∀ t ∈ edges, ov t ≤ √((1 - p t) * q t) + √(p t * (1 - q t))) :
    ∑ t ∈ edges, w t * ov t ≤ 31 / 32 := by
  have hp' : ∑ t ∈ edges, w t * (1 - p t) = 1 - e := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
    rw [hmass, hpavg]
  have hq' : ∑ t ∈ edges, w t * (1 - q t) = 1 - e := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
    rw [hmass, hqavg]
  have hleft := half_edge_overlap edges w (fun t => 1 - p t) q hw
    (fun t ht => sub_nonneg.mpr (hp t ht).2) (fun t ht => (hq t ht).1)
  have hright := half_edge_overlap edges w p (fun t => 1 - q t) hw
    (fun t ht => (hp t ht).1) (fun t ht => sub_nonneg.mpr (hq t ht).2)
  rw [hp', hqavg, mul_comm (1 - e)] at hleft
  rw [hpavg, hq'] at hright
  calc
    _ ≤ ∑ t ∈ edges, w t * (√((1 - p t) * q t) + √(p t * (1 - q t))) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hov t ht) (hw t ht)
    _ ≤ 31 / 32 := by
      simp_rw [mul_add, sum_add_distrib]
      linarith [half_gap he hleft, half_gap he hright]

/-- A sequence of bounded single-query progress losses telescopes to a query charge. -/
theorem query_charge (W : ℕ → ℝ) (Q : ℕ) (mask : ℝ)
    (hstep : ∀ t < Q, W t ≤ W (t + 1) + 2 * mask)
    (hfinal : W Q ≤ 31 / 32 * W 0) :
    W 0 ≤ 64 * (Q : ℝ) * mask := by
  have hsum : ∀ t ≤ Q, W 0 ≤ W t + 2 * (t : ℝ) * mask := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.le_of_succ_le ht)
      have hcur := hstep t (Nat.lt_of_succ_le ht)
      rw [Nat.cast_succ]
      linarith
  linarith [hsum Q le_rfl]

/-- Regular edge mass, a query mask bound, and approximate readout imply a finite charge. -/
theorem query_charge_of_edge_overlap (edges : Finset Edge) (w p q ov : Edge → ℝ)
    (e : ℝ) (W : ℕ → ℝ) (Q : ℕ) (mask : ℝ)
    (hw : ∀ t ∈ edges, 0 ≤ w t) (hmass : ∑ t ∈ edges, w t = 1)
    (hp : ∀ t ∈ edges, p t ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t ∈ edges, q t ∈ Set.Icc (0 : ℝ) 1)
    (hpavg : ∑ t ∈ edges, w t * p t = e) (hqavg : ∑ t ∈ edges, w t * q t = e)
    (he : e ≤ 3 / 8)
    (hov : ∀ t ∈ edges, ov t ≤ √((1 - p t) * q t) + √(p t * (1 - q t)))
    (hzero : 0 ≤ W 0) (hread : W Q ≤ W 0 * ∑ t ∈ edges, w t * ov t)
    (hstep : ∀ t < Q, W t ≤ W (t + 1) + 2 * mask) :
    W 0 ≤ 64 * (Q : ℝ) * mask := by
  have hend := mul_le_mul_of_nonneg_left
    (final_overlap_bound edges w p q ov e hw hmass hp hq hpavg hqavg he hov) hzero
  apply query_charge W Q mask hstep
  calc
    W Q ≤ W 0 * ∑ t ∈ edges, w t * ov t := hread
    _ ≤ W 0 * (31 / 32) := hend
    _ = 31 / 32 * W 0 := mul_comm _ _

end ExplicitQLS
