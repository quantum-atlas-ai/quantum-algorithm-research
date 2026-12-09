module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Query-relevant invariants of clipped nonnegative diffusion on a finite state space.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators

namespace QuantumAlgorithmResearch.SinglePairResistance.Clipped

variable {V : Type*}

/-- Mass above the amount reserved at a vertex. -/
noncomputable def excess (τ : ℝ) (r : V → ℝ) (v : V) : ℝ := r v - min (r v) τ

/-- The excess has nonnegative coefficients, even before imposing mass hypotheses. -/
theorem excess_nonneg (τ : ℝ) (r : V → ℝ) (v : V) : 0 ≤ excess τ r v := by
  exact sub_nonneg.mpr (min_le_left _ _)

variable [Fintype V]

/-- Diffusion with the transition convention `P destination source`. -/
noncomputable def move (P : V → V → ℝ) (r : V → ℝ) (v : V) : ℝ := ∑ u, P v u * r u

/-- A clipped step reserves mass locally and sends only the excess. -/
noncomputable def step (P : V → V → ℝ) (τ : ℝ) (r : V → ℝ) (v : V) : ℝ :=
  min (r v) τ + move P (excess τ r) v

/-- Finite diffusion with the same clipping threshold at every round. -/
noncomputable def run (P : V → V → ℝ) (τ : ℝ) (start : V → ℝ) : ℕ → V → ℝ
  | 0 => start
  | k + 1 => step P τ (run P τ start k)

/-- Finite ordinary diffusion, used to dominate the unreserved mass. -/
noncomputable def heat (P : V → V → ℝ) (start : V → ℝ) : ℕ → V → ℝ
  | 0 => start
  | k + 1 => move P (heat P start k)

/-- Positive stencil entries make diffusion order preserving. -/
theorem move_mono {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    {a b : V → ℝ} (h : ∀ v, a v ≤ b v) (v : V) : move P a v ≤ move P b v := by
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (hP v u)

/-- Nonnegative input remains nonnegative after a clipped step. -/
theorem step_nonneg {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    {τ : ℝ} (hτ : 0 ≤ τ) {r : V → ℝ} (hr : ∀ v, 0 ≤ r v) (v : V) :
    0 ≤ step P τ r v := by
  apply add_nonneg (le_min (hr v) hτ)
  exact Finset.sum_nonneg fun u _ => mul_nonneg (hP v u) (excess_nonneg τ r u)

/-- A column-stochastic diffusion preserves the total mass through each clipped step. -/
theorem sum_step {P : V → V → ℝ} (stochastic : ∀ u, ∑ v, P v u = 1)
    (τ : ℝ) (r : V → ℝ) : ∑ v, step P τ r v = ∑ v, r v := by
  have flow : ∑ v, move P (excess τ r) v = ∑ v, excess τ r v := calc
    ∑ v, move P (excess τ r) v = ∑ u, ∑ v, P v u * excess τ r u := Finset.sum_comm
    _ = ∑ u, excess τ r u := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_mul, stochastic, one_mul]
  calc
    ∑ v, step P τ r v = (∑ v, min (r v) τ) + ∑ v, move P (excess τ r) v := by
      simp only [step, Finset.sum_add_distrib]
    _ = ∑ v, (min (r v) τ + excess τ r v) := by rw [flow, Finset.sum_add_distrib]
    _ = ∑ v, r v := Finset.sum_congr rfl fun v _ => by unfold excess; linarith

/-- A probability mass remains a probability mass at each round. -/
theorem run_probability {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    (stochastic : ∀ u, ∑ v, P v u = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) {start : V → ℝ} (hstart : ∀ v, 0 ≤ start v)
    (total : ∑ v, start v = 1) (k : ℕ) :
    (∀ v, 0 ≤ run P τ start k v) ∧ ∑ v, run P τ start k v = 1 := by
  induction k with
  | zero => exact ⟨hstart, total⟩
  | succ k ih =>
    exact ⟨step_nonneg hP hτ ih.1, (sum_step stochastic τ _).trans ih.2⟩

/-- Once a vertex reaches the reservation threshold it stays at or above it. -/
theorem threshold_stays {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    {τ : ℝ} {r : V → ℝ} {v : V} (h : τ ≤ r v) : τ ≤ step P τ r v := by
  rw [step, min_eq_right h]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun u _ => mul_nonneg (hP v u) (excess_nonneg τ r u))

/-- Every vertex whose row is used through round `T` is reserved in round `T`. -/
theorem threshold_stays_run {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    {τ : ℝ} {start : V → ℝ} {v : V} {k T : ℕ} (hk : k ≤ T)
    (h : τ < run P τ start k v) : τ ≤ run P τ start T v := by
  induction T, hk using Nat.le_induction with
  | base => exact h.le
  | succ _ _ ih => exact threshold_stays hP ih

/-- Charging each distinct used row once costs at most the reciprocal threshold per source. -/
theorem usedRows_card {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    (stochastic : ∀ u, ∑ v, P v u = 1)
    {τ : ℝ} (hτ : 0 < τ) {start : V → ℝ} (hstart : ∀ v, 0 ≤ start v)
    (total : ∑ v, start v = 1) (T : ℕ) (used : Finset V)
    (hused : ∀ v ∈ used, ∃ k ≤ T, τ < run P τ start k v) :
    (used.card : ℝ) ≤ 1 / τ := by
  have mass := run_probability hP stochastic hτ.le hstart total T
  apply (le_div_iff₀ hτ).2
  calc
    (used.card : ℝ) * τ = ∑ _v ∈ used, τ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ used, run P τ start T v := Finset.sum_le_sum fun v hv => by
      obtain ⟨k, hk, active⟩ := hused v hv
      exact threshold_stays_run hP hk active
    _ ≤ ∑ v, run P τ start T v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => mass.1 v)
    _ = 1 := mass.2

/-- One step's excess is bounded pointwise by the transported previous excess. -/
theorem excess_step_le {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    (τ : ℝ) (r : V → ℝ) (v : V) :
    excess τ (step P τ r) v ≤ move P (excess τ r) v := by
  have nonneg : 0 ≤ move P (excess τ r) v :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hP v u) (excess_nonneg τ r u)
  rw [excess]
  rcases le_total (step P τ r v) τ with h | h
  · simpa [min_eq_left h] using nonneg
  · rw [min_eq_right h, step]
    linarith [min_le_right (r v) τ]

/-- The one-step mass change is the untransported excess minus the transported excess. -/
theorem step_mass_change (P : V → V → ℝ) (τ : ℝ) (r : V → ℝ) (v : V) :
    r v - step P τ r v = excess τ r v - move P (excess τ r) v := by
  unfold step excess
  ring

/-- The excess is dominated at every round by ordinary diffusion from the initial mass. -/
theorem excess_run_le_heat {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    {τ : ℝ} (hτ : 0 ≤ τ) {start : V → ℝ} (hstart : ∀ v, 0 ≤ start v)
    (k : ℕ) (v : V) : excess τ (run P τ start k) v ≤ heat P start k v := by
  induction k generalizing v with
  | zero =>
    exact sub_le_self _ (le_min (hstart v) hτ)
  | succ k ih =>
    exact (excess_step_le hP τ (run P τ start k) v).trans (move_mono hP ih v)

/-- The signed residual has squared norm at most six times the reservation threshold
when both ordinary diffusions have pointwise mass at most twice the threshold. -/
theorem residual_energy {P : V → V → ℝ} (hP : ∀ v u, 0 ≤ P v u)
    (stochastic : ∀ u, ∑ v, P v u = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) {a b : V → ℝ} (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (sa : ∑ v, a v = 1) (sb : ∑ v, b v = 1) (T : ℕ)
    (heata : ∀ v, heat P a T v ≤ 2 * τ) (heatb : ∀ v, heat P b T v ≤ 2 * τ) :
    (∑ v, (run P τ a T v - run P τ b T v)) = 0 ∧
      (∑ v, (run P τ a T v - run P τ b T v) ^ 2) ≤ 6 * τ := by
  have ap := run_probability hP stochastic hτ ha sa T
  have bp := run_probability hP stochastic hτ hb sb T
  constructor
  · simp [Finset.sum_sub_distrib, ap.2, bp.2]
  have upper (start : V → ℝ) (hs : ∀ v, 0 ≤ start v)
      (mixed : ∀ v, heat P start T v ≤ 2 * τ) (v : V) :
      run P τ start T v ≤ 3 * τ := by
    have hex := (excess_run_le_heat hP hτ hs T v).trans (mixed v)
    unfold excess at hex
    linarith [min_le_right (run P τ start T v) τ]
  calc
    _ ≤ ∑ v, 3 * τ * (run P τ a T v + run P τ b T v) := by
      apply Finset.sum_le_sum
      intro v _
      let x := run P τ a T v
      let y := run P τ b T v
      have cap : |x - y| ≤ 3 * τ := abs_le.mpr
        ⟨by linarith [ap.1 v, upper b hb heatb v], by linarith [bp.1 v, upper a ha heata v]⟩
      have tri : |x - y| ≤ x + y := abs_le.mpr ⟨by linarith [ap.1 v], by linarith [bp.1 v]⟩
      change (x - y) ^ 2 ≤ _
      rw [← sq_abs, pow_two]
      exact (mul_le_mul_of_nonneg_right cap (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left tri (by positivity))
    _ = 6 * τ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, ap.2, bp.2]; ring

end QuantumAlgorithmResearch.SinglePairResistance.Clipped
