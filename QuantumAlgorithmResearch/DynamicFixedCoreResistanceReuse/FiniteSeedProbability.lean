module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Probability on the finite random seed
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {Ω Ω' J : Type} [Fintype Ω] [Fintype Ω'] [Fintype J]

/-- The expectation under the uniform law of the literal finite seed. -/
noncomputable def seedMean (f : Ω → ℝ) : ℝ :=
  (∑ o, f o) / (Fintype.card Ω : ℝ)

/-- The probability of a finite-seed event is the mean of its indicator. -/
noncomputable def seedChance (p : Ω → Prop) : ℝ := by
  classical
  exact seedMean (fun o => if p o then 1 else 0)

theorem seedMean_mono {f g : Ω → ℝ} (h : ∀ o, f o ≤ g o) :
    seedMean f ≤ seedMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun o _ => h o) (Nat.cast_nonneg _)

theorem seedMean_const [Nonempty Ω] (a : ℝ) :
    seedMean (fun _ : Ω => a) = a := by
  rw [seedMean, sum_const, card_univ, nsmul_eq_mul, mul_comm]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem seedMean_mul (a : ℝ) (f : Ω → ℝ) :
    seedMean (fun o => a * f o) = a * seedMean f := by
  rw [seedMean, ← mul_sum, mul_div_assoc, seedMean]

theorem seedMean_add (f g : Ω → ℝ) :
    seedMean (fun o => f o + g o) = seedMean f + seedMean g := by
  simp only [seedMean, sum_add_distrib, add_div]

omit [Fintype J] in
theorem seedMean_sum (s : Finset J) (f : J → Ω → ℝ) :
    seedMean (fun o => ∑ j ∈ s, f j o) = ∑ j ∈ s, seedMean (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seedMean]
  | insert i s hi ih => simp only [sum_insert hi, seedMean_add, ih]

/-- Relabeling a seed does not change an expectation. -/
theorem seedMean_equiv (e : Ω ≃ Ω') (f : Ω' → ℝ) :
    seedMean (fun o => f (e o)) = seedMean f := by
  unfold seedMean
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ fun _ => rfl]

/-- A uniformly drawn product seed splits into the two uniform component seeds. -/
theorem seedMean_prod (f : Ω → Ω' → ℝ) :
    seedMean (fun p : Ω × Ω' => f p.1 p.2) =
      seedMean (fun a => seedMean (f a)) := by
  simp only [seedMean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [mul_comm (Fintype.card Ω : ℝ), ← div_div]
  simp only [div_eq_mul_inv, sum_mul]

/-- Independent coordinates of the literal product seed factor multiplicative scores. -/
theorem seedMean_pi [DecidableEq J] (f : J → Ω → ℝ) :
    seedMean (fun s : J → Ω => ∏ i, f i (s i)) = ∏ i, seedMean (f i) := by
  unfold seedMean
  rw [Fintype.card_fun, Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const, card_univ,
    Fintype.prod_sum]

theorem seedChance_mono {p q : Ω → Prop} (h : ∀ o, p o → q o) :
    seedChance p ≤ seedChance q := by
  classical
  unfold seedChance
  apply seedMean_mono
  intro o
  by_cases hp : p o
  · simp [hp, h o hp]
  · simp only [hp, ↓reduceIte]
    positivity

/-- The finite union bound takes the sum over the actual event indices. -/
theorem seedChance_exists (p : J → Ω → Prop) :
    seedChance (fun o => ∃ j, p j o) ≤ ∑ j, seedChance (p j) := by
  classical
  unfold seedChance
  rw [← seedMean_sum]
  apply seedMean_mono
  intro o
  by_cases he : ∃ j, p j o
  · obtain ⟨j, hj⟩ := he
    simpa only [ite_eq_left (show ∃ j, p j o from ⟨j, hj⟩), ite_eq_left hj] using
      (single_le_sum (f := fun j => if p j o then (1 : ℝ) else 0)
        (fun i _ => by positivity) (mem_univ j))
  · simp only [he, ↓reduceIte]
    exact sum_nonneg fun j _ => by positivity

/-- The two-event union bound. -/
theorem seedChance_or (p q : Ω → Prop) :
    seedChance (fun o => p o ∨ q o) ≤ seedChance p + seedChance q := by
  classical
  unfold seedChance
  rw [← seedMean_add]
  apply seedMean_mono
  intro o
  by_cases hp : p o <;> by_cases hq : q o <;> simp [hp, hq]

/-- Success and failure are complementary on the same finite tape. -/
theorem seedChance_not [Nonempty Ω] (p : Ω → Prop) : seedChance (fun o => ¬p o) = 1 - seedChance p := by
  classical
  have h : seedChance (fun o => ¬p o) + seedChance p = 1 := by
    unfold seedChance
    rw [← seedMean_add]
    refine (congrArg seedMean ?_).trans (seedMean_const (Ω := Ω) 1)
    funext o
    by_cases hp : p o <;> simp [hp]
  linarith only [h]

/-- The success events at distinct tape addresses have a product law. -/
theorem seedChance_forall_pi [DecidableEq J] (p : J → Ω → Prop) :
    seedChance (fun s : J → Ω => ∀ i, p i (s i)) = ∏ i, seedChance (p i) := by
  classical
  unfold seedChance
  rw [← seedMean_pi]
  apply congrArg seedMean
  funext s
  by_cases h : ∀ i, p i (s i)
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    symm
    exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Exponential Markov bound for a finite seed, with no additional probability model. -/
theorem seedChance_exp_ge (f : Ω → ℝ) (a : ℝ) :
    seedChance (fun o => a ≤ f o) ≤ Real.exp (-a) * seedMean (fun o => Real.exp (f o)) := by
  classical
  unfold seedChance
  rw [← seedMean_mul]
  apply seedMean_mono
  intro o
  by_cases ho : a ≤ f o
  · rw [ite_eq_left ho, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  · rw [ite_eq_right ho]
    positivity

/-- Ordinary Markov inequality, stated on the given literal finite sample space. -/
theorem seedChance_ge (f : Ω → ℝ) (hNonneg : ∀ o, 0 ≤ f o) (a : ℝ) (ha : 0 < a) :
    seedChance (fun o => a ≤ f o) ≤ seedMean f / a := by
  classical
  unfold seedChance
  rw [div_eq_mul_inv, mul_comm (seedMean f), ← seedMean_mul]
  refine seedMean_mono fun o => ?_
  by_cases h : a ≤ f o
  · rw [ite_eq_left h, ← div_eq_inv_mul]
    exact (le_div_iff₀ ha).mpr (by simpa only [one_mul] using h)
  · rw [ite_eq_right h]
    exact mul_nonneg (inv_nonneg.mpr ha.le) (hNonneg o)

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
