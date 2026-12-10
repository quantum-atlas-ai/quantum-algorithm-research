module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.RecordEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Direct endpoint comparison with the actual record distributions
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset
open scoped BigOperators

public section

/-- Comparing one fine and one rough endpoint incurs a linear cost in signal divided by the
angle gap. Both distances in the proof come from the actual purified query sequence. -/
theorem purified_endpoint_hybrid {Y J : Type} [Fintype Y] [Fintype J] [DecidableEq Y]
    [Nonempty (Y × J)] (σ : Equiv.Perm J) (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) {a b α β : ℝ}
    (hab : a ≤ b) (hα : 0 ≤ α) (hαβ : α ≤ β / 2) (hβ₁ : β ≤ 1)
    (fine rough : Finset Y) :
    let m := recordFunction (Equiv.refl J) (fun θ => purifiedState ψ θ slots)
    let f := recordFunction σ (fun θ => purifiedState ψ θ slots)
    (2 / 3 ≤ ∑ y ∈ fine, m y a) → (2 / 3 ≤ ∑ y ∈ rough, m y b) →
    (∀ y ∈ fine, |f y a| ≤ α * m y a) → (∀ y ∈ rough, β * m y b ≤ f y b) →
    β / 32 ≤ (slots.length : ℝ) * (b - a) := by
  let m := recordFunction (Equiv.refl J) (fun θ => purifiedState ψ θ slots)
  let f := recordFunction σ (fun θ => purifiedState ψ θ slots)
  let d := (slots.length : ℝ) * (b - a)
  change (2 / 3 ≤ ∑ y ∈ fine, m y a) → (2 / 3 ≤ ∑ y ∈ rough, m y b) →
    (∀ y ∈ fine, |f y a| ≤ α * m y a) → (∀ y ∈ rough, β * m y b ≤ f y b) → β / 32 ≤ d
  intro hf hr hfine hrough
  have hm := purifiedRecord_lipschitz (Equiv.refl J) ψ hψ slots hab
  have hSig := purifiedRecord_lipschitz σ ψ hψ slots hab
  have hTotal := purified_mass_normalized ψ hψ slots b
  change ∑ y, |m y b - m y a| ≤ _ at hm
  change ∑ y, |f y b - f y a| ≤ _ at hSig
  have hm' : ∑ y, |m y b - m y a| ≤ 2 * d := by dsimp [d]; exact hm.trans_eq (by ring)
  have hSig' : ∑ y, |f y b - f y a| ≤ 2 * d := by dsimp [d]; exact hSig.trans_eq (by ring)
  have hd : 0 ≤ d := mul_nonneg (by positivity) (sub_nonneg.mpr hab)
  by_cases hLarge : 1 / 24 ≤ d
  · linarith
  have hfine₂ : 2 / 3 - 2 * d ≤ ∑ y ∈ fine, m y b := by
    have hh : |(∑ y ∈ fine, m y b) - ∑ y ∈ fine, m y a| ≤ 2 * d := by
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans hm')
    linarith only [hf, (abs_le.mp hh).1]
  let good := fine ∩ rough
  have hUnion : ∑ y ∈ fine ∪ rough, m y b ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hTotal.1 y)).trans hTotal.2
  have hGood : 1 / 4 ≤ ∑ y ∈ good, m y b := by
    have he := sum_union_inter (f := fun y => m y b) (s₁ := fine) (s₂ := rough)
    change 1 / 4 ≤ ∑ y ∈ fine ∩ rough, m y b
    linarith only [he, hUnion, hfine₂, hr, hLarge]
  have hPair (y : Y) (hy : y ∈ good) :
      (β - α) * m y b ≤ |f y b - f y a| + α * |m y b - m y a| := by
    have hs := (le_abs_self _).trans (hfine y (mem_inter.mp hy).1)
    have ht := mul_le_mul_of_nonneg_left (neg_le_abs (m y b - m y a)) hα
    linarith only [hrough y (mem_inter.mp hy).2, hs, ht, le_abs_self (f y b - f y a)]
  have hUpper : (β - α) * (∑ y ∈ good, m y b) ≤ 2 * d + α * (2 * d) := by
    rw [mul_sum]
    refine (sum_le_sum hPair).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      abs_nonneg _)).trans hSig') (mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans hm') hα)
  have hL := mul_le_mul_of_nonneg_left hGood (show 0 ≤ β - α by linarith)
  have hA : α * (2 * d) ≤ 2 * d :=
    (mul_le_mul_of_nonneg_right (show α ≤ 1 by linarith) (by positivity)).trans_eq (one_mul _)
  linarith only [hL.trans hUpper, hA, hαβ]

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
