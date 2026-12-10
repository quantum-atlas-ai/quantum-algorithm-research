module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteTicketSampling
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteSeedProbability
import Mathlib.Data.List.OfFn

/-!

# Failure of a bounded finite-word rejection draw
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

theorem boundedDraw_none_iff {b : ℕ} (bound : ℕ) (tape : List (BitVec b)) :
    (boundedDraw bound tape).1 = none ↔ ∀ word ∈ tape, bound ≤ word.toNat := by
  induction tape with
  | nil => simp [boundedDraw]
  | cons word words ih =>
    by_cases h : word.toNat < bound
    · constructor
      · simp [boundedDraw, h]
      · intro hn
        exact (not_le_of_gt h (hn word (List.mem_cons_self ..))).elim
    · simpa [boundedDraw, h, le_of_not_gt h] using ih

/-- Exactly the final `2^b - bound` words are rejected by the unsigned test. -/
theorem rejectedWord_chance {b : ℕ} (bound : ℕ) (hb : bound ≤ 2 ^ b) :
    seedChance (fun w : Fin (2 ^ b) => bound ≤ w.val) =
      (((2 ^ b : ℕ) - bound : ℕ) : ℝ) / (2 ^ b : ℝ) := by
  classical
  let N : ℕ := 2 ^ b
  let S := (univ : Finset (Fin N)).filter fun word => bound ≤ word.val
  let e : S ≃ Fin (N - bound) := {
    toFun := fun i => ⟨i.val.val - bound, by
      have h := (mem_filter.mp i.property).2
      have hi := i.val.isLt
      dsimp only [N] at *
      omega⟩
    invFun := fun i => ⟨⟨bound + i.val, by
      have hi := i.isLt
      dsimp only [N] at *
      omega⟩, mem_filter.mpr ⟨mem_univ _, by change bound ≤ bound + i.val; omega⟩⟩
    left_inv := fun i => by
      have h := (mem_filter.mp i.property).2
      apply Subtype.ext
      apply Fin.ext
      change bound + (i.val.val - bound) = i.val.val
      omega
    right_inv := fun i => by
      apply Fin.ext
      change bound + i.val - bound = i.val
      omega }
  have hCard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fin] at hCard
  calc
    _ = (∑ i ∈ S, (1 : ℝ)) / (N : ℝ) := by
      simp only [seedChance, seedMean, Fintype.card_fin, S, sum_filter]
      apply congrArg (fun a : ℝ => a / (N : ℝ))
      refine sum_congr rfl fun i _ => ?_
      by_cases h : bound ≤ i.val <;> simp [h]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_one, hCard]
      simp only [N, Nat.cast_pow, Nat.cast_ofNat]

/-- The failure probability of the actual bounded draw is the rejection fraction
raised to the number of available random words. The trace never consumes more words. -/
theorem boundedDraw_failure {b : ℕ} (bound : ℕ) (hb : bound ≤ 2 ^ b) (d : ℕ) :
    seedChance (fun seed : Fin d → Fin (2 ^ b) =>
      (boundedDraw bound (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))).1 = none) =
      ((((2 ^ b : ℕ) - bound : ℕ) : ℝ) / (2 ^ b : ℝ)) ^ d := by
  classical
  let word (i : Fin (2 ^ b)) := (BitVec.equivFin (m := b)).symm i
  let score (i : Fin (2 ^ b)) := if bound ≤ i.val then (1 : ℝ) else 0
  have h (seed : Fin d → Fin (2 ^ b)) :
      @ite ℝ ((boundedDraw bound (List.ofFn fun i => word (seed i))).1 = none)
        (Classical.propDecidable _) 1 0 =
        ∏ i, score (seed i) := by
    have heq : (boundedDraw bound (List.ofFn fun i => word (seed i))).1 = none ↔
        ∀ i, bound ≤ (seed i).val := by
      rw [boundedDraw_none_iff, List.forall_mem_ofFn_iff]
      rfl
    by_cases he : ∀ i, bound ≤ (seed i).val
    · simp [heq.mpr he, he, score]
    · obtain ⟨i, hi⟩ := not_forall.mp he
      rw [ite_eq_right fun hn => he (heq.mp hn)]
      exact (prod_eq_zero (mem_univ i) (by simp [score, hi])).symm
  unfold seedChance
  have hMean :
      seedMean (fun seed : Fin d → Fin (2 ^ b) =>
        @ite ℝ ((boundedDraw bound (List.ofFn fun i => word (seed i))).1 = none)
          (Classical.propDecidable _) 1 0) =
        seedMean (fun seed : Fin d → Fin (2 ^ b) => ∏ i, score (seed i)) :=
    congrArg seedMean (funext h)
  change seedMean (fun seed : Fin d → Fin (2 ^ b) =>
    @ite ℝ ((boundedDraw bound (List.ofFn fun i => word (seed i))).1 = none)
      (Classical.propDecidable _) 1 0) = _
  rw [hMean]
  rw [seedMean_pi (fun (_ : Fin d) word => score word)]
  have he : seedMean score = seedChance (fun w : Fin (2 ^ b) => bound ≤ w.val) := by
    unfold seedChance
    apply congrArg seedMean
    funext word
    by_cases hc : bound ≤ word.val <;> simp [score, hc]
  rw [he, rejectedWord_chance bound hb]
  simp [div_pow]

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
