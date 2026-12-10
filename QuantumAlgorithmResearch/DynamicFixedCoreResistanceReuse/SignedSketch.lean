module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedGraphEnergy
import Mathlib.Tactic.LinearCombination

/-!

# Signed sketch rows from finite random bits
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Decode an unbiased random bit as a real Rademacher sign. -/
noncomputable def realSign (b : Bool) : ℝ := if b then 1 else -1

theorem realSign_neg (b : Bool) : realSign (!b) = -realSign b := by
  cases b <;> simp [realSign]

theorem realSign_sq (b : Bool) : realSign b * realSign b = 1 := by
  cases b <;> simp [realSign]

omit [Fintype E] in
theorem flipBit_twice (e : E) (b : E → Bool) :
    Function.update (Function.update b e (!b e)) e (!(Function.update b e (!b e)) e) = b := by
  funext j
  by_cases hj : j = e
  · subst j
    simp
  · simp [Function.update_of_ne hj]

/-- A random seed is a literal row of independent bits. Changing one seed bit
pairs the two terms in every off-diagonal covariance. -/
def flipSeed (e : E) : (E → Bool) ≃ (E → Bool) where
  toFun b := Function.update b e (!b e)
  invFun b := Function.update b e (!b e)
  left_inv := flipBit_twice e
  right_inv := flipBit_twice e

theorem seed_correlation (i j : E) :
    (∑ b : E → Bool, realSign (b i) * realSign (b j)) =
      if i = j then (Fintype.card (E → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [realSign_sq]
  · rw [ite_eq_right h]
    let f (b : E → Bool) := realSign (b i) * realSign (b j)
    have hNeg (b : E → Bool) : f ((flipSeed i) b) = -f b := by
      have hj : j ≠ i := fun e => h e.symm
      simp [f, flipSeed, Function.update_of_ne hj, realSign_neg]
    have hPair : (∑ b, f b) = ∑ b, -f b :=
      Fintype.sum_equiv (flipSeed i) f (fun b => -f b) fun b => by rw [hNeg, neg_neg]
    rw [sum_neg_distrib] at hPair
    change (∑ b, f b) = 0
    linarith

/-- One row of the projection, before normalization by the number of rows. -/
noncomputable def signedRow (bits : E → Bool) (x : E → ℝ) : ℝ := ∑ e, realSign (bits e) * x e

/-- A uniform row of independent finite bits has exactly the right squared-norm
expectation. The theorem applies to the edge-space image of any endpoint pair. -/
theorem signedRow_secondMoment (x : E → ℝ) :
    (∑ b : E → Bool, signedRow b x ^ 2) =
      (Fintype.card (E → Bool) : ℝ) * (∑ i, x i ^ 2) := by
  have hExpand (b : E → Bool) :
      signedRow b x ^ 2 = ∑ i, ∑ j, (x i * x j) * (realSign (b i) * realSign (b j)) := by
    unfold signedRow
    rw [pow_two, sum_mul]
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  calc
    _ = ∑ b : E → Bool, ∑ i, ∑ j, (x i * x j) * (realSign (b i) * realSign (b j)) :=
      sum_congr rfl fun b _ => hExpand b
    _ = ∑ i, ∑ j, ∑ b : E → Bool, (x i * x j) * (realSign (b i) * realSign (b j)) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp_rw [← mul_sum, seed_correlation]
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      ring

/-- Actual dot product with signed fixed-width input coordinates. The accumulator
uses exact integer arithmetic, reserving wider intermediate words if needed. -/
def signedWordRow {w : ℕ} (bits : E → Bool) (x : E → BitVec w) : ℤ :=
  ∑ e, if bits e then (x e).toInt else -(x e).toInt

omit [DecidableEq E] in
/-- The integer computation realizes the signed row on the decoded input values. -/
theorem signedWordRow_refines {w : ℕ} (bits : E → Bool) (x : E → BitVec w) :
    (signedWordRow bits x : ℝ) = signedRow bits (fun e => ((x e).toInt : ℝ)) := by
  unfold signedWordRow signedRow
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  cases bits i <;> simp [realSign]

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
