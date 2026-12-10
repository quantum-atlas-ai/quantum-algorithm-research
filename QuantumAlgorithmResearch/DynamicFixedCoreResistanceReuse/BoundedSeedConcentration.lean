module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteSeedProbability
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!

# Multiplicative tails for bounded finite-seed scores
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

private theorem exp_bounded_chord (t y : ℝ) (hy : 0 ≤ y) (hY : y ≤ 1) :
    Real.exp (t * y) ≤ 1 + (Real.exp t - 1) * y := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hY) hy (sub_add_cancel 1 y)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  convert h using 1 <;> ring

private theorem boundedSeed_mgf (X : Ω → ℝ) (hX : ∀ o, 0 ≤ X o ∧ X o ≤ 1)
    (t : ℝ) (ht : |t| ≤ 1) :
    seedMean (fun o => Real.exp (t * X o)) ≤ Real.exp ((t + t ^ 2) * seedMean X) := by
  have hMean : 0 ≤ seedMean X :=
    div_nonneg (sum_nonneg fun o _ => (hX o).1) (Nat.cast_nonneg _)
  calc
    _ ≤ seedMean (fun o => 1 + (Real.exp t - 1) * X o) :=
      seedMean_mono fun o => exp_bounded_chord t (X o) (hX o).1 (hX o).2
    _ = 1 + (Real.exp t - 1) * seedMean X := by rw [seedMean_add, seedMean_const, seedMean_mul]
    _ ≤ 1 + (t + t ^ 2) * seedMean X := by
      have h := le_abs_self (Real.exp t - 1 - t)
      have he : Real.exp t - 1 ≤ t + t ^ 2 := by
        linarith only [h, Real.abs_exp_sub_one_sub_id_le ht]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he hMean)
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

/-- The sum of the scores produced by the executed row of independent seeds. -/
noncomputable def independentScore (X : Ω → ℝ) {d : ℕ} (o : Fin d → Ω) : ℝ :=
  ∑ i, X (o i)

private theorem independentScore_mgf (X : Ω → ℝ) (hX : ∀ o, 0 ≤ X o ∧ X o ≤ 1)
    (d : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    seedMean (fun seed : Fin d → Ω => Real.exp (t * independentScore X seed)) ≤
      Real.exp ((d : ℝ) * ((t + t ^ 2) * seedMean X)) := by
  have hFactor :
      seedMean (fun seed : Fin d → Ω => Real.exp (t * independentScore X seed)) =
        seedMean (fun o => Real.exp (t * X o)) ^ d := by
    simp only [independentScore, mul_sum, Real.exp_sum]
    rw [seedMean_pi (fun (_ : Fin d) o => Real.exp (t * X o))]
    simp
  rw [hFactor, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) (Nat.cast_nonneg _))
  exact boundedSeed_mgf X hX t ht

/-- A bounded score concentrates around the actual mean of its executed finite
sampler. The rate scales with the number of independent sampled scores and their mean. -/
theorem independentScore_failure (X : Ω → ℝ) (hX : ∀ o, 0 ≤ X o ∧ X o ≤ 1)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    seedChance (fun seed : Fin d → Ω =>
      independentScore X seed < (1 - ε) * (d : ℝ) * seedMean X ∨
      (1 + ε) * (d : ℝ) * seedMean X < independentScore X seed) ≤
      2 * Real.exp (-(d : ℝ) * seedMean X * ε ^ 2 / 4) := by
  let μ := seedMean X
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : |t| ≤ 1 := by rw [abs_of_pos ht]; dsimp [t]; linarith
  have hUpper :
      seedChance (fun seed : Fin d → Ω => (1 + ε) * (d : ℝ) * μ < independentScore X seed) ≤
        Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) := by
    calc
      _ ≤ seedChance (fun seed : Fin d → Ω =>
          t * ((1 + ε) * (d : ℝ) * μ) ≤ t * independentScore X seed) :=
        seedChance_mono fun _ h => mul_le_mul_of_nonneg_left h.le ht.le
      _ ≤ _ := (seedChance_exp_ge _ _).trans ?_
    have hM := independentScore_mgf X hX d t ht₁
    refine (mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    change -(t * ((1 + ε) * (d : ℝ) * μ)) + (d : ℝ) * ((t + t ^ 2) * μ) ≤ _
    dsimp only [t]
    ring_nf
    exact le_rfl
  have hLower :
      seedChance (fun seed : Fin d → Ω => independentScore X seed < (1 - ε) * (d : ℝ) * μ) ≤
        Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) := by
    calc
      _ ≤ seedChance (fun seed : Fin d → Ω =>
          -t * ((1 - ε) * (d : ℝ) * μ) ≤ -t * independentScore X seed) :=
        seedChance_mono fun _ h => mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr ht.le)
      _ ≤ _ := (seedChance_exp_ge _ _).trans ?_
    have hM := independentScore_mgf X hX d (-t) (by rwa [abs_neg])
    refine (mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    change -(-t * ((1 - ε) * (d : ℝ) * μ)) + (d : ℝ) * ((-t + (-t) ^ 2) * μ) ≤ _
    dsimp only [t]
    ring_nf
    exact le_rfl
  exact (seedChance_or _ _).trans ((add_le_add hLower hUpper).trans_eq (by ring))

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
