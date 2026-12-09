import QuantumAlgorithmResearch.CouplingCPCharacterization.AugmentedSource
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option backward.isDefEq.respectTransparency false
/-! # A derived minimum mass of the original coloured Gibbs law

The comparison is with the full three-symbol product law, including BOTH
occupied colours. The partition sums are proof objects, not execution inputs.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open LocalRecipe QuantumAlgorithmResearch.CouplingWarmStart
open scoped BigOperators Classical

noncomputable def graphProductProbability {n : ℕ} (x : SpinConfig n) : ℝ :=
  ∏ i, localProbability (x i)

theorem localProbability_sum : (∑ j : Fin 3, localProbability j) = 1 := by
  norm_num +decide [Fin.sum_univ_succ, localProbability]
  linarith [fixed_angle_masses.2.2]

theorem localProbability_lower (j : Fin 3) : (1 / 16 : ℝ) ≤ localProbability j := by
  have hs := Real.sqrt_nonneg 2
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hu : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  unfold localProbability
  split_ifs <;> dsimp [occupiedMass, vacantMass] <;> nlinarith

theorem graphProductProbability_pos {n : ℕ} (x : SpinConfig n) : 0 < graphProductProbability x := by
  exact Finset.prod_pos fun i _ => localProbability_pos (x i)

theorem graphProductProbability_lower {n : ℕ} (x : SpinConfig n) :
    (1 / 16 : ℝ) ^ n ≤ graphProductProbability x := by
  calc
    _ = ∏ _ : Fin n, (1 / 16 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => localProbability_lower (x i))

/-- Total probability of all coloured strings is one, before graph legality. -/
theorem graphProductProbability_sum (n : ℕ) :
    (∑ x : SpinConfig n, graphProductProbability x) = 1 := by
  unfold graphProductProbability
  rw [← Fintype.prod_sum]
  simp only [localProbability_sum, Finset.prod_const_one]

theorem graphRawWeight_product {n : ℕ} (x : SpinConfig n) :
    graphRawWeight x = ∏ i, colourSpinWeight (x i) := by
  unfold graphRawWeight hcRawWeight colouredOccupancy spinOccupied colourSpinWeight
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : x i = 2 <;> simp [h]

/-- The actual graph raw weight is the normalized product weight divided by
the same positive vacancy factor at every vertex. -/
theorem graphProductProbability_raw {n : ℕ} (x : SpinConfig n) :
    graphProductProbability x = graphRawWeight x * vacantMass ^ n := by
  rw [graphRawWeight_product]
  have he := ne_of_gt fixed_angle_masses.2.1
  calc
    _ = ∏ i, colourSpinWeight (x i) * vacantMass := by
      apply Finset.prod_congr rfl
      intro i _
      rw [colourSpinWeight_probability, div_mul_cancel₀ _ he]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Restricting the true product probability to legal coloured strings can
only decrease its total mass. No partition-value certificate is assumed. -/
theorem graphPartition_product_le_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphPartition G * vacantMass ^ n ≤ 1 := by
  have hs := Fintype.sum_subtype_add_sum_subtype (colouredLegal G) (@graphProductProbability n)
  have hc : 0 ≤ ∑ x : {x : SpinConfig n // ¬ colouredLegal G x}, graphProductProbability x.val :=
    Finset.sum_nonneg fun x _ => (graphProductProbability_pos x.val).le
  rw [graphProductProbability_sum] at hs
  have he : (∑ x : ColouredConfig G, graphProductProbability x.val) = graphPartition G * vacantMass ^ n := by
    simp only [graphProductProbability_raw, ← Finset.sum_mul, graphPartition]
  rw [he] at hs
  linarith

/-- Uniform minimum mass of the SAME original law on every legal graph
configuration. This uses the two-colour product normalization, not Z≤2^n. -/
theorem graphGibbs_lower {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : ColouredConfig G) : (1 / 16 : ℝ) ^ n ≤ graphGibbs G x := by
  have hp : 0 < graphPartition G * vacantMass ^ n :=
    mul_pos (graphPartition_pos G) (pow_pos fixed_angle_masses.2.1 _)
  have hr : graphGibbs G x = graphProductProbability x.val / (graphPartition G * vacantMass ^ n) := by
    rw [graphProductProbability_raw, graphGibbs]
    exact (mul_div_mul_right _ _ (ne_of_gt (pow_pos fixed_angle_masses.2.1 n))).symm
  rw [hr]
  exact (graphProductProbability_lower x.val).trans
    ((le_div_iff₀ hp).mpr (by nlinarith [graphPartition_product_le_one G, graphProductProbability_pos x.val]))

theorem augmentedGraphGibbs_lower {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : AugmentedConfig G) : (1 / 16 : ℝ) ^ n / n ≤ augmentedGraphGibbs G x :=
  div_le_div_of_nonneg_right (graphGibbs_lower G x.1) (Nat.cast_nonneg n)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
