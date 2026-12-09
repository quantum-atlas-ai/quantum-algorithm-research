module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationGraphKernel

@[expose] public section

/-! # Exact complex kernel of the six-dimensional comparison model

The two strictly positive coherence residuals force both coherence
coordinates to vanish. The positive population edge sum then has its
proved connected Gibbs kernel. The reserved correlation term also kills
that Gibbs vector, so no additional kernel directions are introduced.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n]

theorem fullPosSemidef_quadratic_add_zero {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (z : n → ℂ)
    (hz : star z ⬝ᵥ ((A + B) *ᵥ z) = 0) :
    star z ⬝ᵥ (A *ᵥ z) = 0 ∧ star z ⬝ᵥ (B *ᵥ z) = 0 := by
  rw [Matrix.add_mulVec, dotProduct_add] at hz
  have ha := hA.dotProduct_mulVec_nonneg z
  have hb := hB.dotProduct_mulVec_nonneg z
  constructor
  · apply le_antisymm _ ha
    calc
      _ ≤ star z ⬝ᵥ (A *ᵥ z) + star z ⬝ᵥ (B *ᵥ z) := le_add_of_nonneg_right hb
      _ = 0 := hz
  · apply le_antisymm _ hb
    calc
      _ ≤ star z ⬝ᵥ (A *ᵥ z) + star z ⬝ᵥ (B *ᵥ z) := le_add_of_nonneg_left ha
      _ = 0 := hz

theorem fullPositiveRankOne_projection_zero (a : ℝ) (ha : 0 < a) (v z : n → ℂ)
    (hz : star z ⬝ᵥ (((a : ℂ) • Matrix.vecMulVec v (star v)) *ᵥ z) = 0) :
    star v ⬝ᵥ z = 0 := by
  rw [Matrix.smul_mulVec, dotProduct_smul] at hz
  simp only [smul_eq_mul, fullRankOne_quadratic] at hz
  have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hp := (mul_eq_zero.mp hz).resolve_left hc
  rcases mul_eq_zero.mp hp with h | h
  · simpa only [star_eq_zero] using h
  · exact h

def tfim2PopulationRestrict (z : Fin 6 → ℂ) : Fin 4 → ℂ :=
  ![z 0, z 1, z 2, z 3]

noncomputable def tfim2PopulationGibbs (x y : ℝ) : Fin 6 → ℂ :=
  tfim2PopulationEmbed (tfim2PopulationGibbsFour x y)

theorem tfim2PopulationRestrict_embed (v : Fin 4 → ℂ) :
    tfim2PopulationRestrict (tfim2PopulationEmbed v) = v := by
  funext i
  fin_cases i <;> rfl

theorem tfim2PopulationEmbed_smul (c : ℂ) (v : Fin 4 → ℂ) :
    tfim2PopulationEmbed (c • v) = c • tfim2PopulationEmbed v := by
  funext i
  fin_cases i <;> simp [tfim2PopulationEmbed]

theorem tfim2PopulationEmbed_dot (v : Fin 4 → ℂ) (z : Fin 6 → ℂ) :
    star (tfim2PopulationEmbed v) ⬝ᵥ z = star v ⬝ᵥ tfim2PopulationRestrict z := by
  simp [tfim2PopulationEmbed, tfim2PopulationRestrict, dotProduct, Fin.sum_univ_succ]

theorem tfim2PopulationGibbs_ne_zero (x y : ℝ) : tfim2PopulationGibbs x y ≠ 0 := by
  intro hz
  have he := congrFun hz 0
  change (Real.exp (-tfim2PopulationEnergy x y 0 / 2) : ℂ) = 0 at he
  exact (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))) he

/-- Strict residual weights remove both coherence directions from any
zero-energy vector; the connected population graph determines the rest. -/
theorem tfim2PopulationModel_kernel_subset (x y u t S : ℝ) (hS : 0 < S)
    (z : Fin 6 → ℂ) (hz : tfim2PopulationModel x y u t S *ᵥ z = 0) :
    ∃ c : ℂ, z = c • tfim2PopulationGibbs x y := by
  let P := (tfim2PopulationPlusWeight x t S : ℂ) •
    Matrix.vecMulVec tfim2PopulationPlus (star tfim2PopulationPlus)
  let M := (tfim2PopulationMinusWeight x u t S : ℂ) •
    Matrix.vecMulVec tfim2PopulationMinus (star tfim2PopulationMinus)
  have hP : P.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star _).smul
    (Complex.zero_le_real.mpr (tfim2PopulationPlusWeight_pos x t S hS).le)
  have hM : M.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star _).smul
    (Complex.zero_le_real.mpr (tfim2PopulationMinusWeight_pos x u t S hS).le)
  have hR := tfim2PopulationRest_posSemidef x y
  have hC := tfim2PopulationCorrelation_posSemidef x u t
  have hq : star z ⬝ᵥ
      (((tfim2PopulationRest x y + P) + M + tfim2PopulationCorrelation x u t) *ᵥ z) = 0 := by
    change star z ⬝ᵥ (tfim2PopulationModel x y u t S *ᵥ z) = 0
    rw [hz, dotProduct_zero]
  have h₁ := fullPosSemidef_quadratic_add_zero ((hR.add hP).add hM) hC z hq
  have h₂ := fullPosSemidef_quadratic_add_zero (hR.add hP) hM z h₁.1
  have h₃ := fullPosSemidef_quadratic_add_zero hR hP z h₂.1
  have hp := fullPositiveRankOne_projection_zero _
    (tfim2PopulationPlusWeight_pos x t S hS) _ z h₃.2
  have hm := fullPositiveRankOne_projection_zero _
    (tfim2PopulationMinusWeight_pos x u t S hS) _ z h₂.2
  have hp' : z 4 + z 5 = 0 := by
    simpa [tfim2PopulationPlus, dotProduct, Fin.sum_univ_succ] using hp
  have hm' : z 4 - z 5 = 0 := by
    simpa [tfim2PopulationMinus, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg] using hm
  have hz4 : z 4 = 0 := by
    linear_combination (1 / 2 : ℂ) * hp' + (1 / 2 : ℂ) * hm'
  have hz5 : z 5 = 0 := by
    linear_combination (1 / 2 : ℂ) * hp' - (1 / 2 : ℂ) * hm'
  have hedges : ∀ e : Fin 5,
      star (tfim2PopulationEmbed (tfim2PopulationEdgeVector x y e)) ⬝ᵥ z = 0 :=
    fullWeightedRankOne_projection_zero _ _ (tfim2PopulationEdgeWeight_pos x y) z h₃.1
  have hpop : ∀ e : Fin 5,
      star (tfim2PopulationEdgeVector x y e) ⬝ᵥ tfim2PopulationRestrict z = 0 := by
    intro e
    rw [← tfim2PopulationEmbed_dot]
    exact hedges e
  obtain ⟨c, hc⟩ := tfim2Population_edges_determine_gibbs x y (tfim2PopulationRestrict z) hpop
  have he : z = tfim2PopulationEmbed (tfim2PopulationRestrict z) := by
    funext i
    fin_cases i <;> simp [tfim2PopulationEmbed, tfim2PopulationRestrict, hz4, hz5]
  refine ⟨c, ?_⟩
  rw [he, hc, tfim2PopulationEmbed_smul]
  rfl

theorem tfim2PopulationModel_gibbs (x y u t S : ℝ) :
    tfim2PopulationModel x y u t S *ᵥ tfim2PopulationGibbs x y = 0 := by
  have hR : tfim2PopulationRest x y *ᵥ tfim2PopulationGibbs x y = 0 := by
    apply fullWeightedRankOne_mulVec_zero
    intro e
    rw [tfim2PopulationEmbed_dot]
    change star (tfim2PopulationEdgeVector x y e) ⬝ᵥ
      tfim2PopulationRestrict (tfim2PopulationEmbed (tfim2PopulationGibbsFour x y)) = 0
    rw [tfim2PopulationRestrict_embed]
    exact tfim2PopulationEdge_gibbs x y e
  have hp : star tfim2PopulationPlus ⬝ᵥ tfim2PopulationGibbs x y = 0 := by
    simp [tfim2PopulationPlus, tfim2PopulationGibbs, tfim2PopulationEmbed,
      dotProduct, Fin.sum_univ_succ]
  have hm : star tfim2PopulationMinus ⬝ᵥ tfim2PopulationGibbs x y = 0 := by
    simp [tfim2PopulationMinus, tfim2PopulationGibbs, tfim2PopulationEmbed,
      dotProduct, Fin.sum_univ_succ]
  have hA : star (tfim2PopulationA x t) ⬝ᵥ tfim2PopulationGibbs x y = 0 := by
    simp [tfim2PopulationA, tfim2PopulationW, tfim2PopulationGibbs,
      tfim2PopulationEmbed, tfim2PopulationGibbsFour, tfim2PopulationEnergy,
      dotProduct, Fin.sum_univ_succ, neg_div, -Complex.ofReal_exp]
    ring
  have hB : star (tfim2PopulationB u) ⬝ᵥ tfim2PopulationGibbs x y = 0 := by
    simp [tfim2PopulationB, tfim2PopulationPlus, tfim2PopulationGibbs,
      tfim2PopulationEmbed, dotProduct, Fin.sum_univ_succ]
  have hAB : star (tfim2PopulationA x t + tfim2PopulationB u) ⬝ᵥ
      tfim2PopulationGibbs x y = 0 := by
    rw [star_add, add_dotProduct, hA, hB, add_zero]
  unfold tfim2PopulationModel tfim2PopulationCorrelation
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, fullRankOne_mulVec,
    hR, hp, hm, hA, hB, hAB, zero_smul, smul_zero, add_zero]

/-- The six-dimensional model has exactly the Gibbs line as its complex
kernel. No division by `t`, `u`, or a reserved edge weight is used. -/
theorem tfim2PopulationModel_kernel (x y u t S : ℝ) (hS : 0 < S) (z : Fin 6 → ℂ) :
    tfim2PopulationModel x y u t S *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • tfim2PopulationGibbs x y := by
  constructor
  · exact tfim2PopulationModel_kernel_subset x y u t S hS z
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, tfim2PopulationModel_gibbs, smul_zero]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
