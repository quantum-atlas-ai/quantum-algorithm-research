module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationModel

@[expose] public section

/-! # Exact Gibbs kernel after deleting the reserved population edge

Strictly positive edge weights turn a zero quadratic form into vanishing
edge projections. The three retained edges `01,12,23` then determine every
population coefficient from one Gibbs amplitude. All vectors are complex.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {n ι : Type*} [Fintype n] [Fintype ι]

theorem fullRankOne_mulVec (v z : n → ℂ) :
    Matrix.vecMulVec v (star v) *ᵥ z = (star v ⬝ᵥ z) • v := by
  rw [Matrix.vecMulVec_mulVec]
  exact IsCentralScalar.op_smul_eq_smul _ _

theorem fullRankOne_quadratic (v z : n → ℂ) :
    star z ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ z) =
      star (star v ⬝ᵥ z) * (star v ⬝ᵥ z) := by
  rw [fullRankOne_mulVec, dotProduct_smul]
  have hs : star z ⬝ᵥ v = star (star v ⬝ᵥ z) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
  rw [hs]
  simp only [smul_eq_mul]
  ring

theorem fullStar_mul_normSq (a : ℂ) : star a * a = (Complex.normSq a : ℂ) := by
  calc
    _ = a * star a := mul_comm _ _
    _ = _ := Complex.mul_conj a

/-- Exact complex quadratic form of a real weighted rank-one sum. -/
theorem fullWeightedRankOne_quadratic (w : ι → ℝ) (v : ι → n → ℂ) (z : n → ℂ) :
    star z ⬝ᵥ ((∑ e, (w e : ℂ) • Matrix.vecMulVec (v e) (star (v e))) *ᵥ z) =
      ∑ e, ((w e * Complex.normSq (star (v e) ⬝ᵥ z) : ℝ) : ℂ) := by
  simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, fullRankOne_quadratic, fullStar_mul_normSq,
    Complex.ofReal_mul]

theorem fullWeightedRankOne_projection_zero (w : ι → ℝ) (v : ι → n → ℂ)
    (hw : ∀ e, 0 < w e) (z : n → ℂ)
    (hz : star z ⬝ᵥ
      ((∑ e, (w e : ℂ) • Matrix.vecMulVec (v e) (star (v e))) *ᵥ z) = 0) :
    ∀ e, star (v e) ⬝ᵥ z = 0 := by
  rw [fullWeightedRankOne_quadratic] at hz
  have hr : ∑ e, w e * Complex.normSq (star (v e) ⬝ᵥ z) = 0 := by
    exact_mod_cast hz
  intro e
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (hw a).le (Complex.normSq_nonneg _)).mp hr e (Finset.mem_univ e)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt (hw e)))

theorem fullWeightedRankOne_mulVec_zero (w : ι → ℝ) (v : ι → n → ℂ)
    (z : n → ℂ) (hz : ∀ e, star (v e) ⬝ᵥ z = 0) :
    (∑ e, (w e : ℂ) • Matrix.vecMulVec (v e) (star (v e))) *ᵥ z = 0 := by
  simp [Matrix.sum_mulVec, Matrix.smul_mulVec, fullRankOne_mulVec, hz]

private theorem population_exp_mul (a b : ℝ) :
    (Real.exp a : ℂ) * (Real.exp b : ℂ) = (Real.exp (a + b) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]

theorem tfim2PopulationEdge_projection (x y : ℝ) (e : Fin 5) (z : Fin 4 → ℂ) :
    star (tfim2PopulationEdgeVector x y e) ⬝ᵥ z =
      (Real.exp (-tfim2PopulationEdgeGap x y e / 4) : ℂ) * z (tfim2PopulationRestEdge e).1 -
      (Real.exp (tfim2PopulationEdgeGap x y e / 4) : ℂ) * z (tfim2PopulationRestEdge e).2 := by
  fin_cases e <;>
    simp [tfim2PopulationEdgeVector, tfim2PopulationRestEdge, dotProduct,
      Fin.sum_univ_four, -Complex.ofReal_exp] <;> ring

theorem fullThermalEdge_balance (a b : ℝ) (z w : ℂ)
    (hz : (Real.exp (-(b - a) / 4) : ℂ) * z -
      (Real.exp ((b - a) / 4) : ℂ) * w = 0) :
    (Real.exp (a / 2) : ℂ) * z = (Real.exp (b / 2) : ℂ) * w := by
  have he₁ : (Real.exp ((a + b) / 4) : ℂ) *
      (Real.exp (-(b - a) / 4) : ℂ) = (Real.exp (a / 2) : ℂ) := by
    rw [population_exp_mul]
    congr 2
    ring
  have he₂ : (Real.exp ((a + b) / 4) : ℂ) *
      (Real.exp ((b - a) / 4) : ℂ) = (Real.exp (b / 2) : ℂ) := by
    rw [population_exp_mul]
    congr 2
    ring
  have he := congrArg (fun v : ℂ => (Real.exp ((a + b) / 4) : ℂ) * v) hz
  simp only [mul_sub, ← mul_assoc, he₁, he₂, mul_zero] at he
  exact sub_eq_zero.mp he

theorem fullThermal_balance_solve (a : ℝ) (z c : ℂ)
    (hz : (Real.exp (a / 2) : ℂ) * z = c) :
    z = c * (Real.exp (-a / 2) : ℂ) := by
  have he : (Real.exp (a / 2) : ℂ) * (Real.exp (-a / 2) : ℂ) = 1 := by
    rw [population_exp_mul]
    simp [neg_div]
  calc
    z = z * ((Real.exp (a / 2) : ℂ) * (Real.exp (-a / 2) : ℂ)) := by rw [he, mul_one]
    _ = ((Real.exp (a / 2) : ℂ) * z) * (Real.exp (-a / 2) : ℂ) := by ring
    _ = _ := by rw [hz]

noncomputable def tfim2PopulationGibbsFour (x y : ℝ) : Fin 4 → ℂ :=
  fun i => (Real.exp (-tfim2PopulationEnergy x y i / 2) : ℂ)

noncomputable def tfim2PopulationRestFour (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ e : Fin 5, (tfim2PopulationEdgeWeight x y e : ℂ) •
    Matrix.vecMulVec (tfim2PopulationEdgeVector x y e) (star (tfim2PopulationEdgeVector x y e))

/-- The deleted-edge graph stays connected: the explicit path `01,12,23`
already forces the Gibbs ratio at every one of the four levels. -/
theorem tfim2Population_edges_determine_gibbs (x y : ℝ) (z : Fin 4 → ℂ)
    (hz : ∀ e, star (tfim2PopulationEdgeVector x y e) ⬝ᵥ z = 0) :
    ∃ c : ℂ, z = c • tfim2PopulationGibbsFour x y := by
  have h01 := fullThermalEdge_balance
    (tfim2PopulationEnergy x y 0) (tfim2PopulationEnergy x y 1) (z 0) (z 1)
      (by simpa [tfim2PopulationEdge_projection, tfim2PopulationEdgeGap,
        tfim2PopulationRestEdge] using hz 0)
  have h12 := fullThermalEdge_balance
    (tfim2PopulationEnergy x y 1) (tfim2PopulationEnergy x y 2) (z 1) (z 2)
      (by simpa [tfim2PopulationEdge_projection, tfim2PopulationEdgeGap,
        tfim2PopulationRestEdge] using hz 2)
  have h23 := fullThermalEdge_balance
    (tfim2PopulationEnergy x y 2) (tfim2PopulationEnergy x y 3) (z 2) (z 3)
      (by simpa [tfim2PopulationEdge_projection, tfim2PopulationEdgeGap,
        tfim2PopulationRestEdge] using hz 4)
  let c := (Real.exp (tfim2PopulationEnergy x y 0 / 2) : ℂ) * z 0
  have hr : ∀ i, (Real.exp (tfim2PopulationEnergy x y i / 2) : ℂ) * z i = c := by
    intro i
    fin_cases i
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact ((h01.trans h12).trans h23).symm
  refine ⟨c, ?_⟩
  funext i
  exact fullThermal_balance_solve _ _ _ (hr i)

theorem tfim2PopulationEdge_gibbs (x y : ℝ) (e : Fin 5) :
    star (tfim2PopulationEdgeVector x y e) ⬝ᵥ tfim2PopulationGibbsFour x y = 0 := by
  rw [tfim2PopulationEdge_projection]
  simp only [tfim2PopulationGibbsFour, population_exp_mul]
  apply sub_eq_zero.mpr
  congr 2
  unfold tfim2PopulationEdgeGap
  ring

theorem tfim2PopulationRestFour_gibbs (x y : ℝ) :
    tfim2PopulationRestFour x y *ᵥ tfim2PopulationGibbsFour x y = 0 :=
  fullWeightedRankOne_mulVec_zero _ _ _ (tfim2PopulationEdge_gibbs x y)

/-- Exact kernel of the positive population edge sum after removing `03`. -/
theorem tfim2PopulationRestFour_kernel (x y : ℝ) (z : Fin 4 → ℂ) :
    tfim2PopulationRestFour x y *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • tfim2PopulationGibbsFour x y := by
  constructor
  · intro hz
    apply tfim2Population_edges_determine_gibbs x y z
    apply fullWeightedRankOne_projection_zero _ _ (tfim2PopulationEdgeWeight_pos x y) z
    change star z ⬝ᵥ (tfim2PopulationRestFour x y *ᵥ z) = 0
    rw [hz, dotProduct_zero]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, tfim2PopulationRestFour_gibbs, smul_zero]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
