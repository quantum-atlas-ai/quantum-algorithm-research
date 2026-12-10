import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphSource
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreWeights
set_option backward.isDefEq.respectTransparency false
/-! # Original coloured Gibbs weights and derived heat-bath stationarity

The partition sum is mathematical normalization, not an execution input.
Only the published Boolean product lemmas are reused. No WARM source or
stationary-law field is imported as the CP graph source's stationary law.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingWarmStart
open LocalRecipe
open scoped BigOperators Classical

noncomputable def colourActivity : ℝ := occupiedMass / (2 * vacantMass)
noncomputable def colourSpinWeight (j : Fin 3) : ℝ := if j = 2 then 1 else colourActivity

noncomputable def graphRawWeight {n : ℕ} (x : SpinConfig n) : ℝ :=
  hcRawWeight colourActivity (colouredOccupancy x)

noncomputable def graphOutsideWeight {n : ℕ} (site : Fin n) (x : SpinConfig n) : ℝ :=
  hcOffVertexWeight colourActivity site (colouredOccupancy x)

theorem colourActivity_pos : 0 < colourActivity :=
  div_pos fixed_angle_masses.1 (mul_pos (by norm_num) fixed_angle_masses.2.1)

theorem colourActivity_eq : colourActivity = (3 - 2 * Real.sqrt 2) / 2 := by
  rw [colourActivity, mul_comm (2 : ℝ) vacantMass, div_mul_eq_div_div, fixed_angle_mass_ratio]

theorem graphRawWeight_pos {n : ℕ} (x : SpinConfig n) : 0 < graphRawWeight x :=
  hcRawWeight_pos _ colourActivity_pos _

theorem graphOutsideWeight_pos {n : ℕ} (site : Fin n) (x : SpinConfig n) : 0 < graphOutsideWeight site x :=
  hcOffVertexWeight_pos _ colourActivity_pos _ _

theorem graphRawWeight_update {n : ℕ} (site : Fin n) (x : SpinConfig n) (j : Fin 3) :
    graphRawWeight (Function.update x site j) = graphOutsideWeight site x * colourSpinWeight j := by
  unfold graphRawWeight
  rw [colouredOccupancy_update, hcRawWeight_update]
  by_cases hj : j = 2 <;> simp [colourSpinWeight, spinOccupied, hj, graphOutsideWeight]

theorem graphRawWeight_factor {n : ℕ} (site : Fin n) (x : SpinConfig n) :
    graphRawWeight x = graphOutsideWeight site x * colourSpinWeight (x site) := by
  simpa only [Function.update_eq_self] using graphRawWeight_update site x (x site)

theorem graphOutsideWeight_eq {n : ℕ} (site : Fin n) (a x : SpinConfig n)
    (ha : sameOutside site a x) : graphOutsideWeight site a = graphOutsideWeight site x := by
  unfold graphOutsideWeight hcOffVertexWeight
  apply Finset.prod_congr rfl
  intro u hu
  rw [show colouredOccupancy a u = colouredOccupancy x u from congrArg spinOccupied (ha u (Finset.mem_erase.mp hu).1)]

theorem colourSpinWeight_probability (j : Fin 3) : colourSpinWeight j = localProbability j / vacantMass := by
  have he := ne_of_gt fixed_angle_masses.2.1
  by_cases hj : j = 2
  · simp [colourSpinWeight, localProbability, hj, he]
  · simp only [colourSpinWeight, localProbability, if_neg hj, colourActivity]
    field_simp

theorem originalGraph_detailed_balance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (a x : ColouredConfig G) :
    originalGraphKernel G site a x * graphRawWeight x.val =
      originalGraphKernel G site x a * graphRawWeight a.val := by
  by_cases ha : sameOutside site a.val x.val
  · have hx := sameOutside_symm site _ _ ha
    by_cases hf : colouredFree G site x.val
    · have hfa := (sameOutside_free_iff G site _ _ ha).mpr hf
      have hw := graphOutsideWeight_eq site _ _ ha
      simp only [originalGraphKernel, if_pos ha, if_pos hx, colourContext, if_pos hf, if_pos hfa]
      have hxi := (x.val site).isLt
      have hai := (a.val site).isLt
      simp only [originalLocalKernel, if_pos hxi, if_pos hai]
      rw [graphRawWeight_factor site x.val, graphRawWeight_factor site a.val, hw,
        colourSpinWeight_probability, colourSpinWeight_probability]
      ring
    · have he := (sameOutside_blocked_iff G site a x hf).mp ha
      subst a
      rfl
  · have hx : ¬ sameOutside site x.val a.val := fun hx => ha (sameOutside_symm site _ _ hx)
    simp [originalGraphKernel, ha, hx]

def graphVacuum {n : ℕ} (G : SimpleGraph (Fin n)) : ColouredConfig G :=
  ⟨fun _ => 2, by simp [colouredLegal, colouredOccupancy, spinOccupied, hcLegal]⟩

noncomputable def graphPartition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ∑ x : ColouredConfig G, graphRawWeight x.val

noncomputable def graphGibbs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : ColouredConfig G) : ℝ := graphRawWeight x.val / graphPartition G

theorem graphPartition_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : 0 < graphPartition G := by
  apply Finset.sum_pos
  · intro x _
    exact graphRawWeight_pos x.val
  · exact ⟨graphVacuum G, Finset.mem_univ _⟩

theorem graphGibbs_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : ColouredConfig G) :
    0 < graphGibbs G x := div_pos (graphRawWeight_pos x.val) (graphPartition_pos G)

theorem graphGibbs_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ x, graphGibbs G x) = 1 := by
  unfold graphGibbs
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (graphPartition_pos G))

theorem graphGibbs_eq_occupation_power {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : ColouredConfig G) :
    graphGibbs G x = ((3 - 2 * Real.sqrt 2) / 2) ^
      (Finset.univ.filter (fun i : Fin n => x.val i ≠ 2)).card / graphPartition G := by
  unfold graphGibbs graphRawWeight hcRawWeight
  simp only [colouredOccupancy, spinOccupied, decide_eq_true_eq]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one, colourActivity_eq]

theorem originalGraph_stationary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (a : ColouredConfig G) :
    (∑ x, originalGraphKernel G site a x * graphGibbs G x) = graphGibbs G a := by
  simp only [graphGibbs, ← mul_div_assoc]
  rw [← Finset.sum_div]
  have h : (∑ x, originalGraphKernel G site a x * graphRawWeight x.val) =
      ∑ x, originalGraphKernel G site x a * graphRawWeight a.val := by
    apply Finset.sum_congr rfl
    intro x _
    exact originalGraph_detailed_balance G site a x
  rw [h, ← Finset.sum_mul, originalGraphKernel_sum]
  simp

theorem localProbability_pos (j : Fin 3) : 0 < localProbability j := by
  unfold localProbability
  split_ifs
  · exact fixed_angle_masses.2.1
  · exact div_pos fixed_angle_masses.1 (by norm_num)

/-- Unchanged outside factors and the common partition sum cancel from the
original normalized law, not from an assumed ratio certificate. -/
theorem graphGibbs_sameOutside_ratio {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (a x : ColouredConfig G) (ha : sameOutside site a.val x.val) :
    graphGibbs G x / graphGibbs G a = localProbability (x.val site) / localProbability (a.val site) := by
  unfold graphGibbs
  rw [div_div_div_cancel_right₀ (ne_of_gt (graphPartition_pos G)),
    graphRawWeight_factor site x.val, graphRawWeight_factor site a.val,
    graphOutsideWeight_eq site a.val x.val ha,
    mul_div_mul_left _ _ (ne_of_gt (graphOutsideWeight_pos site x.val)),
    colourSpinWeight_probability, colourSpinWeight_probability]
  exact div_div_div_cancel_right₀ (ne_of_gt fixed_angle_masses.2.1) _ _

theorem graphGibbs_sameOutside_sqrt_ratio {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (a x : ColouredConfig G) (ha : sameOutside site a.val x.val) :
    Real.sqrt (graphGibbs G x) / Real.sqrt (graphGibbs G a) =
      Real.sqrt (localProbability (x.val site)) / Real.sqrt (localProbability (a.val site)) := by
  rw [← Real.sqrt_div (le_of_lt (graphGibbs_pos G x)), graphGibbs_sameOutside_ratio G site a x ha,
    Real.sqrt_div (le_of_lt (localProbability_pos (x.val site)))]

/-- Normalized original product law, with stationarity proved for this same
classical source. No CP, target or implementation conclusion is an input. -/
noncomputable def originalGraphStationaryLaw {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) : General.StationaryLaw (originalGraphSource G site) where
  prob := graphGibbs G
  positive := graphGibbs_pos G
  normalized := graphGibbs_sum G
  stationary := originalGraph_stationary G site

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
