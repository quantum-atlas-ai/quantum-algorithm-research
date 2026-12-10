import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphDisagreement
import QuantumAlgorithmResearch.CouplingCPCharacterization.AugmentedSource
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreNeighbors
set_option backward.isDefEq.respectTransparency false
/-! # Hamming drift of the same original augmented trine coupling

This is a classical expectation over the actual C array. It is not a quantum
convergence theorem, and does not replace C by a shared-Bernoulli grand update.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open LocalRecipe
open scoped BigOperators Classical

noncomputable def fixedAngleMargin (Δ : ℕ) : ℝ := 1 - 3 * occupiedMass / 4 - (Δ : ℝ) * occupiedMass

/-- The output label shared by both classical copies chooses the same actual
site. Old input labels are ignored by this prescribed source. -/
theorem augmentedGraphCoupling_expectation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : AugmentedConfig G) (F : ColouredConfig G → ColouredConfig G → ℝ) :
    (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G, augmentedGraphCoupling G a b x y * F a.1 b.1) =
      (∑ site : Fin n, ∑ a : ColouredConfig G, ∑ b : ColouredConfig G,
        originalGraphCoupling G site a b x.1 y.1 * F a b) / n := by
  simp only [Fintype.sum_prod_type, augmentedGraphCoupling, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

/-- Uniformly choosing the original site gives the literal Hamming drift.
Only actual graph degree and n>0 are hypotheses; no drift/influence certificate
or pre-proved coalescence is supplied. -/
theorem original_augmented_hamming_contraction {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ u, G.degree u ≤ Δ) (hn : 0 < n) (x y : AugmentedConfig G) :
    (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
      augmentedGraphCoupling G a b x y * spinDistance a.1.val b.1.val) ≤
      (1 - fixedAngleMargin Δ / n) * spinDistance x.1.val y.1.val := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb := fixed_angle_masses.1.le
  rw [augmentedGraphCoupling_expectation G x y (fun a b => spinDistance a.val b.val)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun site _ =>
    originalGraphCoupling_distance_le G site x.1 y.1)
  have hf := colourContext_free_disagreement_sum_le G Δ hdeg x.1.val y.1.val
  have hsum : (∑ site : Fin n,
      (spinDistance x.1.val y.1.val - spinDisagreement (x.1.val site) (y.1.val site) +
        (3 * occupiedMass / 4) * spinDisagreement (x.1.val site) (y.1.val site) +
        occupiedMass * (if contextFree (colourContext G site x.1.val) = contextFree (colourContext G site y.1.val)
          then 0 else 1))) =
      ((n : ℝ) - 1 + 3 * occupiedMass / 4) * spinDistance x.1.val y.1.val +
        occupiedMass * (∑ site : Fin n,
          if contextFree (colourContext G site x.1.val) = contextFree (colourContext G site y.1.val) then 0 else 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold spinDistance
    ring
  rw [hsum] at hs
  have hcharged := mul_le_mul_of_nonneg_left hf hb
  calc
    _ ≤ (((n : ℝ) - 1 + 3 * occupiedMass / 4) * spinDistance x.1.val y.1.val +
          occupiedMass * ((Δ : ℝ) * spinDistance x.1.val y.1.val)) / n :=
      div_le_div_of_nonneg_right (hs.trans (add_le_add le_rfl hcharged)) hnR.le
    _ = _ := by
      unfold fixedAngleMargin
      field_simp
      ring

theorem fixedAngleMargin_six : fixedAngleMargin 6 = (27 * Real.sqrt 2 - 38) / 16 := by
  unfold fixedAngleMargin occupiedMass
  norm_num
  ring

/-- The exact source-specific degree-six margin, with a rational square
certificate for sqrt(2)>305/216 (2*216^2-305^2=287). -/
theorem fixedAngleMargin_gt {Δ : ℕ} (hΔ : Δ ≤ 6) : (1 / 128 : ℝ) < fixedAngleMargin Δ := by
  have hs0 := Real.sqrt_nonneg 2
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : (305 / 216 : ℝ) < Real.sqrt 2 := by nlinarith
  have h6 : (1 / 128 : ℝ) < fixedAngleMargin 6 := by rw [fixedAngleMargin_six]; linarith
  have hbound : (Δ : ℝ) * occupiedMass ≤ 6 * occupiedMass :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ) fixed_angle_masses.1.le
  unfold fixedAngleMargin at *
  linarith

theorem fixedAngleMargin_le_one (Δ : ℕ) : fixedAngleMargin Δ ≤ 1 := by
  have hb := fixed_angle_masses.1.le
  have hd : 0 ≤ (Δ : ℝ) * occupiedMass := mul_nonneg (Nat.cast_nonneg _) hb
  unfold fixedAngleMargin
  linarith

theorem fixedAngleRate_bounds {n Δ : ℕ} (hn : 0 < n) (hΔ : Δ ≤ 6) :
    0 ≤ 1 - fixedAngleMargin Δ / (n : ℝ) ∧ 1 - fixedAngleMargin Δ / (n : ℝ) < 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < fixedAngleMargin Δ := lt_trans (by norm_num) (fixedAngleMargin_gt hΔ)
  constructor
  · have hcn : fixedAngleMargin Δ ≤ (n : ℝ) := (fixedAngleMargin_le_one Δ).trans hn1
    have hd := (div_le_one hnR).mpr hcn
    linarith
  · have hd := div_pos hc hnR
    linarith

/-- A direct n-uniform ceiling for the same original degree-six source. It is
only a one-step expectation statement, not an asserted quantum mixing bound. -/
theorem original_augmented_hamming_degree_six {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (x y : AugmentedConfig G) :
    (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
      augmentedGraphCoupling G a b x y * spinDistance a.1.val b.1.val) ≤
      (1 - 1 / (128 * (n : ℝ))) * spinDistance x.1.val y.1.val := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc := fixedAngleMargin_gt (by decide : 6 ≤ 6)
  have hd := div_le_div_of_nonneg_right hc.le hnR.le
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1) (spinDistance_nonneg x.1.val y.1.val)
  refine (original_augmented_hamming_contraction G 6 hdeg hn x y).trans ?_
  simpa only [div_mul_eq_div_div] using hm

/-- Actual complete duplicate-free adjacency rows imply the graph degree
bound. These are exactly the list premises consumed by the emitted site words. -/
theorem graph_degree_bound_of_rows {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (rows : Fin n → List (Fin n)) (hrows : ∀ site, (rows site).Nodup)
    (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u) (hdegree : ∀ site, (rows site).length ≤ Δ) :
    ∀ site, G.degree site ≤ Δ := by
  intro site
  rw [← CouplingWarmStart.hcNeighborList_length_eq_degree G site (rows site) (hmem site) (hrows site)]
  exact hdegree site

/-- Hamming ignores old labels, but if graph states agree the actual augmented
copies coalesce in ONE step, since both classical outputs share the new label. -/
theorem augmentedGraphCoupling_same_graph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a b x y : AugmentedConfig G) (hxy : x.1 = y.1) :
    augmentedGraphCoupling G a b x y = if a = b then augmentedGraphKernel G a x else 0 := by
  have h : augmentedGraphCoupling G a b x y = augmentedGraphCoupling G a b x x := by
    unfold augmentedGraphCoupling
    rw [hxy]
  rw [h]
  exact (augmentedGraphSource G hn).absorbing a b x

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
