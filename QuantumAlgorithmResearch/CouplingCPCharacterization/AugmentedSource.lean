import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphWeights
set_option backward.isDefEq.respectTransparency false
/-! # The original graph source with its uniformly refreshed site label

The classical output label selects the heat bath and is shared by both copies.
In the reversed quantum lift this is the existing input label, not a fresh
random site. The array and stationary law are defined before any circuit.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical

abbrev AugmentedConfig {n : ℕ} (G : SimpleGraph (Fin n)) := ColouredConfig G × Fin n

noncomputable def augmentedGraphKernel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a x : AugmentedConfig G) : ℝ := originalGraphKernel G a.2 a.1 x.1 / n

noncomputable def augmentedGraphCoupling {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b x y : AugmentedConfig G) : ℝ :=
  if a.2 = b.2 then originalGraphCoupling G a.2 a.1 b.1 x.1 y.1 / n else 0

noncomputable def augmentedGraphGibbs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : AugmentedConfig G) : ℝ := graphGibbs G x.1 / n

/-- The independently prescribed original tagged coupling, on all legal graph
configurations and all genuine site labels. -/
noncomputable def augmentedGraphSource {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : General.CouplingSource (AugmentedConfig G) where
  kernel := augmentedGraphKernel G
  coupling := augmentedGraphCoupling G
  nonneg := by
    intro a b x y
    unfold augmentedGraphCoupling
    split_ifs
    · exact div_nonneg ((originalGraphSource G a.2).nonneg _ _ _ _) (Nat.cast_nonneg _)
    · exact le_rfl
  stochastic := by
    intro x
    simp only [Fintype.sum_prod_type, augmentedGraphKernel]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div, originalGraphKernel_sum]
    simp [ne_of_gt hn]
  marginal_left := by
    intro a x y
    simp only [Fintype.sum_prod_type, augmentedGraphCoupling]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_div, originalGraphCoupling_left]
    rfl
  marginal_right := by
    intro b x y
    have hs (a : AugmentedConfig G) :
        augmentedGraphCoupling G a b x y = augmentedGraphCoupling G b a y x := by
      by_cases h : a.2 = b.2
      · simp only [augmentedGraphCoupling, if_pos h, if_pos h.symm]
        rw [← h, originalGraphCoupling_symmetric]
      · simp [augmentedGraphCoupling, h, Ne.symm h]
    simp_rw [hs]
    simp only [Fintype.sum_prod_type, augmentedGraphCoupling]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_div, originalGraphCoupling_left]
    rfl
  absorbing := by
    intro a b x
    by_cases h : a.2 = b.2
    · simp only [augmentedGraphCoupling, if_pos h, originalGraphCoupling_absorbing,
        augmentedGraphKernel]
      by_cases hab : a.1 = b.1
      · have he : a = b := Prod.ext hab h
        simp [he]
      · have he : a ≠ b := fun he => hab (congrArg Prod.fst he)
        simp [hab, he]
    · have he : a ≠ b := fun he => h (congrArg Prod.snd he)
      simp [augmentedGraphCoupling, h, he]
  symmetric := by
    intro a b x y
    by_cases h : a.2 = b.2
    · simp only [augmentedGraphCoupling, if_pos h, if_pos h.symm]
      rw [← h, originalGraphCoupling_symmetric]
    · simp [augmentedGraphCoupling, h, Ne.symm h]

/-- The normalization and stationarity of π(graph)/n follow from the actual
legal graph partition and the same per-site kernels. -/
noncomputable def augmentedGraphStationaryLaw {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : General.StationaryLaw (augmentedGraphSource G hn) where
  prob := augmentedGraphGibbs G
  positive := fun x => div_pos (graphGibbs_pos G x.1) (by exact_mod_cast hn)
  normalized := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
    simp only [Fintype.sum_prod_type, augmentedGraphGibbs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [mul_div_cancel₀ _ hn']
    exact graphGibbs_sum G
  stationary := by
    intro a
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
    change (∑ x, augmentedGraphKernel G a x * augmentedGraphGibbs G x) = augmentedGraphGibbs G a
    simp only [Fintype.sum_prod_type, augmentedGraphKernel, augmentedGraphGibbs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hterm (x : ColouredConfig G) :
        (n : ℝ) * (originalGraphKernel G a.2 a.1 x / n * (graphGibbs G x / n)) =
          originalGraphKernel G a.2 a.1 x * graphGibbs G x / n := by field_simp
    simp_rw [hterm]
    rw [← Finset.sum_div, originalGraph_stationary]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
