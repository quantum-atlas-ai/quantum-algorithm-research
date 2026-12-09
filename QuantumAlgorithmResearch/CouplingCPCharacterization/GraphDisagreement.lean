import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphSource
import QuantumAlgorithmResearch.CouplingCPCharacterization.SpinDistance
set_option backward.isDefEq.respectTransparency false
/-! # Exact distance drift of one ORIGINAL graph site coupling

All sums range over the original legal configuration space. Classical outputs
are summed at fixed input contexts, as in the original coupling convention.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open LocalRecipe
open scoped BigOperators Classical

/-- Transport arbitrary local output observables through the actual free or
blocked legal graph fibres. No replacement is assumed legal in a blocked fibre. -/
theorem originalGraphCoupling_local_expectation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x y : ColouredConfig G) (F : Fin 3 → Fin 3 → ℝ) :
    (∑ a : ColouredConfig G, ∑ b : ColouredConfig G,
      originalGraphCoupling G site a b x y * F (a.val site) (b.val site)) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        originalLocalCoupling j k (colourContext G site x.val) (colourContext G site y.val) * F j k := by
  have hform : (∑ a : ColouredConfig G, ∑ b : ColouredConfig G,
      originalGraphCoupling G site a b x y * F (a.val site) (b.val site)) =
      ∑ a : ColouredConfig G, if sameOutside site a.val x.val then
        ∑ b : ColouredConfig G, if sameOutside site b.val y.val then
          originalLocalCoupling (a.val site) (b.val site) (colourContext G site x.val)
            (colourContext G site y.val) * F (a.val site) (b.val site) else 0 else 0 := by
    simp only [originalGraphCoupling, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hform]
  by_cases hx : colouredFree G site x.val
  · rw [sum_sameOutside_free G site x hx]
    by_cases hy : colouredFree G site y.val
    · simp_rw [sum_sameOutside_free G site y hy]
      simp only [colouredReplace, dif_pos hx, dif_pos hy, Function.update_self]
    · simp_rw [sum_sameOutside_blocked G site y hy]
      have hyv := colouredLegal_blocked_value G site y.val y.property hy
      simp only [colouredReplace, dif_pos hx, Function.update_self, hyv, colourContext, if_neg hy]
      simp_rw [originalLocalCoupling_sum_blocked_right]
  · rw [sum_sameOutside_blocked G site x hx]
    have hxv := colouredLegal_blocked_value G site x.val x.property hx
    by_cases hy : colouredFree G site y.val
    · rw [sum_sameOutside_free G site y hy]
      simp only [colouredReplace, dif_pos hy, Function.update_self, hxv, colourContext, if_neg hx]
      rw [Finset.sum_comm]
      simp_rw [originalLocalCoupling_sum_blocked_left]
    · rw [sum_sameOutside_blocked G site y hy]
      have hyv := colouredLegal_blocked_value G site y.val y.property hy
      simp only [hxv, hyv, colourContext, if_neg hx, if_neg hy]
      simp_rw [originalLocalCoupling_sum_blocked_right]
      rw [originalLocalCoupling_sum_blocked_left]

theorem originalGraphCoupling_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x y : ColouredConfig G) :
    (∑ a : ColouredConfig G, ∑ b : ColouredConfig G, originalGraphCoupling G site a b x y) = 1 := by
  simp_rw [originalGraphCoupling_left]
  exact originalGraphKernel_sum G site x

/-- Exact one-site graph drift, before bounding neighborhood influences. -/
theorem originalGraphCoupling_distance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x y : ColouredConfig G) :
    (∑ a : ColouredConfig G, ∑ b : ColouredConfig G,
      originalGraphCoupling G site a b x y * spinDistance a.val b.val) =
      spinDistance x.val y.val - spinDisagreement (x.val site) (y.val site) +
        originalLocalDisagreement (colourContext G site x.val) (colourContext G site y.val) := by
  let d := spinDistance x.val y.val - spinDisagreement (x.val site) (y.val site)
  have ht (a b : ColouredConfig G) :
      originalGraphCoupling G site a b x y * spinDistance a.val b.val =
        originalGraphCoupling G site a b x y * (d + spinDisagreement (a.val site) (b.val site)) := by
    by_cases ha : sameOutside site a.val x.val
    · by_cases hb : sameOutside site b.val y.val
      · rw [spinDistance_sameOutside site a.val b.val x.val y.val ha hb]
      · simp [originalGraphCoupling, hb]
    · simp [originalGraphCoupling, ha]
  simp_rw [ht, mul_add, Finset.sum_add_distrib]
  have hc : (∑ a : ColouredConfig G, ∑ b : ColouredConfig G, originalGraphCoupling G site a b x y * d) = d := by
    simp_rw [← Finset.sum_mul]
    rw [originalGraphCoupling_sum, one_mul]
  rw [hc, originalGraphCoupling_local_expectation]
  rfl

/-- The same source's graph drift is bounded using its actual trine penalty
3b/4 and the actual free/blocked predicate, not a grand-coupling bound. -/
theorem originalGraphCoupling_distance_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x y : ColouredConfig G) :
    (∑ a : ColouredConfig G, ∑ b : ColouredConfig G,
      originalGraphCoupling G site a b x y * spinDistance a.val b.val) ≤
      spinDistance x.val y.val - spinDisagreement (x.val site) (y.val site) +
        (3 * occupiedMass / 4) * spinDisagreement (x.val site) (y.val site) +
        occupiedMass * (if contextFree (colourContext G site x.val) = contextFree (colourContext G site y.val)
          then 0 else 1) := by
  rw [originalGraphCoupling_distance]
  have h := originalLocalDisagreement_le (colourContext G site x.val) (colourContext G site y.val)
  rw [colourContext_spin, colourContext_spin] at h
  linarith

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
