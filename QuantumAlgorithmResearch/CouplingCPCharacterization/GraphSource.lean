import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphFibres
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalLocal
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedSource
set_option backward.isDefEq.respectTransparency false
/-! # The unchanged original graph heat bath and trine coupling

All classical marginals are proved on the actual legal graph state space.
No circuit, CP map or stationary-law certificate is used to define this source.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open LocalRecipe
open scoped BigOperators Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (site : Fin n)

noncomputable def originalGraphKernel (a x : ColouredConfig G) : ℝ :=
  if sameOutside site a.val x.val then originalLocalKernel (a.val site) (colourContext G site x.val) else 0

noncomputable def originalGraphCoupling (a b x y : ColouredConfig G) : ℝ :=
  if sameOutside site a.val x.val then
    if sameOutside site b.val y.val then
      originalLocalCoupling (a.val site) (b.val site) (colourContext G site x.val) (colourContext G site y.val)
    else 0
  else 0

noncomputable def originalGraphGram (a x : ColouredConfig G) (r : Fin 8) : ℝ :=
  if sameOutside site a.val x.val then originalLocalGram (a.val site) (colourContext G site x.val) r else 0

theorem originalGraphKernel_sum (x : ColouredConfig G) : (∑ a, originalGraphKernel G site a x) = 1 := by
  unfold originalGraphKernel
  by_cases hf : colouredFree G site x.val
  · rw [sum_sameOutside_free G site x hf]
    simpa [colouredReplace, hf] using originalLocalKernel_sum (colourContext G site x.val)
  · rw [sum_sameOutside_blocked G site x hf]
    simp [colourContext, hf, originalLocalKernel, colouredLegal_blocked_value G site x.val x.property hf]

theorem originalGraphCoupling_left (a x y : ColouredConfig G) :
    (∑ b, originalGraphCoupling G site a b x y) = originalGraphKernel G site a x := by
  by_cases ha : sameOutside site a.val x.val
  · simp only [originalGraphCoupling, if_pos ha, originalGraphKernel]
    by_cases hf : colouredFree G site y.val
    · rw [sum_sameOutside_free G site y hf]
      simpa [colouredReplace, hf] using originalLocalCoupling_left (a.val site)
        (colourContext G site x.val) (colourContext G site y.val)
    · rw [sum_sameOutside_blocked G site y hf]
      have hy := colouredLegal_blocked_value G site y.val y.property hf
      rw [hy]
      simp only [colourContext, if_neg hf]
      exact originalLocalCoupling_blocked_right _ _
  · simp [originalGraphCoupling, originalGraphKernel, ha]

theorem originalGraphCoupling_symmetric (a b x y : ColouredConfig G) :
    originalGraphCoupling G site a b x y = originalGraphCoupling G site b a y x := by
  unfold originalGraphCoupling
  by_cases ha : sameOutside site a.val x.val <;> by_cases hb : sameOutside site b.val y.val <;>
    simp only [ha, hb, if_true, if_false]
  exact originalLocalCoupling_symmetric _ _ _ _

theorem originalGraphCoupling_right (b x y : ColouredConfig G) :
    (∑ a, originalGraphCoupling G site a b x y) = originalGraphKernel G site b y := by
  simp_rw [originalGraphCoupling_symmetric]
  exact originalGraphCoupling_left G site b y x

theorem originalGraphCoupling_absorbing (a b x : ColouredConfig G) :
    originalGraphCoupling G site a b x x = if a = b then originalGraphKernel G site a x else 0 := by
  by_cases hab : a = b
  · subst b
    simp only [originalGraphCoupling, originalGraphKernel, if_true]
    split_ifs with ha
    · simpa only [if_true] using originalLocalCoupling_absorbing (a.val site) (a.val site) (colourContext G site x.val)
    · rfl
  · by_cases ha : sameOutside site a.val x.val
    · by_cases hb : sameOutside site b.val x.val
      · have hs : a.val site ≠ b.val site := by
          intro hs
          apply hab
          apply Subtype.ext
          rw [sameOutside_eq_update site a.val x.val ha, sameOutside_eq_update site b.val x.val hb, hs]
        simp only [originalGraphCoupling, if_pos ha, if_pos hb, originalLocalCoupling_absorbing,
          if_neg hs, if_neg hab]
      · simp [originalGraphCoupling, hb, hab]
    · simp [originalGraphCoupling, ha, hab]

/-- Actual legal source; CP and stationarity are not constructor assumptions. -/
noncomputable def originalGraphSource : General.CouplingSource (ColouredConfig G) where
  kernel := originalGraphKernel G site
  coupling := originalGraphCoupling G site
  nonneg := by
    intro a b x y
    unfold originalGraphCoupling
    split_ifs <;> first | exact originalLocalCoupling_nonneg _ _ _ _ | exact le_rfl
  stochastic := originalGraphKernel_sum G site
  marginal_left := originalGraphCoupling_left G site
  marginal_right := originalGraphCoupling_right G site
  absorbing := originalGraphCoupling_absorbing G site
  symmetric := originalGraphCoupling_symmetric G site

theorem originalGraphCoupling_gram (a b x y : ColouredConfig G) :
    originalGraphCoupling G site a b x y =
      ∑ r : Fin 8, originalGraphGram G site a x r * originalGraphGram G site b y r := by
  unfold originalGraphCoupling originalGraphGram
  by_cases ha : sameOutside site a.val x.val <;> by_cases hb : sameOutside site b.val y.val <;>
    simp only [ha, hb, if_true, if_false, zero_mul, mul_zero, Finset.sum_const_zero]
  exact originalLocalCoupling_gram _ _ _ _

theorem originalGraphGram_sum (x : ColouredConfig G) (r : Fin 8) :
    (∑ a, originalGraphGram G site a x r) = originalCommonGram r := by
  unfold originalGraphGram
  by_cases hf : colouredFree G site x.val
  · rw [sum_sameOutside_free G site x hf]
    simpa [colouredReplace, hf] using originalLocalGram_sum (colourContext G site x.val) r
  · rw [sum_sameOutside_blocked G site x hf]
    have hx := colouredLegal_blocked_value G site x.val x.property hf
    simp [colourContext, hf, hx, originalLocalGram, originalCommonGram]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
