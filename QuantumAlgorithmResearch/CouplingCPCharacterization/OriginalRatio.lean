import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphSourceEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphSite
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The original stationary-ratio Kraus columns at actual graph addresses -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open scoped BigOperators Classical

theorem positivePsi_sqrt_probability (j : Fin 3) : positivePsi j = Real.sqrt (localProbability j) := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases j <;> norm_num +decide [positivePsi, localProbability]
  all_goals
    apply (eq_div_iff hs2).mpr
    ring_nf
    norm_num only [h2]
    ring

/-- Independent real Gram data and the independently prescribed positive local
isometry agree under exactly the original square-root conditional ratio. -/
theorem originalLocalWeightedGram (a j : Fin 3) (r : Fin 8) :
    positivePsi j / positivePsi a * originalLocalGram a ⟨j.val, by have h := j.isLt; omega⟩ r =
      positiveAmplitude ⟨a.val, by have h := a.isLt; omega⟩ j r := by
  have hb := Real.sq_sqrt (le_of_lt fixed_angle_masses.1)
  have he := Real.sq_sqrt (le_of_lt fixed_angle_masses.2.1)
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsb := ne_of_gt (Real.sqrt_pos.mpr fixed_angle_masses.1)
  have hse := ne_of_gt (Real.sqrt_pos.mpr fixed_angle_masses.2.1)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases a <;> fin_cases j <;> fin_cases r <;>
    norm_num +decide [positivePsi, positiveAmplitude, originalLocalGram, contextSpin, planeSign] <;>
    field_simp [hsb, hse, hs2] <;> ring_nf <;> norm_num only [hb, he, h2]

noncomputable def originalGraphWeightedKraus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (r : Fin 8) (x a : ColouredConfig G) : ℂ :=
  General.sourceAmplitude (originalGraphStationaryLaw G site) x /
      General.sourceAmplitude (originalGraphStationaryLaw G site) a *
    (originalGraphGram G site a x r : ℂ)

/-- The amplitude ratio is derived from the full normalized graph law. -/
theorem originalGraphWeightedKraus_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (r : Fin 8) (x a : ColouredConfig G) :
    originalGraphWeightedKraus G site r x a =
      if sameOutside site a.val x.val then
        (positiveAmplitude (colourContext G site a.val) (x.val site) r : ℂ) else 0 := by
  by_cases ha : sameOutside site a.val x.val
  · rw [if_pos ha]
    by_cases hf : colouredFree G site x.val
    · have hfa := (sameOutside_free_iff G site _ _ ha).mpr hf
      unfold originalGraphWeightedKraus
      simp only [originalGraphGram, if_pos ha, General.sourceAmplitude, originalGraphStationaryLaw]
      rw [← Complex.ofReal_div, graphGibbs_sameOutside_sqrt_ratio G site a x ha,
        ← positivePsi_sqrt_probability, ← positivePsi_sqrt_probability, ← Complex.ofReal_mul]
      simpa only [colourContext, if_pos hf, if_pos hfa] using
        congrArg Complex.ofReal (originalLocalWeightedGram (a.val site) (x.val site) r)
    · have heq := (sameOutside_blocked_iff G site a x hf).mp ha
      subst a
      have hx := colouredLegal_blocked_value G site x.val x.property hf
      simp only [originalGraphWeightedKraus, div_self
        (General.sourceAmplitude_ne_zero (originalGraphStationaryLaw G site) x), one_mul,
        originalGraphGram, if_pos (sameOutside_refl site x.val), colourContext, if_neg hf, hx]
      simp +decide [originalLocalGram, positiveAmplitude]
  · simp [originalGraphWeightedKraus, originalGraphGram, ha]

/-- Original source Kraus column equals the already proved actual clean site
column, including every legal output and the unchanged existing label. -/
theorem originalGraphWeightedKraus_column {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (a : ColouredConfig G) (label : Fin q → Bool) (r : Fin 8) :
    (∑ x : ColouredConfig G, originalGraphWeightedKraus G site r x a •
      Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree x.val label)) = graphSiteColumn G q degree site a label r := by
  have hterm (x : ColouredConfig G) :
      originalGraphWeightedKraus G site r x a • Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree x.val label) =
        if sameOutside site x.val a.val then
          (positiveAmplitude (colourContext G site a.val) (x.val site) r : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree x.val label) else 0 := by
    rw [originalGraphWeightedKraus_eq]
    by_cases hx : sameOutside site x.val a.val
    · simp only [if_pos hx, if_pos (sameOutside_symm site _ _ hx)]
    · have ha : ¬ sameOutside site a.val x.val := fun h => hx (sameOutside_symm site _ _ h)
      simp [hx, ha]
  simp_rw [hterm]
  by_cases hf : colouredFree G site a.val
  · rw [sum_sameOutside_free G site a hf]
    simp [graphSiteColumn, colouredReplace, hf]
  · rw [sum_sameOutside_blocked G site a hf]
    have ha := colouredLegal_blocked_value G site a.val a.property hf
    simp +decide [graphSiteColumn, colouredReplace, hf, colourContext, ha,
      positiveAmplitude]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
