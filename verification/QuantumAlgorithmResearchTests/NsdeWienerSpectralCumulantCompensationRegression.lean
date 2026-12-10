module

public import QuantumAlgorithmResearch.NsdeWiener.SpectralCumulantCompensation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Missing cumulants of the guarded Wiener ordinate
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerSpectralCumulantCompensationRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Ordered original and compressed Wiener spectra admit explicit
positive atoms with missing second, third and fourth cumulants
equal to the Gaussian quadratic trace losses. The fourth equality
is for the cumulant, including its variance correction. -/
theorem guarded_trace_losses_realized
    {I : Type*} [Fintype I] (full kept : I → ℝ)
    (hKept : ∀ i, 0 ≤ kept i) (hOrder : ∀ i, kept i ≤ full i)
    (hLoss : 0 < ∑ i, (full i ^ 2 - kept i ^ 2)) :
    let d2 := ∑ i, (full i ^ 2 - kept i ^ 2)
    let d3 := ∑ i, (full i ^ 3 - kept i ^ 3)
    let d4 := ∑ i, (full i ^ 4 - kept i ^ 4)
    ∃ a b wp wm wz : ℝ,
      0 < a ∧ 0 < b ∧ 0 ≤ wp ∧ 0 ≤ wm ∧ 0 ≤ wz ∧ wp + wm + wz = 1 ∧
      wp * a + wm * (-b) = 0 ∧
      wp * a ^ 2 + wm * (-b) ^ 2 = 2 * d2 ∧
      wp * a ^ 3 + wm * (-b) ^ 3 = 8 * d3 ∧
      wp * a ^ 4 + wm * (-b) ^ 4 - 3 * (wp * a ^ 2 + wm * (-b) ^ 2) ^ 2 = 48 * d4 := by
  let d2 := ∑ i, (full i ^ 2 - kept i ^ 2)
  let d3 := ∑ i, (full i ^ 3 - kept i ^ 3)
  let d4 := ∑ i, (full i ^ 4 - kept i ^ 4)
  have h2 : 0 < d2 := hLoss
  have h4 : 0 ≤ d4 :=
    Finset.sum_nonneg fun i _ =>
      sub_nonneg.mpr (pow_le_pow_left₀ (hKept i) (hOrder i) 4)
  have hTrace : 8 * d3 ^ 2 ≤ 9 * d2 * d4 :=
    spectral_trace_loss_sq_le full kept hKept hOrder
  have hSlack := spectral_compensation_fourth_slack d2 d3 d4 h2 hTrace
  have hFeasible : (2 * d2) ^ 2 + (8 * d3) ^ 2 / (2 * d2) ≤ 48 * d4 + 12 * d2 ^ 2 := by
    have hNonneg : 0 ≤ 12 * d4 + 8 * d2 ^ 2 :=
      add_nonneg (mul_nonneg (by norm_num) h4) (mul_nonneg (by norm_num) (sq_nonneg d2))
    have h := hNonneg.trans hSlack
    linarith only [h]
  have hv : 0 < 2 * d2 := mul_pos (by norm_num) h2
  obtain ⟨a, b, ha, hb, hMass, hThird, hFourth⟩ :=
    centered_compensation_nodes (2 * d2) (8 * d3) (48 * d4 + 12 * d2 ^ 2) hv hFeasible
  obtain ⟨hp, hm, hz, hSum, hMean, hSecond, hThird', hFourth'⟩ :=
    centered_compensation_three_atoms a b (2 * d2) ha hb hv.le hMass
  refine ⟨a, b, _, _, _, ha, hb, hp, hm, hz, hSum, hMean, hSecond, hThird'.trans hThird, ?_⟩
  rw [hFourth', hFourth, hSecond]
  ring

end QuantumAlgorithmResearchTests.NsdeWienerSpectralCumulantCompensationRegression
