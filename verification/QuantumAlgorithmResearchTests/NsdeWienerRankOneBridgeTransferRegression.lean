module

public import QuantumAlgorithmResearch.NsdeWiener.RankOneBridgeTransfer

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumer for a rank-one dissipative bridge response
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerRankOneBridgeTransferRegression

open QuantumAlgorithmResearch.NsdeWiener

private theorem response_exp_bounds (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 16) :
    (9 / 10 : ℝ) ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 11 / 10 := by
  constructor
  · linarith only [Real.add_one_le_exp (-t), ht₁]
  · have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₀)
    linarith only [hu]

/-- Keep the area observations in the first and last cells of a four-cell
lag window. For the dissipative Jordan drift with diagonal entries `-1`
and subdiagonal entry `1`, the transfer from the forcing direction
`(1, 0)` is `exp(-lag) * (1, lag)`. The same response is obtained by
additive Itô forcing with noise column `(-1, -1)`. The Gram form uses
the actual area regression weight and the common bridge area variance. -/
theorem dissipative_jordan_two_area_variance_floor
    (h x y : ℝ) (hh : 0 < h) (hSmall : h ≤ 1 / 64) :
    let a := bridgeAreaResponseAverage h (fun s => Real.exp (-s))
    let b := bridgeAreaResponseAverage h (fun s => s * Real.exp (-s))
    let c := bridgeAreaResponseAverage h (fun s => Real.exp (-(3 * h + s)))
    let d := bridgeAreaResponseAverage h (fun s => (3 * h + s) * Real.exp (-(3 * h + s)))
    (3 / 125) * h ^ 5 * (x ^ 2 + y ^ 2) ≤
      h ^ 3 / 12 * ((a * x + b * y) ^ 2 + (c * x + d * y) ^ 2) := by
  dsimp only
  have hNearExp : Continuous (fun s : ℝ => Real.exp (-s)) :=
    Real.continuous_exp.comp continuous_id.neg
  have hLag : Continuous (fun s : ℝ => 3 * h + s) := continuous_const.add continuous_id
  have hFarExp : Continuous (fun s : ℝ => Real.exp (-(3 * h + s))) :=
    Real.continuous_exp.comp hLag.neg
  have hNear (s : ℝ) (hs : s ∈ Set.Icc 0 h) :
      (9 / 10 : ℝ) ≤ Real.exp (-s) ∧ Real.exp (-s) ≤ 11 / 10 :=
    response_exp_bounds s hs.1 (by linarith only [hs.2, hSmall])
  have hFar (s : ℝ) (hs : s ∈ Set.Icc 0 h) :
      (9 / 10 : ℝ) ≤ Real.exp (-(3 * h + s)) ∧ Real.exp (-(3 * h + s)) ≤ 11 / 10 :=
    response_exp_bounds _ (by linarith only [hh, hs.1]) (by linarith only [hs.2, hSmall])
  have ha := bridge_area_response_average_bounds h (9 / 10) (11 / 10)
    (fun s => Real.exp (-s)) hh hNearExp hNear
  have hc := bridge_area_response_average_bounds h (9 / 10) (11 / 10)
    (fun s => Real.exp (-(3 * h + s))) hh hFarExp hFar
  have hb := bridge_area_response_average_bounds h 0 (11 / 40 * (4 * h))
    (fun s => s * Real.exp (-s)) hh (continuous_id.mul hNearExp) (fun s hs => by
      constructor
      · exact mul_nonneg hs.1 (Real.exp_nonneg _)
      · calc
          _ ≤ h * (11 / 10) :=
            mul_le_mul hs.2 (hNear s hs).2 (Real.exp_nonneg _) hh.le
          _ = _ := by ring)
  have hd := bridge_area_response_average_bounds h (27 / 40 * (4 * h)) (11 / 10 * (4 * h))
    (fun s => (3 * h + s) * Real.exp (-(3 * h + s))) hh (hLag.mul hFarExp) (fun s hs => by
      constructor
      · calc
          _ = (3 * h) * (9 / 10) := by ring
          _ ≤ _ := mul_le_mul (by linarith only [hs.1]) (hFar s hs).1 (by norm_num)
            (by linarith only [hh, hs.1])
      · calc
          _ ≤ (4 * h) * (11 / 10) := mul_le_mul (by linarith only [hs.2]) (hFar s hs).2
            (Real.exp_nonneg _) (by linarith only [hh])
          _ = _ := by ring)
  have hGram := separated_response_bands_gram_bound (4 * h) _ _ _ _ x y
    (by linarith only [hh]) (by linarith only [hSmall]) ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hd.1 hd.2
  calc
    _ = h ^ 3 / 12 * ((9 / 500) * (4 * h) ^ 2 * (x ^ 2 + y ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hGram (div_nonneg (pow_nonneg hh.le _) (by norm_num))

end QuantumAlgorithmResearchTests.NsdeWienerRankOneBridgeTransferRegression
