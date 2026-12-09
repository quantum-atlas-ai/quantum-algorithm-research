module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.SymmetricProfileAnnulus
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileLogAnalytic
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # The even radial budget really feeds principal-log analysis

The G16 first-order radius restriction is not silently replaced. Instead this
consumer combines the separately proved real-part cancellation with the public
generic positive-real-part logarithm lemma. No factor logarithm is substituted.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

/-- The sharper even radial budget yields the same analytic log bound without
requiring the first-order `r^m-1 ≤ α/2` budget. Zero bandwidth is retained. -/
theorem symmetric_profile_log_analytic
    (m : ℕ) (c : Fin (m + 1) → ℝ) (α r : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hα : 0 < α) (hαone : α ≤ 1) (hr : 1 < r)
    (hmass : (c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) = 1)
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → α ≤ (laurentEval c z).re)
    (hbudget : Real.cosh ((m : ℝ) * Real.log r) - 1 ≤ α / 2) :
    let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
    AnalyticOnNhd ℂ (fun z => Complex.log (laurentEval c z)) S ∧
      (∀ z ∈ S, ‖Complex.log (laurentEval c z)‖ ≤ Real.log (2 / α) + Real.pi / 2) := by
  dsimp only
  let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
  change AnalyticOnNhd ℂ (fun z => Complex.log (laurentEval c z)) S ∧
    (∀ z ∈ S, ‖Complex.log (laurentEval c z)‖ ≤ Real.log (2 / α) + Real.pi / 2)
  have ha : 0 < α / 2 := by linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hf : AnalyticOnNhd ℂ (laurentEval c) S := by
    intro z hz
    exact laurent_profile_analyticAt c
      (norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hr0) hz.1))
  have hrad := symmetric_profile_second_order_annulus m c α r hc hr hcircle
  simp only [hmass, one_mul] at hrad
  have hre : ∀ z ∈ S, α / 2 ≤ (laurentEval c z).re := by
    intro z hz
    have hb := (hrad z hz.1 hz.2).2.1
    linarith
  have hnorm : ∀ z ∈ S, ‖laurentEval c z‖ ≤ (α / 2)⁻¹ := by
    intro z hz
    have hb := (hrad z hz.1 hz.2).2.2
    have hthree : ‖laurentEval c z‖ ≤ (3 : ℝ) / 2 := by linarith
    have hreciprocal : (3 : ℝ) / 2 ≤ 2 / α := by
      apply (le_div_iff₀ hα).mpr
      nlinarith
    simpa only [inv_div] using hthree.trans hreciprocal
  simpa only [inv_div] using
    principal_log_analyticOnNhd_of_re_and_norm (laurentEval c) S (α / 2) ha hf hre hnorm

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
