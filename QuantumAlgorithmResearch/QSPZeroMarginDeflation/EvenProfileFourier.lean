module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.EvenProfileLog
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.AnnulusFourierDecay
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # Actual profile Fourier decay under the sharper even radial budget

Both frequency signs and reconstruction follow from the proved Laurent
profile's annulus. No Fourier coefficients or tails are supplied as input.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem symmetric_profile_fourier_decay
    (m : ℕ) (c : Fin (m + 1) → ℝ) (α r : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hα : 0 < α) (hαone : α ≤ 1) (hr : 1 < r)
    (hmass : (c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) = 1)
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → α ≤ (laurentEval c z).re)
    (hbudget : Real.cosh ((m : ℝ) * Real.log r) - 1 ≤ α / 2) :
    let f : ℂ → ℂ := fun z => Complex.log (laurentEval c z)
    let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
      (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
    (∀ k : ℤ, ‖a k‖ ≤ (Real.log (2 / α) + Real.pi / 2) / r ^ k.natAbs) ∧
    Summable (fun k : ℤ => ‖a k‖) ∧
    (∀ θ : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => a k * fourier k θ) (f (θ.toCircle : ℂ))) := by
  have htwo : 1 ≤ 2 / α := (le_div_iff₀ hα).mpr (by linarith)
  have hB : 0 ≤ Real.log (2 / α) + Real.pi / 2 :=
    add_nonneg (Real.log_nonneg htwo) (div_nonneg Real.pi_pos.le (by norm_num))
  have hlog := symmetric_profile_log_analytic m c α r hc hα hαone hr hmass hcircle hbudget
  exact Qatlib.Concepts.LaurentPolys.ProfileFftBound.AnnulusFourierDecay.annulus_fourier_decay (fun z => Complex.log (laurentEval c z)) r
    (Real.log (2 / α) + Real.pi / 2) hr hB hlog.1 hlog.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
