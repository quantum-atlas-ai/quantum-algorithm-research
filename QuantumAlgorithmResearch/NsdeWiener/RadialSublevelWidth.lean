module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The radial area contribution of a strongly convex slice
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open Set

/-- Along a ray from a constrained minimum, a derivative lower bound of
`kappa * t` bounds the radial area contributed by a band of function values.
This is the one-ray estimate for the planar thin-layer area bound. -/
public theorem radial_area_le_band_width
    (g g' : ℝ → ℝ) (a b kappa width : ℝ) (hab : a ≤ b) (hk : 0 < kappa)
    (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hSlope : ∀ t ∈ Ioo a b, kappa * t ≤ g' t)
    (hWidth : g b - g a ≤ width) :
    (∫ t in a..b, t) ≤ width / kappa := by
  have hShiftDeriv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => g s - (kappa / 2) * s ^ 2) (g' t - kappa * t) t := by
    have hSquare : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hCoefficient : (kappa / 2) * (2 * t) = kappa * t := by ring
    have hScaled := hSquare.const_mul (kappa / 2)
    rw [hCoefficient] at hScaled
    exact (hg' t ht).sub hScaled
  have hMono : MonotoneOn (fun s => g s - (kappa / 2) * s ^ 2) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact hg.sub (continuous_const.mul (continuous_id.pow 2)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hShiftDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hShiftDeriv t ht).deriv]
      exact sub_nonneg.mpr (hSlope t ht)
  have hEndpoints := hMono (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hab
  change g a - (kappa / 2) * a ^ 2 ≤ g b - (kappa / 2) * b ^ 2 at hEndpoints
  rw [integral_id]
  apply (le_div_iff₀ hk).2
  nlinarith only [hEndpoints, hWidth]

end QuantumAlgorithmResearch.NsdeWiener
