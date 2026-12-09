module

public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.PositiveLaurentOuterFactor
public import Qatlib.Concepts.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! # The profile Schwarz representation of a finite normalized outer factor

The actual finite Laurent coefficient vector determines a bounded-degree
normalized outer polynomial.  Its Schwarz representation uses the real log
of that same circle profile, not the principal log of the polynomial itself.
This representation does not claim that an FFT producer has already recovered
the factor or that a closed-circle power series has been proved convergent.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial

/-- The complete frozen G20 contract: a positive finite real Laurent profile
has a true normalized outer factor, its full complex circle identity, and
its profile-based Schwarz representation on the open disk. -/
theorem positive_profile_schwarz :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℝ) (κ : ℝ), 0 < κ →
      (∀ z : ℂ, ‖z‖ = 1 → κ ≤ (laurentEval c z).re) →
      ∃ R : Polynomial ℂ, R.natDegree ≤ m ∧
        0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → laurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : ℂ, ‖z‖ < 1 → R.eval z = Complex.exp
          ((1 / (4 * Real.pi) : ℝ) •
            (∫ θ : ℝ in 0..2 * Real.pi,
              (Complex.exp (θ * Complex.I) + z) / (Complex.exp (θ * Complex.I) - z) *
                ((Real.log ((laurentEval c (Complex.exp (θ * Complex.I))).re) : ℝ) : ℂ)))) := by
  intro m c κ hκ hc
  obtain ⟨R, hdegree, hreal, himag, hclosed, hcircle⟩ :=
    Qatlib.Concepts.LaurentPolys.ProfileFftBound.PositiveLaurentOuterFactor.positive_laurent_outer_factor_exists m c κ hκ hc
  refine ⟨R, hdegree, hreal, himag, hclosed, hcircle, ?_⟩
  have hprofile (θ : ℝ) :
      (laurentEval c (Complex.exp (θ * Complex.I))).re =
        ‖R.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by
    simpa only [Complex.ofReal_re] using
      congrArg Complex.re (hcircle _ (Complex.norm_exp_ofReal_mul_I θ))
  intro z hz
  simpa only [← hprofile] using
    polynomial_normalized_disk_schwarz R hreal himag hclosed z hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
