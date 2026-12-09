module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexCertificate
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexCoefficients
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.PositiveLaurentOuterFactor
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CountedProgram
public import Qatlib.Concepts.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! # Finite convex input, actual profile program and normalized completion

The coefficient program is executable and independent of the unknown factor.
The factor/completion below is a mathematical existence and representation
bridge, not an implemented root solver, FFT output or finite-bit compiler.
Multiplying by `1 - X`, rather than `X - 1`, preserves the positive-real gauge.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

/-- Accepted finite input gives a normalized true outer factor of the profile
represented by the same executed rational coefficient program. -/
theorem convex_profile_outer_factor (n : ℕ) (p : Fin (n + 2) → ℚ)
    (hp : convexAccept p = true) :
    ∃ R : Polynomial ℂ, R.natDegree ≤ n ∧
      0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ ^ 2 = convexProfile p z) := by
  have hdata := convex_input_certificate n p hp
  let c : Fin (n + 1) → ℝ := fun l => ((convexCoefficientsVectorRun p).value l : ℝ)
  have hgap : ∀ z : ℂ, ‖z‖ = 1 →
      (p 0 : ℝ) * (p 1 : ℝ) ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re := by
    intro z hz
    have he := convex_coefficients_run_laurent_correct n p z hz
    change Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z = ((convexProfile p z : ℝ) : ℂ) at he
    rw [he, Complex.ofReal_re]
    exact (hdata.2.2.2.2 z hz).1
  obtain ⟨R, hdeg, hr, hi, hn, he⟩ :=
    Qatlib.Concepts.LaurentPolys.ProfileFftBound.PositiveLaurentOuterFactor.positive_laurent_outer_factor_exists n c ((p 0 : ℝ) * (p 1 : ℝ)) hdata.2.2.1 hgap
  refine ⟨R, hdeg, hr, hi, hn, ?_⟩
  intro z hz
  have hprogram := convex_coefficients_run_laurent_correct n p z hz
  change Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z = ((convexProfile p z : ℝ) : ℂ) at hprogram
  exact Complex.ofReal_injective ((he z hz).symm.trans hprogram)

/-- Multiplication by the exact located boundary factor gives the canonical
gauge without querying an unknown complement as input. This remains existence. -/
theorem convex_profile_canonical_complement (n : ℕ) (p : Fin (n + 2) → ℚ)
    (hp : convexAccept p = true) :
    ∃ R : Polynomial ℂ, R.natDegree ≤ n ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ ^ 2 = convexProfile p z) ∧
      BoundaryCanonical (convexInput p) ((1 - X) * R) (n + 1) := by
  obtain ⟨R, hd, hr, hi, hn, he⟩ := convex_profile_outer_factor n p hp
  have hdata := convex_input_certificate n p hp
  refine ⟨R, hd, he, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
  · have hlin : (1 - X : Polynomial ℂ).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by simp)
    exact natDegree_mul_le.trans (by omega)
  · intro z hz
    simp only [eval_mul, eval_sub, eval_one, eval_X, norm_mul, mul_pow]
    rw [he z hz, norm_sub_rev]
    exact (hdata.2.2.2.2 z hz).2.2.1
  · simpa using hr
  · simpa using hi
  · intro z hz
    simp only [eval_mul, eval_sub, eval_one, eval_X]
    apply mul_ne_zero _ (hn z hz.le)
    intro hzero
    have hz1 : z = 1 := (sub_eq_zero.mp hzero).symm
    simp [hz1] at hz

/-- The same mathematical output gives actual whole-circle unitary Bool filters. -/
theorem convex_profile_actual_filter (n : ℕ) (p : Fin (n + 2) → ℚ)
    (hp : convexAccept p = true) :
    ∃ R : Polynomial ℂ, R.natDegree ≤ n ∧
      BoundaryCanonical (convexInput p) ((1 - X) * R) (n + 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        circleCompletion (convexInput p) ((1 - X) * R) z ∈ Matrix.unitaryGroup Bool ℂ := by
  obtain ⟨R, hd, _, hc⟩ := convex_profile_canonical_complement n p hp
  refine ⟨R, hd, hc, ?_⟩
  intro z hz
  exact (circle_complement_actual_filter_consumer _ _ z hz (hc.2.1 z hz)).1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
