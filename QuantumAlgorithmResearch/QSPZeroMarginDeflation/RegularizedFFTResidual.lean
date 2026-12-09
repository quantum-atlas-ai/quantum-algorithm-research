module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedFFTSemantics
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTAccuracy
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Original-input residual of the same regularized FFT output

The actual rational normalized coefficient vector supplies every hypothesis of
the proved four-FFT accuracy theorem.  Its computed mass is identified with
`B + η`, and the specified square-root scaling is transported back exactly,
using `sqrt D ^ 2 = D`.  Multiplication by the located boundary factor then
gives a full-circle residual for the original, unscaled input polynomial.

The matrix bound concerns the same output and follows from its exact scalar
residual identity.  No profile-accuracy certificate is an input, and no
finite-bit cost, gate synthesis, or canonical-completion closeness is asserted.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G32: explicit analytic parameter budgets give a full-circle residual and
L2 unitarity-defect bound for the actual regularized FFT output, without changing
the original `convexInput p`.  The same output retains its degree and located
root.  All approximation estimates come from the actual finite-data FFT theorem. -/
theorem regularized_fft_residual_bound
    (n k : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ) (α r τ : ℝ)
    (haccept : convexAccept p = true) (hη : 0 < η)
    (hα : 0 < α) (hαone : α ≤ 1)
    (hgap : α ≤ (η : ℝ) / ((convexBudget p + η : ℚ) : ℝ))
    (hr : 1 < r) (hrtwo : r ≤ 2)
    (hbudget : Real.cosh ((n : ℝ) * Real.log r) - 1 ≤ α / 2)
    (hk : 1 ≤ k) (hfit : 2 * n < 2 ^ k) (hτ : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (hthreshold : 4 * (Real.log (2 / α) + Real.pi / 2) /
      ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ) :
    let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
    let Δ : ℝ := 2 * (n + 1 : ℕ) * τ
    (regularizedFFTOutput p η k).natDegree ≤ n + 1 ∧
    (regularizedFFTOutput p η k).eval 1 = 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (convexInput p) (regularizedFFTOutput p η k) z ≤
        4 * (D * Δ * (2 + Δ) + (η : ℝ)) ∧
      ‖(circleCompletion (convexInput p) (regularizedFFTOutput p η k) z)ᴴ *
        circleCompletion (convexInput p) (regularizedFFTOutput p η k) z - 1‖ ≤
        4 * (D * Δ * (2 + Δ) + (η : ℝ))) := by
  classical
  let v := (regularizedConvexCoefficientsRun p η).value
  let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
  let Δ : ℝ := 2 * (n + 1 : ℕ) * τ
  let c : Fin (n + 1) → ℝ := fun l => (regularizedNormalizedCoefficients p η l : ℝ)
  have hsem := regularized_fft_semantics n k p η haccept hη hfit
  have hnorm := regularized_profile_normalized n p η haccept hη
  have hD : 0 < D := hnorm.2.2.1
  have hηr : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hmassR : (regularizedProfileMass p η : ℝ) = D :=
    congrArg (fun q : ℚ => (q : ℝ)) hsem.1
  have hceq : c = fun l => (v l : ℝ) / D := funext hsem.2.2.1
  have hc : ∀ l, 0 ≤ c l := by
    rw [hceq]
    exact hnorm.2.2.2.1
  have hmass : (c 0 + 2 * ∑ l : Fin (n + 1), if l.val = 0 then 0 else c l) = 1 := by
    rw [hceq]
    exact hnorm.2.2.2.2.1
  have hcircle : ∀ z : ℂ, ‖z‖ = 1 → α ≤ (laurentEval c z).re := by
    intro z hz
    rw [hceq]
    exact hgap.trans (hnorm.2.2.2.2.2 z hz).2.1
  obtain ⟨_R, _hRdegree, _hRre, _hRim, _hRclosed, _hRcircle,
      _hcoeffError, _houtputDegree, haccuracy⟩ :=
    positive_profile_fft_accuracy n k c α r τ hc hα hαone hr hrtwo
      hmass hcircle hbudget hk hfit hτ hτhalf hthreshold
  have hscale :
      ‖((Real.sqrt (regularizedProfileMass p η : ℝ) : ℝ) : ℂ)‖ ^ 2 = D := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hmassR]
    exact Real.sq_sqrt hD.le
  have hQnorm (z : ℂ) :
      ‖(regularizedFFTOutput p η k).eval z‖ ^ 2 =
        ‖z - 1‖ ^ 2 * D * ‖(profileFourierOutput c k).eval z‖ ^ 2 := by
    change ‖((1 - X) *
      (C ((Real.sqrt (regularizedProfileMass p η : ℝ) : ℝ) : ℂ) *
        profileFourierOutput c k)).eval z‖ ^ 2 = _
    simp only [eval_mul, eval_sub, eval_one, eval_X, eval_C, norm_mul, mul_pow]
    rw [hscale, norm_sub_rev (1 : ℂ) z]
    ring
  have hinput := convex_input_certificate n p haccept
  change (regularizedFFTOutput p η k).natDegree ≤ n + 1 ∧
    (regularizedFFTOutput p η k).eval 1 = 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (convexInput p) (regularizedFFTOutput p η k) z ≤
        4 * (D * Δ * (2 + Δ) + (η : ℝ)) ∧
      ‖(circleCompletion (convexInput p) (regularizedFFTOutput p η k) z)ᴴ *
        circleCompletion (convexInput p) (regularizedFFTOutput p η k) z - 1‖ ≤
        4 * (D * Δ * (2 + Δ) + (η : ℝ)))
  refine ⟨hsem.2.2.2.2.1, hsem.2.2.2.2.2, ?_⟩
  intro z hz
  have hsquared :
      |‖(profileFourierOutput c k).eval z‖ ^ 2 - (laurentEval c z).re| ≤
        Δ * (2 + Δ) := (haccuracy z hz).2
  have hformula : (laurentEval c z).re = (convexProfile p z + (η : ℝ)) / D := by
    rw [hceq, (hnorm.2.2.2.2.2 z hz).1, Complex.ofReal_re]
  have hscaledProfile : D * (laurentEval c z).re = convexProfile p z + (η : ℝ) := by
    rw [hformula]
    exact mul_div_cancel₀ _ hD.ne'
  have hprofileError :
      |D * ‖(profileFourierOutput c k).eval z‖ ^ 2 - convexProfile p z| ≤
        D * Δ * (2 + Δ) + (η : ℝ) := by
    calc
      _ = |D * (‖(profileFourierOutput c k).eval z‖ ^ 2 -
            (laurentEval c z).re) + (η : ℝ)| := by
        congr 1
        nlinarith [hscaledProfile]
      _ ≤ |D * (‖(profileFourierOutput c k).eval z‖ ^ 2 -
            (laurentEval c z).re)| + |(η : ℝ)| := abs_add_le _ _
      _ = D * |‖(profileFourierOutput c k).eval z‖ ^ 2 -
            (laurentEval c z).re| + (η : ℝ) := by
        rw [abs_mul, abs_of_nonneg hD.le, abs_of_nonneg hηr.le]
      _ ≤ D * (Δ * (2 + Δ)) + (η : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hsquared hD.le) (le_refl (η : ℝ))
      _ = D * Δ * (2 + Δ) + (η : ℝ) := by ring
  have hfactor : ‖z - 1‖ ≤ 2 := by
    simpa only [hz, norm_one, one_add_one_eq_two] using norm_sub_le z (1 : ℂ)
  have hfactorSq : ‖z - 1‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (z - 1)]
  have hidentity := (hinput.2.2.2.2 z hz).2.2.1
  have hid : ‖(convexInput p).eval z‖ ^ 2 = 1 - ‖z - 1‖ ^ 2 * convexProfile p z := by
    linarith
  have hres : circleResidual (convexInput p) (regularizedFFTOutput p η k) z =
      ‖z - 1‖ ^ 2 * |D * ‖(profileFourierOutput c k).eval z‖ ^ 2 - convexProfile p z| := by
    unfold circleResidual
    calc
      _ = |‖z - 1‖ ^ 2 *
          (D * ‖(profileFourierOutput c k).eval z‖ ^ 2 - convexProfile p z)| := by
        rw [hQnorm, hid]
        congr 1
        ring
      _ = _ := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hbound : circleResidual (convexInput p) (regularizedFFTOutput p η k) z ≤
      4 * (D * Δ * (2 + Δ) + (η : ℝ)) := by
    rw [hres]
    exact mul_le_mul hfactorSq hprofileError (abs_nonneg _) (by norm_num)
  refine ⟨hbound, ?_⟩
  rw [circleCompletion_unitarity_defect_eq_residual]
  exact hbound

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
