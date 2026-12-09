module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedFFTSemantics
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # The zero-bandwidth edge of the same regularized FFT producer

On the one-point grid the actual normalized coefficient vector is one.  The
specified four-transform program therefore returns the constant polynomial one.
The existing producer restores its computed square-root mass and multiplies by
`1-X`, without changing the input polynomial.  The resulting residual is bounded
by half the positive tolerance.  This is the same producer, not a replacement
constant-factor algorithm, and does not assert exact unitarity or finite-bit cost.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem constant_normalized_fft_output_one :
    profileFourierOutput (fun _ : Fin 1 => (1 : ℝ)) 0 = 1 := by
  simp [profileFourierOutput, profileFourierRun, profileLaurentBins,
    radixTwoPositiveFourier, radixTwoNormalisedFourier, radixTwoFourier]

private theorem zero_bandwidth_profile_constant (p : Fin 2 → ℚ) (z : ℂ)
    (hz : ‖z‖ = 1) : convexProfile p z = convexProfile p 1 := by
  apply Complex.ofReal_injective
  calc
    ((convexProfile p z : ℝ) : ℂ) =
        Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval (fun l => (convexProfileCoefficients p l : ℝ)) z :=
      (convex_profile_coefficients_correct 0 p z hz).symm
    _ = Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval (fun l => (convexProfileCoefficients p l : ℝ)) 1 := by
      change Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval (fun l : Fin 1 => (convexProfileCoefficients p l : ℝ)) z =
        Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval (fun l : Fin 1 => (convexProfileCoefficients p l : ℝ)) 1
      simp [Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval]
    _ = ((convexProfile p 1 : ℝ) : ℂ) :=
      convex_profile_coefficients_correct 0 p 1 (by simp)

/-- G34: the actual normalized one-point FFT output preserves the located root
and has the stated residual and same-filter bound, for every positive tolerance. -/
theorem constant_profile_fft_residual (p : Fin 2 → ℚ) (ε : ℚ)
    (haccept : convexAccept p = true) (hε : 0 < ε) :
    (regularizedFFTOutput p (ε / 8) 0).natDegree ≤ 1 ∧
    (regularizedFFTOutput p (ε / 8) 0).eval 1 = 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (convexInput p) (regularizedFFTOutput p (ε / 8) 0) z ≤ (ε : ℝ) / 2 ∧
      ‖(circleCompletion (convexInput p) (regularizedFFTOutput p (ε / 8) 0) z)ᴴ *
        circleCompletion (convexInput p) (regularizedFFTOutput p (ε / 8) 0) z - 1‖ ≤
          (ε : ℝ) / 2) := by
  let η : ℚ := ε / 8
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηr : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hsem := regularized_fft_semantics 0 0 p η haccept hη (by norm_num)
  have hmass : regularizedProfileMass p η = convexBudget p + η := hsem.1
  have hmasspos : 0 < regularizedProfileMass p η := hsem.2.1
  have hmassr : (0 : ℝ) < (regularizedProfileMass p η : ℝ) := by
    exact_mod_cast hmasspos
  have hmassDC : regularizedProfileMass p η =
      (regularizedConvexCoefficientsRun p η).value 0 := by
    change (regularizedConvexCoefficientsRun p η).value 0 +
      2 * (∑ l : Fin 1, if l.val = 0 then 0 else
        (regularizedConvexCoefficientsRun p η).value l) =
      (regularizedConvexCoefficientsRun p η).value 0
    simp
  have hnormalized : ∀ l : Fin 1, regularizedNormalizedCoefficients p η l = 1 := by
    intro l
    have hl : l = 0 := Subsingleton.elim _ _
    rw [hl]
    dsimp only [regularizedNormalizedCoefficients]
    rw [← hmassDC]
    exact div_self (ne_of_gt hmasspos)
  have hc : (fun l : Fin 1 => (regularizedNormalizedCoefficients p η l : ℝ)) =
      fun _ => (1 : ℝ) := by
    funext l
    rw [hnormalized l]
    norm_num
  have hout : regularizedFFTOutput p η 0 =
      (1 - X) * C ((Real.sqrt (regularizedProfileMass p η : ℝ) : ℝ) : ℂ) := by
    unfold regularizedFFTOutput
    rw [hc, constant_normalized_fft_output_one, mul_one]
  have hdata := convex_input_certificate 0 p haccept
  refine ⟨hsem.2.2.2.2.1, hsem.2.2.2.2.2, ?_⟩
  intro z hz
  have hH : convexProfile p z = (convexBudget p : ℝ) :=
    (zero_bandwidth_profile_constant p z hz).trans hdata.2.2.2.1
  have hid : ‖(convexInput p).eval z‖ ^ 2 +
      ‖z - 1‖ ^ 2 * (convexBudget p : ℝ) = 1 := by
    simpa only [hH] using (hdata.2.2.2.2 z hz).2.2.1
  have hQnorm : ‖(regularizedFFTOutput p η 0).eval z‖ ^ 2 =
      ‖z - 1‖ ^ 2 * ((convexBudget p : ℝ) + (η : ℝ)) := by
    rw [hout, eval_mul, eval_sub, eval_one, eval_X, eval_C,
      norm_mul, mul_pow, norm_sub_rev,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hmassr.le,
      hmass, Rat.cast_add]
  have hscalar : ‖(convexInput p).eval z‖ ^ 2 +
      ‖(regularizedFFTOutput p η 0).eval z‖ ^ 2 - 1 =
        (η : ℝ) * ‖z - 1‖ ^ 2 := by
    rw [hQnorm]
    nlinarith [hid]
  have hresExact : circleResidual (convexInput p) (regularizedFFTOutput p η 0) z =
      (η : ℝ) * ‖z - 1‖ ^ 2 := by
    unfold circleResidual
    rw [hscalar, abs_of_nonneg (mul_nonneg hηr.le (sq_nonneg _))]
  have hdist : ‖z - 1‖ ≤ 2 := by
    calc
      ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hz, norm_one]; norm_num
  have hdist2 : ‖z - 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z - 1)]
  have hres : circleResidual (convexInput p) (regularizedFFTOutput p η 0) z ≤
      (ε : ℝ) / 2 := by
    calc
      _ = (η : ℝ) * ‖z - 1‖ ^ 2 := hresExact
      _ ≤ (η : ℝ) * 4 := mul_le_mul_of_nonneg_left hdist2 hηr.le
      _ = (ε : ℝ) / 2 := by dsimp only [η]; push_cast; ring
  refine ⟨hres, ?_⟩
  rw [circleCompletion_unitarity_defect_eq_residual]
  exact hres

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
