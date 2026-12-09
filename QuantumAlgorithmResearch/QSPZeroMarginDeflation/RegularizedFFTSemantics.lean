module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedFFTModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NormalizedFloor
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTSampling
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTCost
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # Semantics of the actually normalized regularized FFT input

The normalization mass is the rational finite sum computed from the actual
DC-updated coefficient vector.  Its equality to `B + η` is proved, and rational
coefficient division is then identified with the analysis-side normalization.
The first actual FFT samples that same normalized profile at its grid points,
where the positive floor makes every sample real and strictly positive.

The specified output restores its computed square-root mass scale and retains
the located root through `1-X`.  Only its degree and that root are certified;
no output accuracy, total cost, or finite-bit implementation is asserted.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial
open scoped BigOperators

/-- G29: the actual rational normalization has the correct positive mass,
its first FFT has the exact real positive profile samples, and the same
mass-scaled output has degree at most `n+1` and vanishes at the located root.
Bandwidth and grid exponent zero are retained under the stated padding bound. -/
theorem regularized_fft_semantics
    (n k : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ)
    (haccept : convexAccept p = true) (hη : 0 < η) (hfit : 2 * n < 2 ^ k) :
    let v := (regularizedConvexCoefficientsRun p η).value
    let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
    let c : Fin (n + 1) → ℝ := fun l => (regularizedNormalizedCoefficients p η l : ℝ)
    regularizedProfileMass p η = convexBudget p + η ∧
    0 < regularizedProfileMass p η ∧
    (∀ l, c l = (v l : ℝ) / D) ∧
    (∀ j : Fin (2 ^ k),
      let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val
      (profileFourierRun c k).profileSamples j =
        (((convexProfile p z + (η : ℝ)) / D : ℝ) : ℂ) ∧
      0 < ((profileFourierRun c k).profileSamples j).re ∧
      ((profileFourierRun c k).profileSamples j).im = 0) ∧
    (regularizedFFTOutput p η k).natDegree ≤ n + 1 ∧
    (regularizedFFTOutput p η k).eval 1 = 0 := by
  classical
  let v := (regularizedConvexCoefficientsRun p η).value
  let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
  let c : Fin (n + 1) → ℝ := fun l => (regularizedNormalizedCoefficients p η l : ℝ)
  have hnorm := regularized_profile_normalized n p η haccept hη
  have hmassV : (v 0 : ℝ) +
      2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else (v l : ℝ)) = D := hnorm.2.1
  have hD : 0 < D := hnorm.2.2.1
  have hmassR : (regularizedProfileMass p η : ℝ) = D := by
    change ((v 0 + 2 * ∑ l : Fin (n + 1), if l.val = 0 then 0 else v l : ℚ) : ℝ) = D
    push_cast
    simpa only [apply_ite, Rat.cast_zero] using hmassV
  have hmassQ : regularizedProfileMass p η = convexBudget p + η := by
    have he : (regularizedProfileMass p η : ℝ) = ((convexBudget p + η : ℚ) : ℝ) := hmassR
    exact_mod_cast he
  have hmasspos : 0 < regularizedProfileMass p η := by
    have he : (0 : ℝ) < (regularizedProfileMass p η : ℝ) := by
      rw [hmassR]
      exact hD
    exact_mod_cast he
  have hcoeff (l : Fin (n + 1)) : c l = (v l : ℝ) / D := by
    change ((v l / regularizedProfileMass p η : ℚ) : ℝ) = (v l : ℝ) / D
    rw [Rat.cast_div, hmassR]
  have hceq : c = fun l => (v l : ℝ) / D := funext hcoeff
  have hηr : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hsample (j : Fin (2 ^ k)) :
      let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val
      (profileFourierRun c k).profileSamples j =
        (((convexProfile p z + (η : ℝ)) / D : ℝ) : ℂ) ∧
      0 < ((profileFourierRun c k).profileSamples j).re ∧
      ((profileFourierRun c k).profileSamples j).im = 0 := by
    let z : ℂ := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val
    change (profileFourierRun c k).profileSamples j =
        (((convexProfile p z + (η : ℝ)) / D : ℝ) : ℂ) ∧
      0 < ((profileFourierRun c k).profileSamples j).re ∧
      ((profileFourierRun c k).profileSamples j).im = 0
    have hz : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hcircle := hnorm.2.2.2.2.2 z hz
    have heval : Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z =
        (((convexProfile p z + (η : ℝ)) / D : ℝ) : ℂ) := by
      rw [hceq]
      exact hcircle.1
    have hlower : (η : ℝ) / D ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re := by
      rw [hceq]
      exact hcircle.2.1
    have hfft : (profileFourierRun c k).profileSamples j =
        Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z :=
      profile_fourier_samples_correct n k c hfit j
    have he := hfft.trans heval
    refine ⟨he, ?_, ?_⟩
    · rw [hfft]
      exact (div_pos hηr hD).trans_le hlower
    · rw [he, Complex.ofReal_im]
  have hfactor : (1 - X : Polynomial ℂ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hout : (profileFourierOutput c k).natDegree ≤ n :=
    (profile_fourier_run_cost n k c).2.2.2.2
  have hdegree : (regularizedFFTOutput p η k).natDegree ≤ n + 1 := by
    change ((1 - X) *
      (C ((Real.sqrt (regularizedProfileMass p η : ℝ) : ℝ) : ℂ) *
        profileFourierOutput c k)).natDegree ≤ n + 1
    have hscaled :
        (C ((Real.sqrt (regularizedProfileMass p η : ℝ) : ℝ) : ℂ) *
          profileFourierOutput c k).natDegree ≤ n :=
      (Polynomial.natDegree_C_mul_le _ _).trans hout
    calc
      _ ≤ (1 - X : Polynomial ℂ).natDegree +
          (C ((Real.sqrt (regularizedProfileMass p η : ℝ) : ℝ) : ℂ) *
            profileFourierOutput c k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + n := Nat.add_le_add hfactor hscaled
      _ = n + 1 := Nat.add_comm 1 n
  exact ⟨hmassQ, hmasspos, hcoeff, hsample, hdegree, by simp [regularizedFFTOutput]⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
