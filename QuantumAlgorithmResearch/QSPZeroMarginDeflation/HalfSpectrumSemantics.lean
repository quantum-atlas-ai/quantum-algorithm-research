module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HalfSpectrumModel
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Actual two-transform half-spectrum semantics

The executed normalized forward transform supplies the literal sample DFT.
The executed positive transform evaluates its DC-half/positive-frequency
projection, including Nyquist.  These are exact algebraic identities for any
samples, including a one-point grid.  No decay or analytic hypothesis is used.
The coefficient-producing profile transform consumes this same actual output.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

private theorem sum_half_spectrum (N : ℕ) (hN : 0 < N)
    (a : ℕ → ℂ) (ω : ℂ) (j : ℕ) :
    (∑ l : Fin N, (if l.val = 0 then (2 : ℂ)⁻¹ * a l.val
      else if l.val ≤ N / 2 then a l.val else 0) * ω ^ (l.val * j)) =
      (2 : ℂ)⁻¹ * a 0 +
        ∑ l ∈ Finset.range (N / 2 + 1),
          if l = 0 then 0 else a l * ω ^ (l * j) := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ =>
    (if l = 0 then (2 : ℂ)⁻¹ * a l else if l ≤ N / 2 then a l else 0) *
      ω ^ (l * j)) N]
  have hK : N / 2 + 1 ≤ N := by omega
  calc
    _ = ∑ l ∈ Finset.range (N / 2 + 1),
        (if l = 0 then (2 : ℂ)⁻¹ * a l else if l ≤ N / 2 then a l else 0) *
          ω ^ (l * j) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hK)
      intro l _ hl
      have hk : ¬l ≤ N / 2 := by
        simp only [Finset.mem_range] at hl
        omega
      have h0 : l ≠ 0 := by omega
      simp [h0, hk]
    _ = ∑ l ∈ Finset.range (N / 2 + 1),
        ((if l = 0 then (2 : ℂ)⁻¹ * a 0 else 0) +
          (if l = 0 then 0 else a l * ω ^ (l * j))) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hk : l ≤ N / 2 := by
        simp only [Finset.mem_range] at hl
        omega
      by_cases h0 : l = 0 <;> simp [h0, hk]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      simp

/-- The first normalized transform followed by the actual half-spectrum positive
transform equals the finite literal expression, without a Fourier-series input. -/
theorem sample_half_projection_run_correct (k : ℕ)
    (samples : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)) :
    let ω := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
    (sampleHalfProjectionRun k samples).1 j =
      discreteHalfSpectrum (2 ^ k) samples ω j.val := by
  dsimp only
  let ω : ℂ := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
  let a : ℕ → ℂ := sampleLogCoefficient (2 ^ k) samples ω
  have ha (l : Fin (2 ^ k)) :
      (radixTwoNormalisedFourier k samples).1 l = a l.val := by
    dsimp only [a, sampleLogCoefficient]
    change (2 ^ k : ℂ)⁻¹ * (radixTwoFourier k samples).1 l = _
    rw [radixTwoFourier_root_semantics]
    dsimp only [ω]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  change (radixTwoPositiveFourier k
      (fun l => if l.val = 0 then (2 : ℂ)⁻¹ * (radixTwoNormalisedFourier k samples).1 l
        else if l.val ≤ 2 ^ k / 2 then (radixTwoNormalisedFourier k samples).1 l
        else 0)).1 j =
    (2 : ℂ)⁻¹ * a 0 +
      ∑ l ∈ Finset.range (2 ^ k / 2 + 1), if l = 0 then 0 else a l * ω ^ (l * j.val)
  rw [radixTwoPositiveFourier_root_semantics]
  simp_rw [ha]
  simpa only [mul_comm j.val] using
    sum_half_spectrum (2 ^ k) (by positivity) a ω j.val

/-- The fourth profile transform is applied to the exponentials of the same
actual two-transform half projection; this statement is definitional. -/
theorem profile_fourier_coefficients_half_projection
    (n k : ℕ) (c : Fin (n + 1) → ℝ) :
    (profileFourierRun c k).coefficients =
      (radixTwoNormalisedFourier k (fun j => Complex.exp
        ((sampleHalfProjectionRun k
          (fun l => ((Real.log ((profileFourierRun c k).profileSamples l).re : ℝ) : ℂ))).1 j))).1 :=
  rfl

/-- G27: exact semantics of the actual half-spectrum execution and alignment
with the same profile coefficient-producing transform. -/
theorem half_projection_run_semantics :
    (∀ (k : ℕ) (samples : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)),
      let ω := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
      (sampleHalfProjectionRun k samples).1 j =
        discreteHalfSpectrum (2 ^ k) samples ω j.val) ∧
    (∀ (n k : ℕ) (c : Fin (n + 1) → ℝ),
      (profileFourierRun c k).coefficients =
        (radixTwoNormalisedFourier k (fun j => Complex.exp
          ((sampleHalfProjectionRun k
            (fun l => ((Real.log ((profileFourierRun c k).profileSamples l).re : ℝ) : ℂ))).1 j))).1) :=
  ⟨sample_half_projection_run_correct, profile_fourier_coefficients_half_projection⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
