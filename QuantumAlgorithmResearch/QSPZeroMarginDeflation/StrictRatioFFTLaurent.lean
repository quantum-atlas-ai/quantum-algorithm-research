import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTGrid
set_option backward.isDefEq.respectTransparency false
/-! The Laurent b/a output selects shifted coordinates of the same actual
fourth transform. The analysis Fourier shift uses the real circle character. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators ComplexOrder
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem actual_laurent_fourier_shift (d : ℕ) (β : Fin (2 * d + 1) → ℂ)
    (R : Polynomial ℂ) (n : ℤ) :
    strictRatioLaurentFourier d β R n = strictRatioFFTFourier β R (n + d) := by
  unfold strictRatioLaurentFourier strictRatioFFTFourier fourierCoeff
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with θ
  simp only [strictRatioLaurentFunction, smul_eq_mul]
  have hz : (θ.toCircle : ℂ) ^ (-(d : ℤ)) = fourier (-(d : ℤ)) θ := by
    rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
  rw [hz, ← mul_assoc, ← fourier_add]
  congr 2
  ring

/-- R85/G492: actual b/a coefficients, decoded without a supplied factor. -/
theorem strict_ratio_laurent_coefficient_endpoint :
    ∀ (d : ℕ) (β : Fin (2 * d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖strictRatioLaurentInput d β z‖ ≤ 1 - δ) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ k : ℕ, 1 ≤ k ∧ 4 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ strictRatioFFTSampleBound (2 * d) (generalFloorScale β) δ ε ∧
      (∀ l : Fin (d + 1),
        ‖strictRatioLaurentOutput d k β l - strictRatioLaurentFourier d β R (l.val : ℤ)‖ ≤ ε) := by
  intro d β δ hd hδ hδ1 hB
  have hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput β).eval z‖ ≤ 1 - δ := by
    intro z hz
    have hh := hB z hz
    simpa only [strictRatioLaurentInput, norm_mul, norm_zpow, hz, one_zpow, one_mul] using hh
  obtain ⟨R, hspec, htargets⟩ := strict_ratio_fft_coefficient_endpoint (2 * d) β δ
    (by omega) hδ hδ1 hP
  refine ⟨R, hspec, ?_⟩
  intro ε hε hε1
  obtain ⟨k, hk, hfit, hN, hcoeff⟩ := htargets ε hε hε1
  refine ⟨k, hk, by omega, hN, ?_⟩
  intro l
  let j : Fin (2 * d + 1) := ⟨l.val + d, by have := l.isLt; omega⟩
  have hh := hcoeff j
  change ‖(strictRatioFFTExecutionRun β k).coefficients (Fin.ofNat (2 ^ k) (l.val + d)) -
    strictRatioLaurentFourier d β R (l.val : ℤ)‖ ≤ ε
  rw [actual_laurent_fourier_shift]
  simpa only [j, Nat.cast_add] using hh

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
