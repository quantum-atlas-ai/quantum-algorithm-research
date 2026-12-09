module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedFFTResidual
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileSamplingBudget
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BudgetVariance
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.MassCertificate
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Actual root-preserving FFT output from rational convex input

The accepted input and a rational tolerance determine the profile floor and
all analysis parameters.  The dyadic budget supplies a suitable actual FFT
length; the original-input residual theorem then controls the same specified
output uniformly on the circle.  No exact factor, grid-error certificate, or
Fourier-tail certificate is an input.  The polynomial `convexInput p` is not
scaled down.

This is the restricted finite convex-input, exact analytic-arithmetic endpoint.
It does not assert finite-bit complexity, phase synthesis, closeness to an
exact canonical completion, or a general boundary-root locator.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000 in
/-- G33: rational convex input and tolerance alone admit the specified actual
regularized FFT output, preserving the located root and satisfying a uniform
residual and same-filter defect bound at the explicit dyadic sample scale. -/
theorem convex_zero_margin_fft_residual (n : ℕ) (p : Fin (n + 2) → ℚ) (ε : ℚ)
    (hn : 0 < n) (haccept : convexAccept p = true) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * n < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 256 * (n : ℝ) * (n + 1 : ℕ) / Real.sqrt (ε : ℝ) *
        (1 + Real.log ((n + 1 : ℕ) / Real.sqrt (ε : ℝ))) ∧
      (regularizedFFTOutput p (ε / 8) k).natDegree ≤ n + 1 ∧
      (regularizedFFTOutput p (ε / 8) k).eval 1 = 0 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (convexInput p) (regularizedFFTOutput p (ε / 8) k) z ≤ (ε : ℝ) ∧
        ‖(circleCompletion (convexInput p) (regularizedFFTOutput p (ε / 8) k) z)ᴴ *
          circleCompletion (convexInput p) (regularizedFFTOutput p (ε / 8) k) z - 1‖ ≤ (ε : ℝ)) := by
  classical
  let E : ℝ := (ε : ℝ)
  let η : ℚ := ε / 8
  let d : ℝ := ((n + 1 : ℕ) : ℝ)
  let B : ℝ := (convexBudget p : ℝ)
  let M : ℝ := ((convexBudget p + η : ℚ) : ℝ)
  let α := E / (3 * d ^ 2)
  let τ := E / (18 * d ^ 3)
  let r := Real.exp (Real.sqrt α / (2 * (n : ℝ)))
  let C := Real.log (2 / α) + Real.pi / 2
  let Δ := 2 * d * τ
  have hE : 0 < E := by dsimp only [E]; exact_mod_cast hε
  have hE1 : E < 1 := by dsimp only [E]; exact_mod_cast hε1
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηcast : (η : ℝ) = E / 8 := by simp [η, E]
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast (show 1 ≤ n + 1 from by omega)
  have hd2 : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd1
  have hd3 : (1 : ℝ) ≤ d ^ 3 := one_le_pow₀ hd1
  have hB : 0 < B := (convex_run_mass_certificate n p haccept).2.2
  have hBupper : B ≤ d ^ 2 / 4 := (convex_budget_variance n p haccept).2.2
  have hMcast : M = B + E / 8 := by simp [M, B, η, E]
  have hM : 0 < M := by rw [hMcast]; linarith
  have hMupper : M ≤ 3 * d ^ 2 / 8 := by
    rw [hMcast]
    nlinarith only [hBupper, hE1, hd2]
  have hα : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * d ^ 2)).mpr
    nlinarith only [hE1, hd2]
  have hgap : α ≤ (η : ℝ) / M := by
    rw [hηcast]
    dsimp only [α]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * d ^ 2) hM).mpr
    have hh := mul_le_mul_of_nonneg_left hMupper hE.le
    nlinarith only [hh]
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτhalf : τ ≤ 1 / 2 := by
    dsimp only [τ]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 18 * d ^ 3)).mpr
    nlinarith only [hE1, hd3]
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hΔeq : Δ = E / (9 * d ^ 2) := by
    dsimp only [Δ, τ]
    field_simp [hd.ne']; ring
  have hΔone : Δ ≤ 1 := by
    rw [hΔeq]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 9 * d ^ 2)).mpr
    nlinarith only [hE1, hd2]
  have hMΔ : M * Δ ≤ E / 24 := by
    calc
      M * Δ ≤ (3 * d ^ 2 / 8) * Δ := mul_le_mul_of_nonneg_right hMupper hΔ
      _ = E / 24 := by
        rw [hΔeq]
        field_simp [hd.ne']; ring
  have herror : M * Δ * (2 + Δ) ≤ E / 8 := by
    calc
      _ ≤ (E / 24) * 3 :=
        mul_le_mul hMΔ (by linarith only [hΔone]) (by linarith only [hΔ])
          (div_nonneg hE.le (by norm_num))
      _ = E / 8 := by ring
  have hfinal : 4 * (M * Δ * (2 + Δ) + (η : ℝ)) ≤ E := by
    rw [hηcast]
    nlinarith only [herror]
  have hsamples := profile_dyadic_sampling_budget n E hn hE hE1
  change ∃ k : ℕ, 1 ≤ k ∧ 2 * n + 1 ≤ 2 ^ k ∧
    Nat.ceil (2 / Real.log r * Real.log (max 2 (4 * C / ((r - 1) * τ)))) ≤ 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ 256 * (n : ℝ) * d / Real.sqrt E *
      (1 + Real.log (d / Real.sqrt E)) at hsamples
  obtain ⟨k, hk, hpadding, hceiling, hN⟩ := hsamples
  have hfit : 2 * n < 2 ^ k := by omega
  have hrad := profile_sqrt_radius_choice n α hn hα hα1
  change 1 < r ∧ r ≤ 2 ∧
    Real.cosh ((n : ℝ) * Real.log r) ≤ 1 + α / 2 ∧
    Real.log r = Real.sqrt α / (2 * (n : ℝ)) ∧
    (r - 1)⁻¹ ≤ 2 * (n : ℝ) / Real.sqrt α at hrad
  obtain ⟨hr, hr2, hcosh, _hlogr, _hinvr⟩ := hrad
  have hbudget : Real.cosh ((n : ℝ) * Real.log r) - 1 ≤ α / 2 := by
    linarith only [hcosh]
  have hhalf : 2 * (2 ^ k / 2) = 2 ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]
    omega
  let A := max 2 (4 * C / ((r - 1) * τ))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hceilingHalf : Nat.ceil (2 / Real.log r * Real.log A) ≤ 2 * (2 ^ k / 2) := by
    rw [hhalf]
    exact hceiling
  have hpower : A ≤ r ^ (2 ^ k / 2) :=
    canonicalComplement_threshold_power r A (2 ^ k / 2) hr hA hceilingHalf
  have hlarge : 4 * C / ((r - 1) * τ) ≤ r ^ (2 ^ k / 2) :=
    (le_max_right _ _).trans hpower
  have hcross := (div_le_iff₀ (mul_pos (sub_pos.mpr hr) hτ)).mp hlarge
  have hkernel : 4 * C / ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ := by
    apply (div_le_iff₀ (mul_pos (sub_pos.mpr hr) (pow_pos (by linarith : 0 < r) _))).mpr
    nlinarith only [hcross]
  have hactual := regularized_fft_residual_bound n k p η α r τ haccept hη
    hα hα1 hgap hr hr2 hbudget hk hfit hτ.le hτhalf hkernel
  change (regularizedFFTOutput p η k).natDegree ≤ n + 1 ∧
    (regularizedFFTOutput p η k).eval 1 = 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (convexInput p) (regularizedFFTOutput p η k) z ≤
        4 * (M * Δ * (2 + Δ) + (η : ℝ)) ∧
      ‖(circleCompletion (convexInput p) (regularizedFFTOutput p η k) z)ᴴ *
        circleCompletion (convexInput p) (regularizedFFTOutput p η k) z - 1‖ ≤
        4 * (M * Δ * (2 + Δ) + (η : ℝ))) at hactual
  refine ⟨k, hk, hfit, hN, hactual.1, hactual.2.1, ?_⟩
  intro z hz
  obtain ⟨hresidual, hfilter⟩ := hactual.2.2 z hz
  exact ⟨hresidual.trans hfinal, hfilter.trans hfinal⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
