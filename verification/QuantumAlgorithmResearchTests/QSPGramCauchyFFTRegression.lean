import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyFFTGrid
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramCauchyFFTRegression
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- Independent complete literal G419.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
  0 < d → 0 < η → η ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  ∃ R : Polynomial ℂ, R.natDegree ≤ d ∧
    0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p η z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p η) z) = R.eval z) ∧
    (∀ n : ℕ, ‖hermitianLogCoefficient (generalFloorProfile p η) n‖ ≤
      gramCauchyAnnulusLogBound p η / gramCauchyAnnulusRadius d η ^ n) :=
  gram_cauchy_fft_outer_certificate
#print axioms gram_cauchy_fft_outer_certificate

-- Independent complete literal G420.
example :
  ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (η τ : ℝ),
  0 < d → 0 < η → η ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  gramCauchyFFTErrorBound d (generalFloorScale p) η k ≤ τ →
  ∃ R : Polynomial ℂ, R.natDegree ≤ d ∧
    0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p η z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p η) z) = R.eval z) ∧
    (∀ l : Fin (d + 1),
      ‖hermitianProfileFFT (generalFloorProfile p η) k (Fin.ofNat (2 ^ k) l.val) - R.coeff l.val‖ ≤ 2 * τ) ∧
    (hermitianProfileFFTOutput (generalFloorProfile p η) k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖(hermitianProfileFFTOutput (generalFloorProfile p η) k).eval z - R.eval z‖ ≤ 2 * (d + 1 : ℕ) * τ ∧
      |‖(hermitianProfileFFTOutput (generalFloorProfile p η) k).eval z‖ ^ 2 -
        (gramCauchyAnnulusProfile p η z).re| ≤
        (2 * (d + 1 : ℕ) * τ) * (2 + 2 * (d + 1 : ℕ) * τ)) :=
  gram_cauchy_fft_accuracy_certificate
#print axioms gram_cauchy_fft_accuracy_certificate

-- Independent complete literal G421.
example :
  ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (η τ : ℝ),
  0 < d → 0 < η → η ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  gramCauchyFFTErrorBound d (generalFloorScale p) η k ≤ τ →
  let M := generalFloorScale p
  let Δ := 2 * (d + 1 : ℕ) * τ
  (generalFloorOutput p η k).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤ M * Δ * (2 + Δ) + η ∧
    ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z)ᴴ *
      circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z - 1‖ ≤ M * Δ * (2 + Δ) + η) :=
  gram_cauchy_fft_residual_certificate
#print axioms gram_cauchy_fft_residual_certificate

-- Independent complete literal G422.
example :
  ∀ (d : ℕ) (M η : ℝ), 0 < d → 2 ≤ M → 0 < η → η < 1 →
  let τ := η / (128 * M * (d + 1 : ℕ))
  let x := gramCauchyAnnulusWidth d η
  let B := Real.log (2 / (η / M)) + Real.pi / 2
  ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧
    Nat.ceil (2 / x * Real.log (max 2 (4 * B / (x * τ)))) ≤ 2 ^ k ∧
    gramCauchyFFTErrorBound d M η k ≤ τ ∧
    ((2 ^ k : ℕ) : ℝ) ≤ gramCauchyFFTSampleBound d M η :=
  gram_cauchy_fft_dyadic_grid_certificate
#print axioms gram_cauchy_fft_dyadic_grid_certificate

-- Independent complete literal G423.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
  0 < d → 0 < η → η < 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ gramCauchyFFTSampleBound d (generalFloorScale p) η ∧
    (generalFloorOutput p η k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤ 2 * η ∧
      ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z)ᴴ *
        circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z - 1‖ ≤ 2 * η) :=
  gram_cauchy_fft_floor_endpoint
#print axioms gram_cauchy_fft_floor_endpoint

-- Independent complete literal G424.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ),
  0 < d → 0 < ε → ε < 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ gramCauchyFFTTargetSampleBound d (generalFloorScale p) ε ∧
    (generalFloorOutput p (ε / 2) k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput p) (generalFloorOutput p (ε / 2) k) z ≤ ε ∧
      ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 2) k) z)ᴴ *
        circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 2) k) z - 1‖ ≤ ε) :=
  gram_cauchy_fft_tolerance_endpoint
#print axioms gram_cauchy_fft_tolerance_endpoint

-- Totalized budgets outside the positive-degree domain do not certify an algorithm.
example (M η : ℝ) (k : ℕ) : gramCauchyFFTErrorBound 0 M η k = 0 := by
  simp [gramCauchyFFTErrorBound, gramCauchyAnnulusRadius, gramCauchyAnnulusWidth]

-- On the actual valid parameter domain, zero tolerance cannot satisfy the finite-grid majorant.
example (d k : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1) :
    ¬ gramCauchyFFTErrorBound d (generalFloorScale p) η k ≤ 0 := by
  have hM2 := general_floor_scale_two_le p
  have hM : 0 < generalFloorScale p := by linarith
  have ha : 0 < η / generalFloorScale p := div_pos hη hM
  have ha1 : η / generalFloorScale p ≤ 1 := (div_le_one hM).mpr (by linarith)
  have ht : 1 ≤ 2 / (η / generalFloorScale p) := (le_div_iff₀ ha).mpr (by linarith)
  have hB : 0 < Real.log (2 / (η / generalFloorScale p)) + Real.pi / 2 :=
    add_pos_of_nonneg_of_pos (Real.log_nonneg ht) (by positivity)
  have hr := (gram_cauchy_annulus_radius_certificate d η hd hη hη1).1
  apply not_le_of_gt
  exact div_pos (mul_pos (by norm_num) hB)
    (mul_pos (sub_pos.mpr hr) (pow_pos (lt_trans zero_lt_one hr) _))

-- The final tolerance theorem is consumed with the literal returned fourth-FFT
-- array, unchanged primitive counters and in-range slots. No chosen Q is substituted.
example (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ gramCauchyFFTTargetSampleBound d (generalFloorScale p) ε ∧
      (generalFloorRun p (ε / 2) k).logarithms = 2 ^ k ∧
      (generalFloorRun p (ε / 2) k).exponentials = 2 ^ k ∧
      (∀ i : Fin (d + 1), (Fin.ofNat (2 ^ k) i.val).val = i.val) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p)
          (∑ i : Fin (d + 1), C ((generalFloorRun p (ε / 2) k).coefficients
            (Fin.ofNat (2 ^ k) i.val)) * X ^ i.val) z ≤ ε) := by
  obtain ⟨k, hk, hfit, hN, _hdegree, hcircle⟩ :=
    gram_cauchy_fft_tolerance_endpoint d p ε hd hε hε1 hP
  refine ⟨k, hk, hfit, hN, rfl, rfl, ?_, ?_⟩
  · intro i
    change i.val % (2 ^ k) = i.val
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (show d + 1 ≤ 2 ^ k by omega))
  · intro z hz
    simpa only [generalFloorOutput] using (hcircle z hz).1
end Qatlib.Tests.QSPGramCauchyFFTRegression
