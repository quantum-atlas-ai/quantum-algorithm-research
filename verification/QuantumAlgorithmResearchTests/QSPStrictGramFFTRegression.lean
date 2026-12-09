import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTGrid
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictGramFFTRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

-- Independent complete frozen type G475.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  ∀ ζ ∈ gramCauchyAnnulusDomain d δ,
    δ / (2 * generalFloorScale p) ≤ (gramCauchyAnnulusProfile p 0 ζ).re ∧
    ‖gramCauchyAnnulusProfile p 0 ζ‖ ≤ (δ / (2 * generalFloorScale p))⁻¹ :=
  strict_gram_profile_bounds
#print axioms strict_gram_profile_bounds

-- Independent complete frozen type G476.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ))
    (gramCauchyAnnulusDomain d δ) ∧
  (∀ ζ ∈ gramCauchyAnnulusDomain d δ,
    ‖Complex.log (gramCauchyAnnulusProfile p 0 ζ)‖ ≤ strictGramFFTLogBound p δ) ∧
  (∀ n : ℤ, ‖strictGramFFTFourier p n‖ ≤
    strictGramFFTLogBound p δ / gramCauchyAnnulusRadius d δ ^ n.natAbs) ∧
  Summable (fun n : ℤ => ‖strictGramFFTFourier p n‖) ∧
  (∀ θ : AddCircle (2 * Real.pi),
    HasSum (fun n : ℤ => strictGramFFTFourier p n * fourier n θ)
      (Complex.log (gramCauchyAnnulusProfile p 0 (θ.toCircle : ℂ)))) :=
  strict_gram_log_fourier_certificate
#print axioms strict_gram_log_fourier_certificate

-- Independent complete frozen type G477.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  ∃ R : Polynomial ℂ, R.natDegree ≤ d ∧
    0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p 0 z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p 0) z) = R.eval z) ∧
    (∀ n : ℕ, ‖hermitianLogCoefficient (generalFloorProfile p 0) n‖ ≤
      strictGramFFTLogBound p δ / gramCauchyAnnulusRadius d δ ^ n) :=
  strict_gram_outer_certificate
#print axioms strict_gram_outer_certificate

-- Independent complete frozen type G478.
example :
  ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (δ τ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  strictGramFFTErrorBound d (generalFloorScale p) δ k ≤ τ →
  ∃ R : Polynomial ℂ, R.natDegree ≤ d ∧
    0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p 0 z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p 0) z) = R.eval z) ∧
    (∀ l : Fin (d + 1),
      ‖hermitianProfileFFT (generalFloorProfile p 0) k (Fin.ofNat (2 ^ k) l.val) - R.coeff l.val‖ ≤ 2 * τ) ∧
    (hermitianProfileFFTOutput (generalFloorProfile p 0) k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖(hermitianProfileFFTOutput (generalFloorProfile p 0) k).eval z - R.eval z‖ ≤ 2 * (d + 1 : ℕ) * τ ∧
      |‖(hermitianProfileFFTOutput (generalFloorProfile p 0) k).eval z‖ ^ 2 -
        (gramCauchyAnnulusProfile p 0 z).re| ≤
        (2 * (d + 1 : ℕ) * τ) * (2 + 2 * (d + 1 : ℕ) * τ)) :=
  strict_gram_fft_accuracy_certificate
#print axioms strict_gram_fft_accuracy_certificate

-- Independent complete frozen type G479.
example :
  ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (δ τ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  strictGramFFTErrorBound d (generalFloorScale p) δ k ≤ τ →
  let M := generalFloorScale p
  let Δ := 2 * (d + 1 : ℕ) * τ
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧
    0 < (Q.eval 0).re ∧ (Q.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
    (generalFloorOutput p 0 k).natDegree ≤ d ∧
    (∀ l : Fin (d + 1), ‖(generalFloorOutput p 0 k).coeff l.val - Q.coeff l.val‖ ≤
      2 * Real.sqrt M * τ) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput p) (generalFloorOutput p 0 k) z ≤ M * Δ * (2 + Δ) ∧
      ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p 0 k) z)ᴴ *
        circleCompletion (generalFloorInput p) (generalFloorOutput p 0 k) z - 1‖ ≤ M * Δ * (2 + Δ)) :=
  strict_gram_fft_original_certificate
#print axioms strict_gram_fft_original_certificate

-- Independent complete frozen type G480.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ ε : ℝ),
  0 < d → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  ∃ (k : ℕ) (Q : Polynomial ℂ), 1 ≤ k ∧ 2 * d < 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ strictGramFFTSampleBound d (generalFloorScale p) δ ε ∧
    Q.natDegree ≤ d ∧ 0 < (Q.eval 0).re ∧ (Q.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
    (generalFloorOutput p 0 k).natDegree ≤ d ∧
    (∀ l : Fin (d + 1), ‖(generalFloorOutput p 0 k).coeff l.val - Q.coeff l.val‖ ≤ ε) :=
  strict_gram_fft_coefficient_endpoint
#print axioms strict_gram_fft_coefficient_endpoint

-- The margin is a bound parameter; the logarithm's profile is literally eta=0.
example (d : ℕ) (p : Fin (d + 1) → ℂ) (n : ℤ) :
    strictGramFFTFourier p n = gramCauchyAnnulusFourier p 0 n := rfl

private noncomputable def quarterPair : Fin 2 → ℂ := fun _ => 1 / 4
private theorem quarter_eval (z : ℂ) : (generalFloorInput quarterPair).eval z = (1 + z) / 4 := by
  rw [generalFloorInput, laurentCoefficientPolynomial_eval]
  simp [quarterPair, Fin.sum_univ_succ]
  ring
private theorem quarter_scale : generalFloorScale quarterPair = 9 / 4 := by
  norm_num [generalFloorScale, quarterPair, Fin.sum_univ_succ]
private theorem quarter_promise : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput quarterPair).eval z‖ ≤ 1 - (1 / 2 : ℝ) := by
  intro z hz
  rw [quarter_eval, norm_div]
  have h := norm_add_le (1 : ℂ) z
  simp only [norm_one, hz] at h
  norm_num
  linarith
private theorem quarter_original_profile : gramCauchyAnnulusProfile quarterPair 0 1 = (1 / 3 : ℂ) := by
  unfold gramCauchyAnnulusProfile
  rw [general_floor_profile_circle quarterPair 0 1 (by norm_num), quarter_eval, quarter_scale]
  norm_num
private theorem quarter_added_profile : gramCauchyAnnulusProfile quarterPair (1 / 2) 1 = (5 / 9 : ℂ) := by
  unfold gramCauchyAnnulusProfile
  rw [general_floor_profile_circle quarterPair (1 / 2) 1 (by norm_num), quarter_eval, quarter_scale]
  norm_num
-- Adding the margin as a floor would change the actual function: rejected here.
example : gramCauchyAnnulusProfile quarterPair 0 1 ≠ gramCauchyAnnulusProfile quarterPair (1 / 2) 1 := by
  rw [quarter_original_profile, quarter_added_profile]
  norm_num

-- Fixed margin and arbitrary independent canonical coefficient target.
example (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (k : ℕ) (Q : Polynomial ℂ),
      ((2 ^ k : ℕ) : ℝ) ≤ strictGramFFTSampleBound 1 (generalFloorScale quarterPair) (1 / 2) ε ∧
      (∀ l : Fin 2, ‖(generalFloorOutput quarterPair 0 k).coeff l.val - Q.coeff l.val‖ ≤ ε) := by
  obtain ⟨k, Q, _hk, _hfit, hN, _hQd, _hre, _him, _hn, _hc, _hout, hcoef⟩ :=
    strict_gram_fft_coefficient_endpoint 1 quarterPair (1 / 2) ε
      (by decide) (by norm_num) (by norm_num) hε hε1 quarter_promise
  exact ⟨k, Q, hN, hcoef⟩

-- The closed margin/accuracy endpoints delta=epsilon=1 are genuinely consumed.
example : ∃ (k : ℕ) (Q : Polynomial ℂ),
    (generalFloorOutput (fun _ : Fin 2 => 0) 0 k).natDegree ≤ 1 ∧
    (∀ l : Fin 2, ‖(generalFloorOutput (fun _ : Fin 2 => 0) 0 k).coeff l.val - Q.coeff l.val‖ ≤ 1) := by
  have hp : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (fun _ : Fin 2 => 0)).eval z‖ ≤ 1 - (1 : ℝ) := by
    intro z _hz
    simp [generalFloorInput, laurentCoefficientPolynomial]
  obtain ⟨k, Q, _hk, _hfit, _hN, _hQd, _hre, _him, _hn, _hc, hout, hcoef⟩ :=
    strict_gram_fft_coefficient_endpoint 1 (fun _ : Fin 2 => 0) 1 1
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp
  exact ⟨k, Q, hout, hcoef⟩
end Qatlib.Tests.QSPStrictGramFFTRegression
