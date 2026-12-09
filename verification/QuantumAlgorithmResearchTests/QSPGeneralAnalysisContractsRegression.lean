import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralDegreeBound
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
/-! Persistent full-type expectations copied once from the fixed source
at commit 276a730f15230d2b7858f3328e15d0d52d038f63.
These independent expectations are not regenerated at verification time.
They preserve all hypotheses and conclusions; this adds no new mathematics. -/
set_option autoImplicit false
noncomputable section
namespace Tests.QSPGeneralAnalysisContracts
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def ExpectedG35 : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℂ) (κ r : ℝ) (_hr : 1 < r)
    (_hcircle : ∀ u : ℂ, ‖u‖ = 1 → κ ≤ (complexLaurentEval a u).re),
    let M := hermitianProfileMass a
    ∀ z : ℂ, r⁻¹ ≤ ‖z‖ → ‖z‖ ≤ r →
      |(complexLaurentEval a z).re - (complexLaurentEval a (z / (‖z‖ : ℂ))).re| ≤
        M * (Real.cosh ((m : ℝ) * Real.log r) - 1) ∧
      κ - M * (Real.cosh ((m : ℝ) * Real.log r) - 1) ≤ (complexLaurentEval a z).re ∧
      ‖complexLaurentEval a z‖ ≤ M * Real.cosh ((m : ℝ) * Real.log r)

example : ExpectedG35 := hermitian_profile_second_order_annulus

#print axioms hermitian_profile_second_order_annulus

def ExpectedG35a : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℂ) (α r : ℝ)
    (_hα : 0 < α) (_hα1 : α ≤ 1) (_hr : 1 < r)
    (_hmass : hermitianProfileMass a ≤ 1)
    (_hcircle : ∀ z : ℂ, ‖z‖ = 1 → α ≤ (complexLaurentEval a z).re)
    (_hbudget : Real.cosh ((m : ℝ) * Real.log r) - 1 ≤ α / 2),
    let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
    AnalyticOnNhd ℂ (fun z => Complex.log (complexLaurentEval a z)) S ∧
      (∀ z ∈ S, ‖Complex.log (complexLaurentEval a z)‖ ≤ Real.log (2 / α) + Real.pi / 2)

example : ExpectedG35a := hermitian_profile_log_analytic

#print axioms hermitian_profile_log_analytic

def ExpectedG36 : Prop :=
  ∀ {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ)
    (_hη : 0 ≤ η) (_hη1 : η ≤ 1),
    hermitianProfileMass (generalFloorProfile p η) ≤ 1

example : ExpectedG36 := general_floor_profile_mass

#print axioms general_floor_profile_mass

def ExpectedG36a : Prop :=
  ∀ {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ)
    (_hη : 0 < η) (_hη1 : η ≤ 1)
    (_hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1),
    let M := generalFloorScale p
    0 < η / M ∧ η / M ≤ 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      η / M ≤ (complexLaurentEval (generalFloorProfile p η) z).re ∧
      (complexLaurentEval (generalFloorProfile p η) z).re ≤ 1)

example : ExpectedG36a := general_floor_profile_bounds

#print axioms general_floor_profile_bounds

def ExpectedG36b : Prop :=
  ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ)
    (_hfit : d + 1 ≤ 2 ^ k) (j : Fin (2 ^ k)),
    (generalFloorRun p η k).profileSamples j =
      complexLaurentEval (generalFloorProfile p η)
        ((Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val)

example : ExpectedG36b := general_floor_profile_samples

#print axioms general_floor_profile_samples

def ExpectedG37 : Prop :=
  ∀ (m : ℕ) (c : Fin (m + 1) → ℂ) (α r : ℝ),
      (c 0).im = 0 → 0 < α → α ≤ 1 → 1 < r →
      hermitianProfileMass c ≤ 1 →
      (∀ z : ℂ, ‖z‖ = 1 → α ≤ (complexLaurentEval c z).re) →
      Real.cosh ((m : ℝ) * Real.log r) - 1 ≤ α / 2 →
      ∃ R : Polynomial ℂ, R.natDegree ≤ m ∧
        0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries c z) = R.eval z)

example : ExpectedG37 := hermitian_profile_log_series_exp

#print axioms hermitian_profile_log_series_exp

def ExpectedG38 : Prop :=
  ∀ (n k : ℕ) (c : Fin (n + 1) → ℂ) (α r τ : ℝ),
      (c 0).im = 0 → 0 < α → α ≤ 1 → 1 < r → r ≤ 2 →
      hermitianProfileMass c ≤ 1 →
      (∀ z : ℂ, ‖z‖ = 1 → α ≤ (complexLaurentEval c z).re) →
      Real.cosh ((n : ℝ) * Real.log r) - 1 ≤ α / 2 →
      1 ≤ k → 2 * n < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
      4 * (Real.log (2 / α) + Real.pi / 2) / ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ →
      ∃ R : Polynomial ℂ, R.natDegree ≤ n ∧
        0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ l : Fin (n + 1),
          ‖hermitianProfileFFT c k (Fin.ofNat (2 ^ k) l.val) -
            R.coeff l.val‖ ≤ 2 * τ) ∧
        (hermitianProfileFFTOutput c k).natDegree ≤ n ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          ‖(hermitianProfileFFTOutput c k).eval z - R.eval z‖ ≤ 2 * (n + 1 : ℕ) * τ ∧
          |‖(hermitianProfileFFTOutput c k).eval z‖ ^ 2 - (complexLaurentEval c z).re| ≤
            (2 * (n + 1 : ℕ) * τ) * (2 + 2 * (n + 1 : ℕ) * τ))

example : ExpectedG38 := hermitian_profile_fft_accuracy

#print axioms hermitian_profile_fft_accuracy

end Tests.QSPGeneralAnalysisContracts
