import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupLifetime
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPOuterSetupLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Independent complete literal G362.
example : ∀ (p : GaussianParameterValues),
  (gaussianOuterSetupLifetime p).previous = gaussianOuterSetupScan p :=
  gaussian_outer_setup_lifetime_previous
#print axioms gaussian_outer_setup_lifetime_previous

-- Independent complete literal G363.
example : ∀ (p : GaussianParameterValues),
  let r := gaussianOuterSetupLifetime p
  gaussianOuterSetupInputWords p + gaussianOuterSetupWord 2 ≤ r.peak ∧
  gaussianOuterSetupOutputWords r.previous.value ≤ r.peak ∧
  (∀ stage ∈ r.stages, stage ≤ r.peak) :=
  gaussian_outer_setup_lifetime_coverage
#print axioms gaussian_outer_setup_lifetime_coverage

-- Independent complete literal G364.
example : ∀ (p : GaussianParameterValues),
  (gaussianOuterSetupLifetime p).peak ≤
    256 * (p.k + p.s + p.first + p.log + p.half + p.last + 16) :=
  gaussian_outer_setup_lifetime_peak_bound
#print axioms gaussian_outer_setup_lifetime_peak_bound

-- Independent complete literal G365.
example : ∀ (d t : ℕ),
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let p := (gaussianParameterScan d t).value
  let r := gaussianOuterSetupLifetime p
  r.previous = gaussianOuterSetupScan p ∧
  r.previous.value = gaussianOuterSetupReference p ∧
  r.previous.charge ≤ (2 : ℕ) ^ 20 * (k + s + v + 16) ∧
  r.peak ≤ (2 : ℕ) ^ 16 * (k + s + v + 16) ∧
  gaussianOuterSetupInputWords p + gaussianOuterSetupWord 2 ≤ r.peak ∧
  gaussianOuterSetupOutputWords r.previous.value ≤ r.peak :=
  gaussian_parameter_outer_setup_lifetime_certificate
#print axioms gaussian_parameter_outer_setup_lifetime_certificate

-- All ten actual observed phases are present; no extra old producer for values.
example (p : GaussianParameterValues) : (gaussianOuterSetupLifetime p).stages.length = 10 := rfl
example (p : GaussianParameterValues) : (gaussianOuterSetupLifetime p).previous.charge =
    (gaussianOuterSetupScan p).charge := rfl
example (p : GaussianParameterValues) : (gaussianOuterSetupLifetime p).previous.value =
    (gaussianOuterSetupScan p).value := rfl
-- Unread caller fields really stay outside this explicitly declared scope.
example (p : GaussianParameterValues) (v e : ℕ) :
    gaussianOuterSetupLifetime {p with v := v, exponent := e} = gaussianOuterSetupLifetime p := rfl
-- Zero precisions still write five one-words and retain input/output slot tags.
example :
    let p : GaussianParameterValues := {s := 0, k := 0, v := 0, first := 0, log := 0, half := 0, last := 0, exponent := 0}
    (gaussianOuterSetupLifetime p).peak = 38 := by decide
end Qatlib.Tests.QSPOuterSetupLifetimeRegression
