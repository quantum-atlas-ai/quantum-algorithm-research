import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyContactLocator
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoisyContactLocatorRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial
open scoped BigOperators

-- Independent literal original-source type. No supplied net/minimum/location witness.
example : ∀ (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (H : ℂ → ℝ),
    xs.length = d + 1 → 1 ≤ m → m ≤ d →
    0 < κ → κ ≤ B → 0 < ρ → ρ ≤ 1 → 0 ≤ δ →
    P.natDegree ≤ d → ‖τ‖ = 1 →
    (∑ i : Fin (d + 1),
      ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ) →
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖z - τ‖ ^ (2 * m) * H z = 1) →
    (∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) ≤ H z ∧ H z ≤ (B : ℝ)) →
    (2 * ((∑ i : Fin (d + 1),
      (|(xs.getD i.val gzero).1| + |(xs.getD i.val gzero).2|)) + δ) + δ) * δ ≤
      κ * ρ ^ (2 * m) / 4 →
    let N := Nat.ceil (2 * B / (κ * ρ))
    let out := countedNoisyContactLocator xs κ B ρ
    out.gridSize = N ∧ out.sampleVisits = 4 * N + 2 ∧
      out.hornerCoefficientVisits = (d + 1) * (4 * N + 2) ∧
      ‖gaussianRatComplex out.selected‖ = 1 ∧
      ‖gaussianRatComplex out.selected - τ‖ < (ρ : ℝ) := by
  intro d m xs κ B ρ δ P τ H hlen hm hmd hκ hκB hρ hρ1 hδ hdegree hτ hdist hdef hH hbudget
  exact counted_noisy_contact_locator_polynomial_correct d m xs κ B ρ δ P τ H
    hlen hm hmd hκ hκB hρ hρ1 hδ hdegree hτ hdist hdef hH hbudget

-- Native rational scoring is the actual represented polynomial's signed defect.
example : ∀ (xs : List GaussianRat) (z : GaussianRat),
    (noisyNativeScore xs z : ℝ) =
      1 - ‖(dataPolynomial xs).eval (gaussianRatComplex z)‖ ^ 2 :=
  noisy_native_score_decode

example : ∀ (xs : List GaussianRat) (z : GaussianRat),
    gaussianRatComplex (countedNoisyHorner xs z).1 =
      (dataPolynomial xs).eval (gaussianRatComplex z) := counted_noisy_horner_decode

-- Derived coverage of the ACTUAL ordered finite list, including chart seams/poles.
example : ∀ (N : ℕ), 0 < N → ∀ (τ : ℂ), ‖τ‖ = 1 →
    ∃ a ∈ noisyCircleCandidates N,
      ‖gaussianRatComplex (noisyCirclePoint N a.1 a.2) - τ‖ ≤ 1 / (N : ℝ) :=
  noisy_circle_candidates_nearest

-- Independently bind the actual cached run to its minimum and same returned score.
example : ∀ (xs : List GaussianRat) (N : ℕ),
    (countedNoisyCircleGridScan xs N).selected ∈ noisyCirclePoints N ∧
    (countedNoisyCircleGridScan xs N).score =
      noisyNativeScore xs (countedNoisyCircleGridScan xs N).selected ∧
    ∀ z ∈ noisyCirclePoints N,
      (countedNoisyCircleGridScan xs N).score ≤ noisyNativeScore xs z :=
  noisy_circle_grid_scan_selection

example : ∀ (xs : List GaussianRat) (N : ℕ),
    (countedNoisyCircleGridScan xs N).sampleVisits = 4 * N + 2 ∧
    (countedNoisyCircleGridScan xs N).hornerCoefficientVisits = xs.length * (4 * N + 2) :=
  noisy_circle_grid_scan_counts

-- The interpretation allocates scored pairs only in the proof, not in execution.
example : ∀ (xs points : List GaussianRat),
    (countedNoisyScan xs points noisyCircleInitial).best =
      (points.map (fun z => (z, noisyNativeScore xs z))).argmin Prod.snd :=
  counted_noisy_scan_argmin

example : (countedNoisyScan [] [gzero, gone] noisyCircleInitial).best =
    some (gzero, 1) := by decide +kernel

example :
    let st := countedNoisyScan [gone, gzero] [gzero, gone, (0, 1)] noisyCircleInitial
    st.sampleVisits = 3 ∧ st.hornerCoefficientVisits = 6 := by decide +kernel

-- Kernel computations: a genuine contact, negative observations, and first ties.
example :
    let out := countedNoisyContactLocator [(1 / 2, 0), (1 / 2, 0)] (1 / 4) (1 / 4) (1 / 2)
    out.gridSize = 4 ∧ out.selected = (1, 0) ∧ out.score = 0 ∧
      out.sampleVisits = 18 ∧ out.hornerCoefficientVisits = 36 := by decide +kernel

example :
    let out := countedNoisyCircleGridScan [(513 / 1024, 0), (1 / 2, 0)] 4
    out.selected = (1, 0) ∧ out.score = -(2049 / 1048576) ∧
      out.sampleVisits = 18 ∧ out.hornerCoefficientVisits = 36 := by decide +kernel

-- This constant source intentionally lacks the contact promise: execution/tie test only.
example :
    let out := countedNoisyCircleGridScan [(3 / 2, 0)] 4
    out.selected = (0, -1) ∧ out.score = -(5 / 4) ∧
      out.sampleVisits = 18 ∧ out.hornerCoefficientVisits = 18 := by decide +kernel

#print axioms counted_noisy_contact_locator_polynomial_correct
#print axioms counted_noisy_contact_locator_correct
#print axioms noisy_circle_candidates_nearest
#print axioms noisy_native_score_decode
#print axioms counted_noisy_scan_argmin
end Qatlib.Tests.QSPNoisyContactLocatorRegression
