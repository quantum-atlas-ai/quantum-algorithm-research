module

public import QuantumAlgorithmResearch.NsdeWiener.SignedTriangularFixedBudget

import Mathlib.Tactic.NormNum

/-!
# Strict finite consumer for the signed triangular shell obstruction
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerSignedTriangularFixedBudgetRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Dyadic abscissa shells of the planar physical density accumulate a
constant residual-risk contribution each. The proxy and rejection budget remove the
uncertain shells, and the actual density entries supply the ordinate
witness on every retained label. -/
theorem planar_density_dyadic_risk_from_proxy
    {I : Type*} [Fintype I]
    (weight x y diagonal offDiagonal distance : I → ℝ)
    (good : Finset I) (band : I → ℕ) (levels : ℕ) (outer : ℝ)
    (density conditionalProbability proxyMse rejected residual : ℝ) (proxyMass : ℕ → ℝ)
    (hOuter : 0 < outer) (hWeight : ∀ i, 0 ≤ weight i)
    (hProbability : 0 ≤ conditionalProbability) (hResidual : 0 ≤ residual)
    (hCover : ∀ i ∈ good, band i < levels)
    (hCoordinates : ∀ i ∈ good,
      outer / (2 : ℝ) ^ band i ≤ x i ∧
      x i ≤ 2 * (outer / (2 : ℝ) ^ band i) ∧ |y i| ≤ 2 * (outer / (2 : ℝ) ^ band i))
    (hDistance : ∀ i, 0 ≤ distance i)
    (hDiagonal : ∀ i ∈ good,
      |diagonal i - (x i) ^ 2 / ((x i) ^ 2 + (y i) ^ 2)| ≤ 2 * distance i)
    (hOffDiagonal : ∀ i ∈ good,
      |offDiagonal i - x i * y i / ((x i) ^ 2 + (y i) ^ 2)| ≤ 2 * distance i)
    (hRiskEvent : ∀ i ∈ good,
      residual ≤ |x i * offDiagonal i / max (1 / 10) (diagonal i) - y i|)
    (hProxy : ∀ j < levels,
      density * (outer / (2 : ℝ) ^ j) ^ 2 - 4 * proxyMse / (outer / (2 : ℝ) ^ j) ^ 2 - rejected
        ≤ proxyMass j)
    (hCapture : ∀ j < levels,
      conditionalProbability * proxyMass j - proxyMse / (outer / (2 : ℝ) ^ j) ^ 2 ≤
        ∑ i ∈ good.filter (fun i => band i = j), weight i)
    (hRadiusBudget : ∀ j < levels,
      4 * (4 * conditionalProbability + 1) * proxyMse ≤
        conditionalProbability * density * (outer / (2 : ℝ) ^ j) ^ 4)
    (hRejectionBudget : ∀ j < levels, 2 * rejected ≤ density * (outer / (2 : ℝ) ^ j) ^ 2) :
    (levels : ℝ) * ((conditionalProbability * density / 4) * (residual / 120) ^ 2) ≤
      ∑ i, weight i * (distance i) ^ 2 := by
  let radius (j : ℕ) := outer / (2 : ℝ) ^ j
  have hRadius (j : ℕ) : 0 < radius j := div_pos hOuter (pow_pos (by norm_num) _)
  refine critical_shell_squared_risk_ge weight distance good band levels radius
    (conditionalProbability * density / 4) residual 120 hWeight (by norm_num) hResidual
    hCover (fun j _ => hRadius j) ?_ ?_
  · intro j hj
    exact critical_shell_effective_mass_with_rejection_ge (radius j) density conditionalProbability
      proxyMse rejected (proxyMass j) (∑ i ∈ good.filter (fun i => band i = j), weight i)
      (hRadius j) hProbability (hProxy j hj) (hCapture j hj) (hRadiusBudget j hj)
      (hRejectionBudget j hj)
  · intro i hi
    obtain ⟨hLower, hUpper, hOrdinate⟩ := hCoordinates i hi
    exact (hRiskEvent i hi).trans
      (planar_ordinate_shell_error_le (x i) (y i) (radius (band i))
        (diagonal i) (offDiagonal i) (distance i) (hRadius (band i)) hLower hUpper
        hOrdinate (hDistance i) (hDiagonal i hi) (hOffDiagonal i hi))

end QuantumAlgorithmResearchTests.NsdeWienerSignedTriangularFixedBudgetRegression
