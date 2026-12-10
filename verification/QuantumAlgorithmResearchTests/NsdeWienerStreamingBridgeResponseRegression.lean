module

public import QuantumAlgorithmResearch.NsdeWiener.StreamingBridgeResponse

/-!
# Corrected forced-response state and affine output modes
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerStreamingBridgeResponseRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators InnerProductSpace

/-- For the two-state forced model, projecting the local state and
output innovations using the shared coarse observation gives the
correct cross covariance between a next-state row and an affine
output-mode row. -/
theorem forced_interval_corrected_cross_gram
    {O E : Type*} [Fintype O] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (observe : O → E) (hObserve : Orthonormal ℝ observe)
    (incoming stateNoise outputNoise : Fin 2 → E)
    (transfer outputRow : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    let stateKernel := (∑ d, transfer i d • incoming d) + stateNoise i
    let outputKernel := (∑ d, outputRow j d • incoming d) + outputNoise j
    let stateCorrected := (∑ d, transfer i d • coarseObservationResidual observe (incoming d)) +
      coarseObservationResidual observe (stateNoise i)
    let outputCorrected := (∑ d, outputRow j d • coarseObservationResidual observe (incoming d)) +
      coarseObservationResidual observe (outputNoise j)
    ⟪stateCorrected, outputCorrected⟫_ℝ = ⟪stateKernel, outputKernel⟫_ℝ -
      ∑ k, ⟪observe k, stateKernel⟫_ℝ * ⟪observe k, outputKernel⟫_ℝ := by
  simpa only [coarse_observation_residual_filter_row] using
    coarse_observation_residual_gram observe hObserve
      ((∑ d, transfer i d • incoming d) + stateNoise i)
      ((∑ d, outputRow j d • incoming d) + outputNoise j)

/-- For the two projected output modes on the interval, their
corrected energy trace is the raw trace minus the observed response
trace. This is the deterministic centering used by the quadratic
ordinate. -/
theorem forced_interval_centering_trace
    {O E : Type*} [Fintype O] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (observe : O → E) (hObserve : Orthonormal ℝ observe)
    (incoming outputNoise : Fin 2 → E) (outputRow : Fin 2 → Fin 2 → ℝ) :
    let raw (j : Fin 2) := (∑ d, outputRow j d • incoming d) + outputNoise j
    let corrected (j : Fin 2) :=
      (∑ d, outputRow j d • coarseObservationResidual observe (incoming d)) +
        coarseObservationResidual observe (outputNoise j)
    (∑ j, ⟪corrected j, corrected j⟫_ℝ) =
      (∑ j, ⟪raw j, raw j⟫_ℝ) - ∑ j, ∑ k, ⟪observe k, raw j⟫_ℝ ^ 2 := by
  dsimp only
  simp_rw [← coarse_observation_residual_filter_row, coarse_observation_residual_gram observe hObserve,
    ← pow_two, Finset.sum_sub_distrib]

end QuantumAlgorithmResearchTests.NsdeWienerStreamingBridgeResponseRegression
