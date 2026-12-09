import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AccuracyTransport
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.InverseFreeAESamplingBoundOpti
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling

/-!
# The direct-sampling baseline for square-root amplitude

The paper's `invFreeAmplitude` is a Born probability, whereas this open question
asks for its square root. The fixed positive anchor `α` is charged in the
probability accuracy `α * ε` and in the sample budget. These results are about
the existing finite iid law; the actual fresh-register program is connected in
`FreshSampling` and its consumer, not assumed here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation



private theorem sample_event_mono {X : Type} [Fintype X] [DecidableEq X] {L : ℕ}
    (p : FinDist X) (E F : (Fin L → X) → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ ω, E ω → F ω) : p.probEvent E ≤ p.probEvent F := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω
  · intro ω _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (ω i)

/-- The empirical Bernoulli readout is a valid nonnegative probability report. -/
theorem sampling_readout_nonneg {L : ℕ} (ω : Fin L → Bool) :
    0 ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout ω := by
  unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro i _
    cases ω i <;> norm_num [invFreeReadout]
  · exact Nat.cast_nonneg L

/-- Probability-error success implies the required square-root amplitude success.
This is the known direct-sampling branch, not a new finite-dimensional optimum. -/
theorem sampling_amplitude_success
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P)
    (j₀ : I) (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (α ε : ℝ) (hα : 0 < α)
    (ha : α ≤ Real.sqrt (invFreeAmplitude P j₀ U))
    (hε : 0 < ε) (hδ : α * ε < 1) :
    2 / 3 ≤ (invFreeBranchDist P j₀ hP U hU).probEvent
      (fun ω : Fin (invFreeSampleCount (α * ε)) → Bool =>
        |Real.sqrt (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout ω) -
          Real.sqrt (invFreeAmplitude P j₀ U)| ≤ ε) := by
  have hδ0 : 0 < α * ε := mul_pos hα hε
  have hp0 : 0 ≤ invFreeAmplitude P j₀ U :=
    projectiveBranchMass_nonneg P true (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀))
  have hbase := inverseFreeAESamplingBound I P hP j₀ (α * ε) hδ0 hδ U hU
  apply hbase.trans
  apply sample_event_mono
  intro ω hω
  apply amplitude_error_of_probability_error
    (Real.sqrt (invFreeAmplitude P j₀ U)) (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout ω)
    α ε hα ha (sampling_readout_nonneg ω) hε.le
  simpa only [Real.sq_sqrt hp0] using hω

/-- The accuracy rescaling explicitly accounts for the positive anchor `α`.
This is a sample count, not by itself a whole-program query-count theorem. -/
theorem sampling_amplitude_sample_count
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) (hδ : α * ε ≤ 1) :
    (invFreeSampleCount (α * ε) : ℝ) ≤ 7 / (4 * (α * ε) ^ 2) :=
  inverseFreeAESamplingBound_query_count (α * ε) (mul_pos hα hε) hδ

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
