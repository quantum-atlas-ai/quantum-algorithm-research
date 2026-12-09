import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshSampling
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SamplingTransport
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.NormTarget
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-!
# Actual forward sampling: the same program's success event and query ledger

The event mass is defined by the full compiled tensor state and actual projective
histories. Its equality with the iid law is proved by the full-record equivalence,
not supplied as a correctness field. Query counts refer to the very same located
instruction list. This closes the known direct-sampling baseline, not the open
question's finite-dimensional optimal rate or its Heisenberg branch.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation



/-- Actual full-history Born event mass, before any independence rewrite. -/
noncomputable def freshSamplingEventMass
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (j₀ : I) (U : Matrix I I ℂ) (L : ℕ)
    (E : (Fin L → Bool) → Prop) [DecidablePred E] : ℝ :=
  ∑ os ∈ Finset.univ.filter (fun os : FreshOutcomes L => E (freshOutcomeAt os)),
    ProjectiveHistoryMass (freshProjectiveHistory P L os)
      (ApplyGate (evaluateFresh U (1 : Matrix I I ℂ) (freshSamplingProgram I L))
        (Qatlib.Foundations.PureStateMath.Ket (freshZero j₀ L)))

/-- All records, including zero-mass ones, are re-indexed into the proven iid law. -/
theorem fresh_sampling_event_mass_eq
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (L : ℕ) (E : (Fin L → Bool) → Prop) [DecidablePred E] :
    freshSamplingEventMass P j₀ U L E = (invFreeBranchDist P j₀ hP U hU).probEvent E := by
  unfold freshSamplingEventMass
  simp_rw [fresh_sampling_history_prob P hP j₀ U hU L]
  unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent
  simp only [Finset.sum_filter]
  exact (freshOutcomesEquiv L).symm.sum_comp
    (fun ω => if E ω then (invFreeBranchDist P j₀ hP U hU).probOf ω else 0)

/-- The actual prepared and measured program estimates square-root amplitude. -/
theorem fresh_sampling_amplitude_success
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (α ε : ℝ) (hα : 0 < α)
    (ha : α ≤ Real.sqrt (invFreeAmplitude P j₀ U))
    (hε : 0 < ε) (hδ : α * ε < 1) :
    2 / 3 ≤ freshSamplingEventMass P j₀ U (invFreeSampleCount (α * ε))
      (fun ω => |Real.sqrt (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout ω) -
        Real.sqrt (invFreeAmplitude P j₀ U)| ≤ ε) := by
  rw [fresh_sampling_event_mass_eq P hP j₀ U hU]
  exact sampling_amplitude_success P hP j₀ U hU α ε hα ha hε hδ

/-- The same program has the explicit forward-query budget after rescaling accuracy. -/
theorem fresh_sampling_amplitude_queries
    (I : Type) (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) (hδ : α * ε ≤ 1) :
    (freshDataQueries (freshSamplingProgram I (invFreeSampleCount (α * ε))) : ℝ)
      ≤ 7 / (4 * (α * ε) ^ 2) := by
  rw [(fresh_sampling_counts I (invFreeSampleCount (α * ε))).1]
  exact sampling_amplitude_sample_count α ε hα hε hδ

/-- The original fixed-interior promises imply the probability-accuracy regime;
there is no additional `α * ε < 1` input promise in the final consumer. -/
theorem interior_probability_accuracy_lt_one
    (α β ε : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (hε : 0 < ε) (hwidth : ε < (β - α) / 4) : α * ε < 1 := by
  have hα1 : α < 1 := hαβ.trans hβ
  have hε1 : ε < 1 := by linarith
  have hmul : α * ε < ε := by nlinarith
  exact hmul.trans hε1

/-- One original-promise consumer, with success, queries and forward-only syntax
all belonging to the same actual fresh sampling program. -/
theorem interior_sampling_protocol
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (α β ε : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (ha : α ≤ Real.sqrt (invFreeAmplitude P j₀ U))
    (hε : 0 < ε) (hwidth : ε < (β - α) / 4) :
    (2 / 3 ≤ freshSamplingEventMass P j₀ U (invFreeSampleCount (α * ε))
      (fun ω => |Real.sqrt (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout ω) -
        Real.sqrt (invFreeAmplitude P j₀ U)| ≤ ε)) ∧
    ((freshDataQueries (freshSamplingProgram I (invFreeSampleCount (α * ε))) : ℝ)
      ≤ 7 / (4 * (α * ε) ^ 2)) ∧
    (∀ s ∈ freshSamplingProgram I (invFreeSampleCount (α * ε)),
      s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward) := by
  have hδ := interior_probability_accuracy_lt_one α β ε hα hαβ hβ hε hwidth
  exact ⟨fresh_sampling_amplitude_success P hP j₀ U hU α ε hα ha hε hδ,
    fresh_sampling_amplitude_queries I α ε hα hε hδ.le,
    fresh_sampling_forward_only I (invFreeSampleCount (α * ε))⟩

/-- The full history event is normalized as a physical probability law. -/
theorem fresh_sampling_total_mass
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (L : ℕ) :
    freshSamplingEventMass P j₀ U L (fun _ => True) = 1 := by
  rw [fresh_sampling_event_mass_eq P hP j₀ U hU]
  simpa [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent] using (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.sum_probOf (invFreeBranchDist P j₀ hP U hU) L)

/-- The original Hilbert 2-norm target is explicitly consumed by the actual
protocol, with its same-run success event, forward-query budget and syntax.
The upper endpoint promise is unnecessary for this stronger sampling result. -/
theorem interior_sampling_l2_protocol
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (α β ε : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (ha : α ≤ ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀)))‖)
    (hε : 0 < ε) (hwidth : ε < (β - α) / 4) :
    (2 / 3 ≤ freshSamplingEventMass P j₀ U (invFreeSampleCount (α * ε))
      (fun ω => |Real.sqrt (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout ω) -
        ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀)))‖| ≤ ε)) ∧
    ((freshDataQueries (freshSamplingProgram I (invFreeSampleCount (α * ε))) : ℝ)
      ≤ 7 / (4 * (α * ε) ^ 2)) ∧
    (∀ s ∈ freshSamplingProgram I (invFreeSampleCount (α * ε)),
      s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward) := by
  have hroot : α ≤ Real.sqrt (invFreeAmplitude P j₀ U) := by
    rw [sqrt_probability_eq_l2_amplitude P j₀ U]
    exact ha
  have h := interior_sampling_protocol P hP j₀ U hU α β ε hα hαβ hβ hroot hε hwidth
  simpa only [sqrt_probability_eq_l2_amplitude P j₀ U] using h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
