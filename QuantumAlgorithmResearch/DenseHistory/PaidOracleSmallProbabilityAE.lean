import Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation
import QuantumAlgorithmResearch.DenseHistory.SmallProbabilityAEBudget
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

/-!
Variance-dependent finite scheduling and rational decoding for the actual
unknown-token AE word. Public rational T,B,eps determine its counter and
decoder; the unknown actual amplitude or integral is never constructor data.
The exact matrix-macro AE output is used, so no unrelated native-output
perturbation receipt is imported. Physical native QFT/control/reflections,
multiple unknown sources and an original-history bias remain separate.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidOracleSmallProbabilityAE

open Matrix Qatlib
open scoped Classical BigOperators

variable {H : Type} [Fintype H] [DecidableEq H]

noncomputable def instructions (T B eps : ℚ) (Aword : List (AdjointStep H))
    (seed : H) (S : Finset H) :
    List (AdjointStep (Fin (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) × (Bool × H))) :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.instructions (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) Aword seed S

noncomputable def amplitude (U : Matrix H H ℂ) (Aword : List (AdjointStep H))
    (seed : H) (S : Finset H) : ℝ := MeasureProb (evaluate U Aword *ᵥ Ket seed) S

noncomputable def output (T B eps : ℚ) (U : Matrix H H ℂ)
    (Aword : List (AdjointStep H)) (seed : H) (S : Finset H) :
    QState (Fin (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) × (Bool × H)) :=
  evaluate (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.oracle (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) U)
    (instructions T B eps Aword seed S) *ᵥ
      Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.input (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps)
        (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid_pos T B eps) seed

theorem amplitude_bounds (U : Matrix H H ℂ) (Aword : List (AdjointStep H))
    (seed : H) (S : Finset H) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hw : WellFormedAdjointCircuit Aword) :
    0 ≤ amplitude U Aword seed S ∧ amplitude U Aword seed S ≤ 1 :=
  ⟨measureProb_nonneg _ _, measureProb_le_one
    (normalized_applyGate (hw.evaluate_unitary hU) (normalized_ket seed)) _⟩

/-- Finite rational output, centered at the SAME actually queried preparation.
The mass promise is analytic, not a probability read by the producer. -/
theorem success_actual_mass (T B eps : ℚ) (hT : 0 < T) (heps : 0 < eps)
    (U : Matrix H H ℂ) (Aword : List (AdjointStep H)) (seed : H) (S : Finset H)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hw : WellFormedAdjointCircuit Aword)
    (hpB : (T : ℝ) * amplitude U Aword seed S ≤ (B : ℝ)) :
    MeasureProb (output T B eps U Aword seed S)
      (Finset.univ.filter (fun z =>
        |(Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.decode T B eps z.1 : ℝ) - (T : ℝ) * amplitude U Aword seed S| ≤
          5*(eps : ℝ)/8)) ≥ 8/Real.pi^2 := by
  let M := Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps
  let k := Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits T eps
  let p := amplitude U Aword seed S
  let P : Fin M → Prop := fun z =>
    |(nativeAEDecode M k z : ℝ)-p| ≤
      PauliClockAEStatistics.bhmtRadius M p + ((2 : ℝ)⁻¹)^k
  have hl : MeasureProb (output T B eps U Aword seed S)
      (Finset.univ.filter (fun z => P z.1)) ≥ 8/Real.pi^2 := by
    change MeasureProb (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.output M
      (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid_pos T B eps) U Aword seed S)
      (Finset.univ.filter (fun z => P z.1)) ≥ _
    rw [Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.event_eq_aeLaw M
      (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.two_le_grid T B eps) U Aword seed S hU hw P]
    simpa only [P, p, amplitude, PauliClockAEStatistics.bhmtRadius,
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedAAState,ApplyGate] using
      native_ae_same_record_bhmt_success H M k
        (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.two_le_grid T B eps)
        (evaluate U Aword) seed S (hw.evaluate_unitary hU)
  apply hl.trans
  apply measureProb_mono
  intro z hz
  have hdev := (Finset.mem_filter.mp hz).2
  have hb := amplitude_bounds U Aword seed S hU hw
  have hs := Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.statistical_budget T B eps hT heps p hb.1 hb.2 hpB
  have ht : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change |((T * nativeAEDecode M k z.1 : ℚ) : ℝ) - (T : ℝ)*p| ≤ _
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left hdev ht).trans hs

/-- Conditional original-target bridge. A history consumer must derive its
own bias and mass bound; the bias is charged once at the actual Born center. -/
theorem success_to_center (T B eps : ℚ) (hT : 0 < T) (heps : 0 < eps)
    (U : Matrix H H ℂ) (Aword : List (AdjointStep H)) (seed : H) (S : Finset H)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hw : WellFormedAdjointCircuit Aword)
    (hpB : (T : ℝ)*amplitude U Aword seed S ≤ (B : ℝ))
    (mu : ℝ) (hbias : |(T : ℝ)*amplitude U Aword seed S - mu| ≤ (eps : ℝ)/4) :
    MeasureProb (output T B eps U Aword seed S)
      (Finset.univ.filter (fun z => |(Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.decode T B eps z.1 : ℝ)-mu| ≤ 7*(eps : ℝ)/8)) ≥
        8/Real.pi^2 := by
  apply (success_actual_mass T B eps hT heps U Aword seed S hU hw hpB).trans
  apply measureProb_mono
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have ht := abs_sub_le (Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.decode T B eps z.1 : ℝ) ((T : ℝ)*amplitude U Aword seed S) mu
  have hg := (Finset.mem_filter.mp hz).2
  linarith

theorem resources (T B eps : ℚ) (Aword : List (AdjointStep H)) (seed : H) (S : Finset H)
    (hw : WellFormedAdjointCircuit Aword) :
    WellFormedAdjointCircuit (instructions T B eps Aword seed S) ∧
      adjointQueryCount (instructions T B eps Aword seed S) =
        (2*Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps-1)*adjointQueryCount Aword ∧
      adjointGateCount (instructions T B eps Aword seed S) =
        (2*Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps-1)*adjointGateCount Aword +
          4*(Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps-1)+2 :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.resources _ (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid_pos T B eps)
    Aword seed S hw

end QuantumAlgorithmResearch.DenseHistory.PaidOracleSmallProbabilityAE
