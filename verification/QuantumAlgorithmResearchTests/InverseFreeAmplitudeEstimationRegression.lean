import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SamplingProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonShift
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalPinchingWord
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalTaylor
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FourSignPinching
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalAmplitude
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOverlap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.DyadicSchedule
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PhaseUnwrap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyForwardProgram
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyReadout
import Qatlib.Foundations.PureStateMath.ProjectionError.PaperFact51
import Qatlib.Foundations.FiniteProducts.Telescoping.PaperFact53
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false

open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation


-- Exact frozen G1 types, with all binders and no weakened hypotheses.
example (a b ε : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hε : 0 ≤ ε)
    (hclose : |b - a| ≤ ε) : |b ^ 2 - a ^ 2| ≤ 2 * ε :=
  probability_error_of_amplitude_error a b ε ha0 ha1 hb0 hb1 hε hclose

example (a q α ε : ℝ) (hα : 0 < α) (ha : α ≤ a)
    (hq : 0 ≤ q) (hε : 0 ≤ ε) (hclose : |q - a ^ 2| ≤ α * ε) :
    |Real.sqrt q - a| ≤ ε :=
  amplitude_error_of_probability_error a q α ε hα ha hq hε hclose

-- q need not be bounded by one in G1b: the type is not quietly narrowed.
example : |Real.sqrt (4 : ℝ) - 1| ≤ 3 := by
  apply amplitude_error_of_probability_error 1 4 1 3 <;> norm_num

-- Exact G2 type: sqrt of the Born probability, on the actual existing iid law.
example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P)
    (j₀ : I) (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (α ε : ℝ) (hα : 0 < α)
    (ha : α ≤ Real.sqrt (invFreeAmplitude P j₀ U))
    (hε : 0 < ε) (hδ : α * ε < 1) :
    2 / 3 ≤ (invFreeBranchDist P j₀ hP U hU).probEvent
      (fun ω : Fin (invFreeSampleCount (α * ε)) → Bool =>
        |Real.sqrt (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout ω) -
          Real.sqrt (invFreeAmplitude P j₀ U)| ≤ ε) :=
  sampling_amplitude_success P hP j₀ U hU α ε hα ha hε hδ

example (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) (hδ : α * ε ≤ 1) :
    (invFreeSampleCount (α * ε) : ℝ) ≤ 7 / (4 * (α * ε) ^ 2) :=
  sampling_amplitude_sample_count α ε hα hε hδ



-- Empty tuples and nonpositive edge cases remain covered by the encoding.
example : 0 ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout (fun i : Fin 0 => Fin.elim0 i) :=
  sampling_readout_nonneg _

example : (invFreeSampleCount ((1 : ℝ) * 1) : ℝ) ≤ 7 / (4 * ((1 : ℝ) * 1) ^ 2) :=
  sampling_amplitude_sample_count 1 1 (by norm_num) (by norm_num) (by norm_num)

example (L : ℕ) (ω : Fin L → Bool) : freshOutcomeAt (encodeFreshOutcomes L ω) = ω :=
  freshOutcomeAt_encode L ω

example (L : ℕ) (os : FreshOutcomes L) : encodeFreshOutcomes L (freshOutcomeAt os) = os :=
  encode_freshOutcomeAt L os

example (I : Type) (L : ℕ) :
    freshDataQueries (freshSamplingProgram I L) = L ∧
    freshInputQueries (freshSamplingProgram I L) = 0 ∧
    freshFixedGates (freshSamplingProgram I L) = 0 := fresh_sampling_counts I L

example (I : Type) (L : ℕ) :
    ∀ s ∈ freshSamplingProgram I L, s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward :=
  fresh_sampling_forward_only I L

example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (L : ℕ) (os : FreshOutcomes L) :
    ProjectiveHistoryMass (freshProjectiveHistory P L os)
      (ApplyGate (evaluateFresh U (1 : Matrix I I ℂ) (freshSamplingProgram I L))
        (Qatlib.Foundations.PureStateMath.Ket (freshZero j₀ L))) =
      (invFreeBranchDist P j₀ hP U hU).probOf (freshOutcomeAt os) :=
  fresh_sampling_history_prob P hP j₀ U hU L os

example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (L : ℕ) (E : (Fin L → Bool) → Prop) [DecidablePred E] :
    freshSamplingEventMass P j₀ U L E = (invFreeBranchDist P j₀ hP U hU).probEvent E :=
  fresh_sampling_event_mass_eq P hP j₀ U hU L E

example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (L : ℕ) :
    freshSamplingEventMass P j₀ U L (fun _ => True) = 1 :=
  fresh_sampling_total_mass P hP j₀ U hU L

example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (j₀ : I) (U : Matrix I I ℂ) :
    invFreeAmplitude P j₀ U =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀)))‖ ^ 2 :=
  probability_eq_l2_amplitude_sq P j₀ U

example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (j₀ : I) (U : Matrix I I ℂ) :
    Real.sqrt (invFreeAmplitude P j₀ U) =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀)))‖ :=
  sqrt_probability_eq_l2_amplitude P j₀ U

example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (α ε : ℝ) (hα : 0 < α)
    (ha : α ≤ Real.sqrt (invFreeAmplitude P j₀ U))
    (hε : 0 < ε) (hδ : α * ε < 1) :
    2 / 3 ≤ freshSamplingEventMass P j₀ U (invFreeSampleCount (α * ε))
      (fun ω => |Real.sqrt (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg invFreeReadout ω) -
        Real.sqrt (invFreeAmplitude P j₀ U)| ≤ ε) :=
  fresh_sampling_amplitude_success P hP j₀ U hU α ε hα ha hε hδ

example (I : Type) (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) (hδ : α * ε ≤ 1) :
    (freshDataQueries (freshSamplingProgram I (invFreeSampleCount (α * ε))) : ℝ)
      ≤ 7 / (4 * (α * ε) ^ 2) :=
  fresh_sampling_amplitude_queries I α ε hα hε hδ

-- Full same-run consumer targets the original Euclidean norm, not the bare Pi norm.
example {I : Type} [Fintype I] [DecidableEq I]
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
      s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward) :=
  interior_sampling_l2_protocol P hP j₀ U hU α β ε hα hαβ hβ ha hε hwidth

-- A real located forward preparation is unitary on the complete workspace.
example {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (L : ℕ) :
    evaluateFresh U (1 : Matrix I I ℂ) (freshSamplingProgram I L) ∈
      Matrix.unitaryGroup (FreshRegister I L) ℂ := by
  apply evaluateFresh_compile_unitary hU (Submonoid.one_mem _)
  intro c hc
  simp only [List.mem_singleton] at hc
  subst c
  trivial

example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P)
    (L : ℕ) (os : FreshOutcomes L) :
    ∀ h ∈ freshProjectiveHistory P L os, IsOrthogonalProjector h.1 :=
  freshHistory_valid hP L os

-- The 2-norm on (1,1) has square 2; the bare Pi norm would have square 1.
example : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (fun _ : Bool => (1 : ℂ))‖ ^ 2 = 2 := by
  rw [Qatlib.Concepts.BlockEncoding.Postselection.stateVector_norm_sq]
  norm_num [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

example : encodeFreshOutcomes 2 (fun i => i.val == 0) =
    (true, (false, PUnit.unit)) := rfl

example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    (poissonForwardShift N s).conjTranspose * poissonForwardShift N s =
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :=
  poissonForwardShift_isometry N s hs

example (N : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (poissonForwardShift N (-ρ)).conjTranspose * poissonForwardShift N ρ =
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        (2 * (ρ : ℂ) ^ 2) • emptyCounterProjector N :=
  poissonForwardShift_cross N ρ hρ0 hρ1

example : (poissonForwardShift 0 1).conjTranspose * poissonForwardShift 0 1 =
    (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  poissonForwardShift_isometry 0 1 (by norm_num)

example : (poissonForwardShift 0 (-1)).conjTranspose * poissonForwardShift 0 (-1) =
    (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  poissonForwardShift_isometry 0 (-1) (by norm_num)

example : (poissonForwardShift 0 0).conjTranspose * poissonForwardShift 0 0 =
    (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  poissonForwardShift_isometry 0 0 (by norm_num)

example : (poissonForwardShift 0 (-1)).conjTranspose * poissonForwardShift 0 1 =
    (1 : Matrix (Fin 1) (Fin 1) ℂ) - (2 * (1 : ℂ) ^ 2) • emptyCounterProjector 0 :=
  poissonForwardShift_cross 0 1 (by norm_num) (by norm_num)

example : (poissonForwardShift 1 (-(1 / 2))).conjTranspose * poissonForwardShift 1 (1 / 2) =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 * (1 / 2 : ℂ) ^ 2) • emptyCounterProjector 1 :=
by
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (poissonForwardShift_cross 1 (1 / 2) (by norm_num) (by norm_num))

example {I : Type} [Fintype I] [DecidableEq I]
    (U U0 G1 G2 G3 : Matrix I I ℂ) (n : ℕ) :
    evaluate U (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) =
      (localPinchingBlock U U0 G1 G2 G3) ^ n ∧
    adjointQueryCount (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) = 4 * n ∧
    adjointGateCount (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) = 10 * n ∧
    (∀ s ∈ repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n, s ≠ Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.backward) :=
  localPinchingWord_repeat_semantics_cost U U0 G1 G2 G3 n

example {I : Type} [Fintype I] [DecidableEq I]
    (U U0 G1 G2 G3 : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup I ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup I ℂ) (hG2 : G2 ∈ Matrix.unitaryGroup I ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup I ℂ) (n : ℕ) :
    evaluate U (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) ∈ Matrix.unitaryGroup I ℂ :=
  localPinchingWord_repeat_unitary U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3 n

example {I : Type} [Fintype I] [DecidableEq I] (U U0 G1 G2 G3 : Matrix I I ℂ) :
    evaluate U (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) 0) = 1 := by
  simpa using (localPinchingWord_repeat_semantics_cost U U0 G1 G2 G3 0).1

example {I : Type} [Fintype I] [DecidableEq I] (U U0 G1 G2 G3 : Matrix I I ℂ) :
    adjointQueryCount (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) 0) = 0 := by
  simpa using (localPinchingWord_repeat_semantics_cost U U0 G1 G2 G3 0).2.1

example {I : Type} [Fintype I] [DecidableEq I] (U U0 G1 G2 G3 : Matrix I I ℂ) :
    adjointQueryCount (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) 3) = 12 := by
  simpa using (localPinchingWord_repeat_semantics_cost U U0 G1 G2 G3 3).2.1

-- Exact G8 types, including the sharp quadratic denominator and full remainder.
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (hx : 0 < ‖x‖) (hy : ‖y‖ ≤ ‖x‖ / 2) :
    0 ≤ ‖x + y‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖ ∧
    ‖x + y‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖ ≤ ‖y‖ ^ 2 / ‖x‖ :=
  norm_add_linearization x y hx hy

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y r : E) (hx : 0 < ‖x‖) (hy : ‖y‖ ≤ ‖x‖ / 2) :
    |‖x + y + r‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖| ≤ ‖y‖ ^ 2 / ‖x‖ + ‖r‖ :=
  norm_add_linearization_with_remainder x y r hx hy

example (x y : EuclideanSpace ℂ (Fin 2)) (hx : 0 < ‖x‖) (hy : ‖y‖ ≤ ‖x‖ / 2) :
    0 ≤ ‖x + y‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖ ∧
    ‖x + y‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖ ≤ ‖y‖ ^ 2 / ‖x‖ :=
  norm_add_linearization x y hx hy

example :
    0 ≤ ‖(1 : ℂ) + Complex.I / 2‖ - ‖(1 : ℂ)‖ -
      (inner ℂ (1 : ℂ) (Complex.I / 2)).re / ‖(1 : ℂ)‖ ∧
    ‖(1 : ℂ) + Complex.I / 2‖ - ‖(1 : ℂ)‖ -
      (inner ℂ (1 : ℂ) (Complex.I / 2)).re / ‖(1 : ℂ)‖ ≤
      ‖Complex.I / 2‖ ^ 2 / ‖(1 : ℂ)‖ :=
  norm_add_linearization (1 : ℂ) (Complex.I / 2) (by norm_num) (by norm_num [norm_div])

-- Exact G9 matrix type: all physical projector assumptions and arbitrary H.
example {I : Type} [Fintype I] [DecidableEq I] (P Q H : Matrix I I ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    H + (1 - (2 : ℂ) • P) * H * (1 - (2 : ℂ) • P) +
      (1 - (2 : ℂ) • Q) * H * (1 - (2 : ℂ) • Q) +
      ((1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • Q)) * H *
        ((1 - (2 : ℂ) • Q) * (1 - (2 : ℂ) • P)) =
      (4 : ℂ) • (P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)) :=
  four_sign_pinching P Q H hPid hQid hPh hQh hPQ hQP

example {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ)
    (hPid : P * P = P) (hPh : P.conjTranspose = P) :
    (1 - (2 : ℂ) • P) ∈ Matrix.unitaryGroup I ℂ := sign_gate_unitary P hPid hPh

example : (1 - (2 : ℂ) • (1 : Matrix (Fin 0) (Fin 0) ℂ)) ∈
    Matrix.unitaryGroup (Fin 0) ℂ :=
  sign_gate_unitary 1 (by simp) (by simp)

example (H : Matrix (Fin 0) (Fin 0) ℂ) :
    H + H + H + H = (4 : ℂ) • H := by
  simpa using (four_sign_pinching (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 H
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))

-- Known signs, rather than arbitrary supplied G's, compile to the actual G7 word.
example {I : Type} [Fintype I] [DecidableEq I]
    (U U0 P Q : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup I ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q) (n : ℕ) :
    evaluate U (repeatAdjointWord
      (localPinchingWord U0 (1 - (2 : ℂ) • P) (1 - (2 : ℂ) • Q)
        ((1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • Q))) n) ∈ Matrix.unitaryGroup I ℂ := by
  have hP := sign_gate_unitary P hPid hPh
  have hQ := sign_gate_unitary Q hQid hQh
  exact localPinchingWord_repeat_unitary U U0 _ _ _ hU hU0 hP hQ
    ((Matrix.unitaryGroup I ℂ).mul_mem hP hQ) n

-- A concrete pair of known rank-one projectors supplies all three sign gates.
example (U U0 : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup Bool ℂ)
    (n : ℕ) :
    evaluate U (repeatAdjointWord
      (localPinchingWord U0 (1 - (2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket false))
        (1 - (2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket true))
        ((1 - (2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket false)) *
          (1 - (2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket true)))) n) ∈
      Matrix.unitaryGroup Bool ℂ := by
  have hP := isOrthogonalProjector_outerProduct (normalized_ket (false : Bool))
  have hQ := isOrthogonalProjector_outerProduct (normalized_ket (true : Bool))
  have hSP := sign_gate_unitary (outerProduct (Qatlib.Foundations.PureStateMath.Ket false)) hP.1 hP.2
  have hSQ := sign_gate_unitary (outerProduct (Qatlib.Foundations.PureStateMath.Ket true)) hQ.1 hQ.2
  exact localPinchingWord_repeat_unitary U U0 _ _ _ hU hU0 hSP hSQ
    ((Matrix.unitaryGroup Bool ℂ).mul_mem hSP hSQ) n

#print axioms norm_add_linearization
#print axioms norm_add_linearization_with_remainder
#print axioms four_sign_pinching
#print axioms sign_gate_unitary
#print axioms localPinchingWord_repeat_semantics_cost
#print axioms localPinchingWord_repeat_unitary
#print axioms poissonForwardShift_isometry
#print axioms poissonForwardShift_cross
#print axioms freshOutcomeAt_encode
#print axioms encode_freshOutcomeAt
#print axioms fresh_sampling_counts
#print axioms fresh_sampling_forward_only
#print axioms fresh_sampling_history_prob
#print axioms fresh_sampling_event_mass_eq
#print axioms fresh_sampling_total_mass
#print axioms fresh_sampling_amplitude_success
#print axioms fresh_sampling_amplitude_queries
#print axioms interior_sampling_l2_protocol
#print axioms probability_eq_l2_amplitude_sq
#print axioms sqrt_probability_eq_l2_amplitude
#print axioms probability_error_of_amplitude_error
#print axioms amplitude_error_of_probability_error
#print axioms sampling_amplitude_success
#print axioms sampling_amplitude_sample_count
