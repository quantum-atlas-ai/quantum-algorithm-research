import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PinchingExponentialError
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyPhysicalLaw
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.ProjectiveResidualLog
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.ProjectiveCalibration
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownGradientFrame
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownCalibrationProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalAmplitude
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOverlap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.DyadicSchedule
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PhaseUnwrap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyQueryBudget
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyForwardProgram
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyReadout
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyInstrument
import Qatlib.Foundations.PureStateMath.ProjectionError.PaperFact51
import Qatlib.Foundations.FiniteProducts.Telescoping.PaperFact53
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Foundations.FiniteProducts.Telescoping Qatlib.Foundations.PureStateMath.ProjectionError
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open Matrix QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

-- Exact actual matrix-gradient and projected-exponential types.
example {I : Type} [Fintype I] [DecidableEq I]
    (P U0 H : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I)
    (hP : IsOrthogonalProjector P) (hH : H.IsHermitian)
    (ha : 0 < localBaseAmplitude P U0 v) :
    (Matrix.trace (localAmplitudeGradient P U0 v * H)).re =
      (inner ℂ (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ v)))
        (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Complex.I • (P *ᵥ (U0 *ᵥ (H *ᵥ v)))))).re /
          localBaseAmplitude P U0 v := local_gradient_trace_eq P U0 H v hP hH ha

example (d : ℕ) (P U0 H : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hP : IsOrthogonalProjector P) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hH : H.IsHermitian) (hv : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector v‖ = 1)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : α / 2 ≤ localBaseAmplitude P U0 v)
    (hsmall : ‖H‖ ≤ localBaseAmplitude P U0 v / 2) :
    |‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ (NormedSpace.exp (Complex.I • H) *ᵥ v)))‖ -
      localBaseAmplitude P U0 v - (Matrix.trace (localAmplitudeGradient P U0 v * H)).re| ≤
        3 * ‖H‖ ^ 2 / α := local_amplitude_taylor d P U0 H v hP hU0 hH hv α hα0 hα1 ha hsmall

-- Paper results: normalized input is not a promise of the desired inequality.
example {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P)
    (ψ χ : Qatlib.Foundations.PureStateMath.QState I) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hχ : Qatlib.Foundations.PureStateMath.Normalized χ) :
    |‖toEuclidean_fromVec (P *ᵥ ψ)‖ - ‖toEuclidean_fromVec (P *ᵥ χ)‖| ^ 2 ≤
      2 * (1 - Complex.normSq (Qatlib.Foundations.PureStateMath.Inner ψ χ)) :=
  fact51_amplitude_error_sq_le_infidelity P hP ψ χ hψ hχ

example (k : ℕ) (a b : ℝ) :
    ((k : ℝ) + 1) * (a + b + (k : ℝ) + 1) *
      (∏ j ∈ Finset.range k, (a + (j : ℝ) + 1) * (b + (j : ℝ) + 1)) =
    (∏ j ∈ Finset.range (k + 1), (a + (j : ℝ) + 1) * (b + (j : ℝ) + 1)) -
    (∏ j ∈ Finset.range (k + 1), (a + (j : ℝ)) * (b + (j : ℝ))) :=
  fact53_product_telescoping k a b

example (a b : ℝ) : a + b + 1 = (a + 1) * (b + 1) - a * b := by
  simpa using fact53_product_telescoping 0 a b

example (P : Matrix Bool Bool ℂ) (hP : IsOrthogonalProjector P) :
    |‖toEuclidean_fromVec (P *ᵥ Qatlib.Foundations.PureStateMath.Ket false)‖ -
      ‖toEuclidean_fromVec (P *ᵥ Qatlib.Foundations.PureStateMath.Ket false)‖| ^ 2 ≤
      2 * (1 - Complex.normSq (Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket false))) :=
  fact51_amplitude_error_sq_le_infidelity P hP _ _ (normalized_ket _) (normalized_ket _)

-- Exact rectangular, changing-dimension Gram and concrete shift instances.
example {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A B : Matrix O I ℂ) (x y : EuclideanSpace ℂ I) :
    inner ℂ (A.toEuclideanLin x) (B.toEuclideanLin y) =
      inner ℂ x ((A.conjTranspose * B).toEuclideanLin y) := matrix_gram_inner A B x y

example (N : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x y : EuclideanSpace ℂ (Fin (N + 1))) :
    inner ℂ ((poissonForwardShift N (-ρ)).toEuclideanLin x)
      ((poissonForwardShift N ρ).toEuclideanLin y) =
    inner ℂ x y - (2 * (ρ : ℂ) ^ 2) *
      inner ℂ x ((emptyCounterProjector N).toEuclideanLin y) :=
  poissonForwardShift_inner N ρ hρ0 hρ1 x y

example {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hPid : P * P = P) (hPh : P.conjTranspose = P)
    (y : EuclideanSpace ℂ I) : ‖P.toEuclideanLin y‖ ≤ ‖y‖ :=
  matrix_projector_norm_le P hPid hPh y

example {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A B : Matrix O I ℂ) (P : Matrix I I ℂ) (ρ : ℝ)
    (hPid : P * P = P) (hPh : P.conjTranspose = P)
    (hcross : A.conjTranspose * B = (1 : Matrix I I ℂ) - (2 * (ρ : ℂ) ^ 2) • P)
    (x y : EuclideanSpace ℂ I) :
    ‖inner ℂ (A.toEuclideanLin x) (B.toEuclideanLin y) - inner ℂ x y‖ ≤
      2 * ρ ^ 2 * ‖x‖ * ‖y‖ := matrix_cross_overlap_error A B P ρ hPid hPh hcross x y

example (A B : Matrix (Fin 1) (Fin 0) ℂ) (x y : EuclideanSpace ℂ (Fin 0)) :
    inner ℂ (A.toEuclideanLin x) (B.toEuclideanLin y) =
      inner ℂ x ((A.conjTranspose * B).toEuclideanLin y) := matrix_gram_inner A B x y

-- The real program runs in chronological order, with the same measured query budget.
example {I : Type} [Fintype I] [DecidableEq I]
    (U U0 G1 G2 G3 : Matrix I I ℂ) (q : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState I) :
    Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi =
      ApplyGate ((localPinchingBlock U U0 G1 G2 G3) ^ q) psi ∧
    QueryCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 4 * q ∧
    GateCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 10 * q :=
  ramsey_forward_power_run_cost U U0 G1 G2 G3 q psi

example {I : Type} [Fintype I] [DecidableEq I] (ep em psi : Qatlib.Foundations.PureStateMath.QState I) (b : Bool) :
    (Matrix.trace (ramseyEffect ep em false b * outerProduct psi)).re =
      Qatlib.Foundations.PureStateMath.MeasureProb psi Finset.univ / 2 +
        (if b then (1 : ℝ) else -1) * (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi)).re ∧
    (Matrix.trace (ramseyEffect ep em true b * outerProduct psi)).re =
      Qatlib.Foundations.PureStateMath.MeasureProb psi Finset.univ / 2 +
        (if b then (1 : ℝ) else -1) * (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi)).im :=
  ramsey_effect_born_trace ep em psi b

example {I : Type} [Fintype I] [DecidableEq I] (ep em : Qatlib.Foundations.PureStateMath.QState I)
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) (axis : Bool) :
    (∀ b : Bool, (ramseyEffect ep em axis b).PosSemidef) ∧
      (∑ b : Bool, ramseyEffect ep em axis b) = 1 := ramsey_effects_valid ep em hp hm hpm axis

example {I : Type} [Fintype I] [DecidableEq I] (ep em : Qatlib.Foundations.PureStateMath.QState I)
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (theta : ℝ) (q : ℕ) :
    let psi := ramseyPhaseState ep em ((q : ℝ) * theta)
    Qatlib.Foundations.PureStateMath.Normalized psi ∧ ∀ b : Bool,
      (Matrix.trace (ramseyEffect ep em false b * outerProduct psi)).re =
        (1 + (if b then (1 : ℝ) else -1) * Real.cos ((q : ℝ) * theta)) / 2 ∧
      (Matrix.trace (ramseyEffect ep em true b * outerProduct psi)).re =
        (1 + (if b then (1 : ℝ) else -1) * Real.sin ((q : ℝ) * theta)) / 2 :=
  ramsey_ideal_xy_born ep em hp hm hpm theta q

-- A real two-dimensional frame and nonzero phase checks the Y sign.
example (theta : ℝ) (q : ℕ) :
    Qatlib.Foundations.PureStateMath.Normalized (ramseyPhaseState (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket true) ((q : ℝ) * theta)) ∧
    ∀ b : Bool,
      (Matrix.trace (ramseyEffect (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket true) false b *
        outerProduct (ramseyPhaseState (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket true) ((q : ℝ) * theta)))).re =
          (1 + (if b then (1 : ℝ) else -1) * Real.cos ((q : ℝ) * theta)) / 2 ∧
      (Matrix.trace (ramseyEffect (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket true) true b *
        outerProduct (ramseyPhaseState (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket true) ((q : ℝ) * theta)))).re =
          (1 + (if b then (1 : ℝ) else -1) * Real.sin ((q : ℝ) * theta)) / 2 :=
  ramsey_ideal_xy_born _ _ (normalized_ket _) (normalized_ket _)
    (by simp [inner_ket_ket]) theta q

example (L : ℕ) : (∑ j ∈ Finset.range (L + 1), (2 : ℕ) ^ j) + 1 = 2 ^ (L + 1) :=
  dyadic_geometric_sum L
example (L : ℕ) : dyadicWeightedSum L + L + 3 = 2 ^ (L + 2) := dyadic_weighted_sum_add L
example (L : ℕ) : dyadicWeightedSum L = 2 ^ (L + 2) - L - 3 := dyadic_weighted_sum L
example (L A B : ℕ) (shots : ℕ → ℕ)
    (hshots : ∀ j ≤ L, shots j ≤ A + B * (L + 1 - j)) :
    dyadicQueryCount L shots ≤ 16 * 2 ^ L * (A + 2 * B) :=
  dyadic_query_count_bound L A B shots hshots
example : dyadicWeightedSum 0 = 1 ∧ dyadicWeightedSum 3 = 26 := by decide

example (p q prev φ : ℝ) (k : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hclose : |q * prev - (φ + p * (k : ℝ))| < p / 2) :
    nearestPhaseLift p q prev φ = (φ + p * (k : ℝ)) / q :=
  nearest_phase_lift_eq_of_scaled_close p q prev φ k hp hq hclose
example (p q prev φ θ : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hprev : |prev - θ| ≤ p / (8 * q))
    (hphase : ∃ k : ℤ, |φ + p * (k : ℝ) - q * θ| ≤ p / 16) :
    |nearestPhaseLift p q prev φ - θ| ≤ p / (16 * q) :=
  nearest_phase_lift_accuracy p q prev φ θ hp hq hprev hphase
example (φ : ℕ → ℝ) (θ : ℝ) (L : ℕ) (hθ : |θ| ≤ Real.pi / 4)
    (hprincipal : -Real.pi ≤ φ 0 ∧ φ 0 < Real.pi)
    (hphase : ∀ j ≤ L, ∃ k : ℤ,
      |φ j + 2 * Real.pi * (k : ℝ) - (2 : ℝ) ^ j * θ| ≤ Real.pi / 8) :
    |dyadicPhaseUnwrap φ L - θ| ≤ Real.pi / (8 * (2 : ℝ) ^ L) :=
  dyadic_phase_unwrap_accuracy φ θ L hθ hprincipal hphase
example (c s : ℕ → ℝ) (θ : ℝ) (L : ℕ) (hθ : |θ| ≤ Real.pi / 4)
    (hphase : ∀ j ≤ L, ∃ k : ℤ,
      |ramseyAtan2 (c j) (s j) + 2 * Real.pi * (k : ℝ) - (2 : ℝ)^j * θ| ≤ Real.pi / 8) :
    |ramseyPhaseUnwrap c s L - θ| ≤ Real.pi / (8 * (2 : ℝ) ^ L) :=
  ramsey_phase_unwrap_accuracy c s θ L hθ hphase
example : nearestPhaseLift 2 1 0 1 = 1 := by norm_num [nearestPhaseLift, round_eq]
example : ramseyAtan2 0 0 = 0 := by
  change (if Complex.arg 0 = Real.pi then -Real.pi else Complex.arg 0) = 0
  simp [Ne.symm Real.pi_ne_zero]

example (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (dyadicQueryCount (ramseyFinalLevel ε)
      (ramseyShotCount (ramseyFinalLevel ε)) : ℝ) < 40000 / ε :=
  ramsey_fine_query_count ε hε0 hε1
example (ε : ℝ) (hε0 : 0 < ε) :
    Real.pi / (8 * ε) ≤ (2 : ℝ) ^ ramseyFinalLevel ε := ramsey_final_power_lower ε hε0
example (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (2 : ℝ) ^ ramseyFinalLevel ε < Real.pi / (4 * ε) :=
  ramsey_final_power_upper ε hε0 hε1

example (d : ℕ) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (axis b : Bool) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis)) (outerProduct psi) b =
      Qatlib.Foundations.PureStateMath.MeasureProb psi Finset.univ / 2 + (if b then (1 : ℝ) else -1) *
        (if axis then (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi)).im
          else (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi)).re) :=
  ramsey_instrument_born d ep em hp hm hpm axis b psi

example (d : ℕ) (U U0 G1 G2 G3 : Matrix (Fin d) (Fin d) ℂ)
    (ep em psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em)
    (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) (q : ℕ) (axis b : Bool) :
    let out := Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis)) (outerProduct out) b =
      Qatlib.Foundations.PureStateMath.MeasureProb out Finset.univ / 2 + (if b then (1 : ℝ) else -1) *
        (if axis then (Qatlib.Foundations.PureStateMath.Inner ep out * star (Qatlib.Foundations.PureStateMath.Inner em out)).im
          else (Qatlib.Foundations.PureStateMath.Inner ep out * star (Qatlib.Foundations.PureStateMath.Inner em out)).re) ∧
    QueryCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 4 * q :=
  ramsey_executed_instrument_and_queries d U U0 G1 G2 G3 ep em psi hp hm hpm q axis b

#print axioms ramsey_instrument_born
#print axioms ramsey_executed_instrument_and_queries
#print axioms ramsey_fine_query_count
#print axioms ramsey_final_power_lower
#print axioms ramsey_final_power_upper
#print axioms local_gradient_trace_eq
#print axioms local_amplitude_taylor
#print axioms fact51_amplitude_error_sq_le_infidelity
#print axioms fact53_product_telescoping
#print axioms matrix_gram_inner
#print axioms poissonForwardShift_inner
#print axioms matrix_projector_norm_le
#print axioms matrix_cross_overlap_error
#print axioms ramsey_forward_power_run_cost
#print axioms ramsey_effect_born_trace
#print axioms ramsey_effects_valid
#print axioms ramsey_ideal_xy_born
#print axioms dyadic_geometric_sum
#print axioms dyadic_weighted_sum_add
#print axioms dyadic_weighted_sum
#print axioms dyadic_query_count_bound
#print axioms nearest_phase_lift_eq_of_scaled_close
#print axioms nearest_phase_lift_accuracy
#print axioms dyadic_phase_unwrap_accuracy
#print axioms ramsey_phase_unwrap_accuracy


-- G15–G16: exact frozen complete types, including every physical hypothesis.
example
    (d : ℕ) (P Q H : Matrix (Fin d) (Fin d) ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hH : H.IsHermitian) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • P
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • Q
    let K := P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)
    ‖localPinchingBlock (NormedSpace.exp (Complex.I • H)) 1 GP GQ (GP * GQ) -
      NormedSpace.exp (Complex.I • ((4 : ℂ) • K))‖ ≤ 12 * ‖H‖ ^ 2 :=
  local_pinching_exponential_error d P Q H hPid hQid hPh hQh hPQ hQP hH

example
    (d : ℕ) (P Q H : Matrix (Fin d) (Fin d) ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hH : H.IsHermitian) (q : ℕ) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • P
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • Q
    let K := P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)
    ‖(localPinchingBlock (NormedSpace.exp (Complex.I • H)) 1 GP GQ (GP * GQ)) ^ q -
      NormedSpace.exp (Complex.I • ((4 * (q : ℂ)) • K))‖ ≤
      12 * (q : ℝ) * ‖H‖ ^ 2 :=
  local_pinching_exponential_power_error d P Q H hPid hQid hPh hQh hPQ hQP hH q

example
    (d : ℕ) (U U0 G1 G2 G3 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG2 : G2 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ep em psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em)
    (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) (q : ℕ) (axis : Bool) :
    let out := Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi
    let mass := fun b : Bool => instrumentProb
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis)) (outerProduct out) b
    (∀ b : Bool, 0 ≤ mass b) ∧ (∑ b : Bool, mass b) = 1 ∧
      QueryCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 4 * q ∧
      GateCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 10 * q :=
  ramsey_executed_probability_and_cost d U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3 ep em psi hp hm hpm hpsi q axis

-- Empty Hilbert register: the algebraic estimate remains well-defined.
example :
    ‖localPinchingBlock (NormedSpace.exp (Complex.I • (0 : Matrix (Fin 0) (Fin 0) ℂ)))
        1 (1 - (2 : ℂ) • 0) (1 - (2 : ℂ) • 0)
          ((1 - (2 : ℂ) • 0) * (1 - (2 : ℂ) • 0)) -
      NormedSpace.exp (Complex.I • ((4 : ℂ) •
        ((0 : Matrix (Fin 0) (Fin 0) ℂ) * 0 * 0 + 0 * 0 * 0 +
          (1 - 0 - 0) * 0 * (1 - 0 - 0))))‖ ≤ 0 := by
  simpa using local_pinching_exponential_error 0 0 0 0
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [Matrix.IsHermitian])

-- The same true instrument law supplies the fields of a finite distribution.
noncomputable def inverseFreePhysicalTestLaw (q : ℕ) (axis : Bool) : FinDist Bool := by
  let ep : Qatlib.Foundations.PureStateMath.QState (Fin 2) := Qatlib.Foundations.PureStateMath.Ket 0
  let em : Qatlib.Foundations.PureStateMath.QState (Fin 2) := Qatlib.Foundations.PureStateMath.Ket 1
  have hp : Qatlib.Foundations.PureStateMath.Normalized ep := normalized_ket _
  have hm : Qatlib.Foundations.PureStateMath.Normalized em := normalized_ket _
  have hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0 := by
    simpa using Qatlib.Foundations.PureStateMath.inner_ket_ket (0 : Fin 2) (1 : Fin 2)
  have h := ramsey_executed_probability_and_cost 2 1 1 1 1 1
    (Matrix.unitaryGroup _ _).one_mem (Matrix.unitaryGroup _ _).one_mem
    (Matrix.unitaryGroup _ _).one_mem (Matrix.unitaryGroup _ _).one_mem
    (Matrix.unitaryGroup _ _).one_mem ep em ep hp hm hpm hp q axis
  exact
    { prob := fun b =>
        instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
          (outerProduct (Run 1 (RepeatCircuit (ramseyForwardWord 1 1 1 1) q) ep)) b
      nonneg := h.1
      sum_one := h.2.1 }

example (q : ℕ) (axis : Bool) :
    (∑ b : Bool, (inverseFreePhysicalTestLaw q axis).prob b) = 1 :=
  (inverseFreePhysicalTestLaw q axis).sum_one

#print axioms local_pinching_exponential_error
#print axioms local_pinching_exponential_power_error
#print axioms ramsey_executed_probability_and_cost

namespace InverseFreeFreshRegression


-- G17: the frozen point-mass contract, with no independence or eigenvector premise.
example (d : ℕ) (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (n : ℕ) (q : Fin n → ℕ) (axis : Fin n → Bool) (omega : Fin n → Bool) :
    ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm q axis omega =
      ∏ i, instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm (axis i)))
        (outerProduct (Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) (q i))
          (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)))) (omega i) :=
  ramsey_fresh_mass_eq_product d U U0 G1 G2 G3 W zero ep em hp hm hpm n q axis omega

-- Empty batches still retain the unique empty physical history.
example (d : ℕ) (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (q : Fin 0 → ℕ) (axis omega : Fin 0 → Bool) :
    ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm q axis omega = 1 := by
  rw [ramsey_fresh_mass_eq_product]
  simp

-- Unequal literal powers, including q=0: three paid known preparations.
example :
    let cs := compileFreshFamily 3 (fun i =>
      ramseyPreparedTrial (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 1 1 (![0, 1, 3] i))
    freshDataQueries cs = 16 ∧ freshInputQueries cs = 0 ∧ freshFixedGates cs = 43 := by
  simpa [Fin.sum_univ_succ] using
    ramsey_fresh_counts (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 1 1 3 ![0, 1, 3]

private theorem orthogonal01 : Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 3)) = 0 := by
  simpa using inner_ket_ket (0 : Fin 3) (1 : Fin 3)

-- A valid whole-space measurement, not a two-dimensional compressed effect.
example (axis : Fin 2 → Bool) :
    let K := fun i => ramseyReadoutKraus (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 3))
      (normalized_ket _) (normalized_ket _) orthogonal01 (axis i)
    ∑ os, (freshFamilyKraus 2 K os).conjTranspose * freshFamilyKraus 2 K os = 1 :=
  ramsey_fresh_kraus_complete _ _ (normalized_ket _) (normalized_ket _) orthogonal01 2 axis

private theorem identity_run (q : ℕ) :
    Run (1 : Matrix (Fin 3) (Fin 3) ℂ) (RepeatCircuit (ramseyForwardWord 1 1 1 1) q)
      (ApplyGate 1 (Qatlib.Foundations.PureStateMath.Ket (2 : Fin 3))) = Qatlib.Foundations.PureStateMath.Ket 2 := by
  rw [(ramsey_forward_power_run_cost (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 1 1 q _).1]
  simp [localPinchingBlock, ApplyGate]

-- The entire state is in the complement: every X/Y readout still has mass 1/2.
private theorem leaked_readout (axis b : Bool) :
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 3))
      (normalized_ket _) (normalized_ket _) orthogonal01 axis)) (outerProduct (Qatlib.Foundations.PureStateMath.Ket 2)) b = 1 / 2 := by
  rw [ramsey_instrument_born, measureProb_univ (normalized_ket (2 : Fin 3))]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [inner_ket_ket, h12]

private theorem leaked_batch (n : ℕ) (q : Fin n → ℕ) (axis omega : Fin n → Bool) :
    ramseyFreshMass (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 1 1 1 2 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
      (normalized_ket _) (normalized_ket _) orthogonal01 q axis omega = (1 / 2 : ℝ)^n := by
  rw [ramsey_fresh_mass_eq_product]
  simp_rw [identity_run, leaked_readout]
  simp

example (omega : Fin 3 → Bool) :
    ramseyFreshMass (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 1 1 1 2 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
      (normalized_ket _) (normalized_ket _) orthogonal01 ![0, 1, 3] ![false, true, false]
      omega = 1 / 8 := by
  have h := leaked_batch 3 ![0, 1, 3] ![false, true, false] omega
  norm_num at h
  exact h

-- Normalization comes from physical hypotheses, even with leaked input and unequal trials.
example (n : ℕ) (q : Fin n → ℕ) (axis : Fin n → Bool) :
    (∑ omega, ramseyFreshMass (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 1 1 1 2 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
      (normalized_ket _) (normalized_ket _) orthogonal01 q axis omega) = 1 := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    (Matrix.unitaryGroup _ _).one_mem
  exact (ramseyFreshLaw 1 1 1 1 1 1 h1 h1 h1 h1 h1 h1 2 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
    (normalized_ket _) (normalized_ket _) orthogonal01 q axis).sum_one

open scoped Classical in
example (q : ℕ) (axis : Bool) (n : ℕ) (hn : 0 < n) :
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin n → Bool =>
      Real.sqrt (Real.log 6 / (2 * (n : ℝ))) ≤
        |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1 : ℝ) else 0) omega - 1 / 2|),
      ramseyFreshMass (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 1 1 1 2 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
        (normalized_ket _) (normalized_ket _) orthogonal01
        (fun _ => q) (fun _ => axis) omega) ≤ 1 / 3 := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    (Matrix.unitaryGroup _ _).one_mem
  have ht := ramsey_fresh_average_tail 1 1 1 1 1 1 h1 h1 h1 h1 h1 h1 2 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
    (normalized_ket _) (normalized_ket _) orthogonal01 q axis n (1 / 3) hn
    (by norm_num) (by norm_num)
  simpa only [ramseyOutcomeLaw, identity_run, leaked_readout,
    show (2 : ℝ) / (1 / 3) = 6 by norm_num] using ht

-- The actually compiled heterogeneous preparation is unitary on the entire workspace.
example (n : ℕ) (q : Fin n → ℕ) :
    evaluateFresh (1 : Matrix (Fin 3) (Fin 3) ℂ) 1
      (compileFreshFamily n (fun i => ramseyPreparedTrial 1 1 1 1 1 (q i))) ∈
        Matrix.unitaryGroup (FreshRegister (Fin 3) n) ℂ := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    (Matrix.unitaryGroup _ _).one_mem
  exact ramsey_fresh_program_unitary 1 1 1 1 1 1 h1 h1 h1 h1 h1 h1 n q

-- A pi global-phase change of the oracle cannot change the complete output law.
example (d : ℕ) (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (n : ℕ) (q : Fin n → ℕ) (axis omega : Fin n → Bool) :
    ramseyFreshMass (-U) U0 G1 G2 G3 W zero ep em hp hm hpm q axis omega =
      ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm q axis omega := by
  have hb : localPinchingBlock (-U) U0 G1 G2 G3 = localPinchingBlock U U0 G1 G2 G3 := by
    simp [localPinchingBlock]
  have hr (k : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
      Run (-U) (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) k) psi =
        Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) k) psi := by
    rw [(ramsey_forward_power_run_cost (-U) U0 G1 G2 G3 k psi).1,
      (ramsey_forward_power_run_cost U U0 G1 G2 G3 k psi).1, hb]
  rw [ramsey_fresh_mass_eq_product, ramsey_fresh_mass_eq_product]
  simp_rw [hr]

#print axioms ramseyPreparedTrial_valid
#print axioms ramsey_fresh_program_unitary
#print axioms compileFreshFamily_counts
#print axioms evaluateFreshFamily_unitary
#print axioms freshFamilyKraus_complete
#print axioms freshFamilyMass_eq_prod
#print axioms ramseyPreparedTrial_run
#print axioms ramseyPreparedTrial_forward_only
#print axioms ramsey_fresh_mass_eq_product
#print axioms ramsey_fresh_kraus_complete
#print axioms ramsey_fresh_counts
#print axioms ramseyFreshLaw
#print axioms ramsey_fresh_average_tail
#print axioms ramsey_fresh_bounded_differences_tail

end InverseFreeFreshRegression

namespace InverseFreeScheduledRegression

open scoped Classical

-- Exact G18 angle type, with no wrapped-angle assumption supplied.
example (c s theta : ℝ) (hc : |c - Real.cos theta| ≤ 1 / 8)
    (hs : |s - Real.sin theta| ≤ 1 / 8) :
    ∃ k : ℤ, |ramseyAtan2 c s + 2 * Real.pi * (k : ℝ) - theta| ≤ Real.pi / 8 :=
  ramsey_atan2_accuracy c s theta hc hs

-- The negative-real-axis convention must still allow the correct integer lift.
example : ∃ k : ℤ,
    |ramseyAtan2 (-1) 0 + 2 * Real.pi * (k : ℝ) - Real.pi| ≤ Real.pi / 8 :=
  ramsey_atan2_accuracy (-1) 0 Real.pi (by simp) (by simp)

-- A rational orthonormal frame tilted out of the first two coordinates.
private noncomputable def framePlus : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![(1197 / 2005 : ℂ), 4 / 5, 120 / 2005]
private noncomputable def frameMinus : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![(1596 / 2005 : ℂ), -3 / 5, 160 / 2005]
private noncomputable def frameComplement : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![(-40 / 401 : ℂ), 0, 399 / 401]

private theorem frame_plus_normalized : Qatlib.Foundations.PureStateMath.Normalized framePlus := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, framePlus, Fin.sum_univ_succ, norm_div]
private theorem frame_minus_normalized : Qatlib.Foundations.PureStateMath.Normalized frameMinus := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, frameMinus, Fin.sum_univ_succ, norm_div]
private theorem frame_orthogonal : Qatlib.Foundations.PureStateMath.Inner framePlus frameMinus = 0 := by
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, framePlus, frameMinus, Fin.sum_univ_succ, map_ofNat]

private theorem frame_complement_data : Qatlib.Foundations.PureStateMath.Normalized frameComplement ∧
    Qatlib.Foundations.PureStateMath.Inner framePlus frameComplement = 0 ∧ Qatlib.Foundations.PureStateMath.Inner frameMinus frameComplement = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Qatlib.Foundations.PureStateMath.Normalized, Qatlib.Foundations.PureStateMath.Inner, dotProduct, framePlus, frameMinus, frameComplement,
      Fin.sum_univ_succ, norm_div, map_ofNat]

-- The actual known input has nonzero mass in the complementary direction.
example : Complex.normSq (Qatlib.Foundations.PureStateMath.Inner frameComplement (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))) = 1600 / 160801 := by
  norm_num [Complex.normSq_apply, Qatlib.Foundations.PureStateMath.Inner, dotProduct, frameComplement,
    Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_succ, map_ofNat]

private theorem identity_unitary :
    (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup _ _).one_mem

private theorem identity_run (q : ℕ) :
    Run (1 : Matrix (Fin 3) (Fin 3) ℂ) (RepeatCircuit (ramseyForwardWord 1 1 1 1) q)
      (ApplyGate 1 (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))) = Qatlib.Foundations.PureStateMath.Ket 0 := by
  rw [(ramsey_forward_power_run_cost (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 1 1 q _).1]
  simp [localPinchingBlock, ApplyGate]

private theorem tilted_readout (axis : Bool) :
    2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM framePlus frameMinus
      frame_plus_normalized frame_minus_normalized frame_orthogonal axis))
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))) true - 1 =
      if axis then 0 else 3820824 / 4020025 := by
  rw [ramsey_instrument_born, measureProb_univ (normalized_ket (0 : Fin 3))]
  cases axis <;> norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, framePlus, frameMinus,
    Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_succ, map_ofNat]

private theorem tilted_block_mean (L : ℕ) (b : RamseyScheduleBlock L) :
    2 * (ramseyScheduleBlockLaw 1 1 1 1 1 1 identity_unitary identity_unitary
      identity_unitary identity_unitary identity_unitary identity_unitary 0 framePlus frameMinus
        frame_plus_normalized frame_minus_normalized frame_orthogonal L b).prob true - 1 =
      if b.2 then 0 else 3820824 / 4020025 := by
  change 2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM framePlus frameMinus
    frame_plus_normalized frame_minus_normalized frame_orthogonal b.2))
      (outerProduct (Run 1 (RepeatCircuit (ramseyForwardWord 1 1 1 1) (2 ^ b.1.val))
        (ApplyGate 1 (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))))) true - 1 = _
  rw [identity_run]
  exact tilted_readout b.2

-- The signal-bias hypothesis is proved from an actual leaked state, not supplied.
private theorem tilted_signal (L : ℕ) (b : RamseyScheduleBlock L) :
    |(2 * (ramseyScheduleBlockLaw 1 1 1 1 1 1 identity_unitary identity_unitary
      identity_unitary identity_unitary identity_unitary identity_unitary 0 framePlus frameMinus
        frame_plus_normalized frame_minus_normalized frame_orthogonal L b).prob true - 1) -
      (if b.2 then Real.sin ((2 : ℝ)^b.1.val * 0) else Real.cos ((2 : ℝ)^b.1.val * 0))| ≤ 1 / 16 := by
  rw [tilted_block_mean]
  rcases b with ⟨j, axis⟩
  cases axis <;> norm_num

example (L : ℕ) :
    23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |ramseyScheduledEstimate L omega - 0| ≤ Real.pi / (8 * (2 : ℝ)^L)),
      ramseyScheduledMass 1 1 1 1 1 1 0 framePlus frameMinus
        frame_plus_normalized frame_minus_normalized frame_orthogonal L omega :=
  ramsey_scheduled_phase_success 1 1 1 1 1 1 identity_unitary identity_unitary
    identity_unitary identity_unitary identity_unitary identity_unitary 0 framePlus frameMinus
    frame_plus_normalized frame_minus_normalized frame_orthogonal L 0
    (by rw [abs_zero]; positivity) (tilted_signal L)

example (epsilon : ℝ) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4) :
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
      |ramseyScheduledEstimate (ramseyFinalLevel epsilon) omega - 0| ≤ epsilon),
      ramseyScheduledMass 1 1 1 1 1 1 0 framePlus frameMinus frame_plus_normalized
        frame_minus_normalized frame_orthogonal (ramseyFinalLevel epsilon) omega) ∧
      (freshDataQueries (ramseyScheduledProgram (d := 3) 1 1 1 1 1 (ramseyFinalLevel epsilon)) : ℝ) <
        40000 / epsilon :=
  ramsey_scheduled_fine_success_and_queries 1 1 1 1 1 1 identity_unitary identity_unitary
    identity_unitary identity_unitary identity_unitary identity_unitary 0 framePlus frameMinus
    frame_plus_normalized frame_minus_normalized frame_orthogonal epsilon 0 he0 he1
    (by rw [abs_zero]; positivity) (tilted_signal _)

-- Postprocessing remains total outside the scheduled levels and on every observed record.
example (L : ℕ) (omega : RamseyScheduleRecord L) (axis : Bool) :
    ramseyScheduleMean L omega axis (L + 1) = 0 := by simp [ramseyScheduleMean]
example (L : ℕ) (omega : RamseyScheduleRecord L) :
    (ramseyScheduleRecordsEquiv L).symm (ramseyScheduleRecordsEquiv L omega) = omega :=
  (ramseyScheduleRecordsEquiv L).symm_apply_apply omega

#print axioms ramsey_atan2_accuracy
#print axioms ramsey_quadrature_unwrap_accuracy
#print axioms ramsey_shot_radius
#print axioms ramsey_stage_failure_sum
#print axioms ramsey_shots_success
#print axioms ramsey_scheduled_queries
#print axioms ramsey_scheduled_program_unitary
#print axioms ramsey_scheduled_mass_product
#print axioms ramsey_scheduled_mass_sum
#print axioms ramsey_scheduled_all_good
#print axioms ramsey_scheduled_phase_success
#print axioms ramsey_scheduled_fine_success_and_queries

section CompleteConditionalType
variable {d : ℕ} (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG2 : G2 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)

example (L : ℕ) (theta : ℝ) (htheta : |theta| ≤ Real.pi / 4)
    (hsignal : ∀ b : RamseyScheduleBlock L,
      |(2 * (ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
        zero ep em hp hm hpm L b).prob true - 1) -
          (if b.2 then Real.sin ((2 : ℝ)^b.1.val * theta)
            else Real.cos ((2 : ℝ)^b.1.val * theta))| ≤ 1 / 16) :
    23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |ramseyScheduledEstimate L omega - theta| ≤ Real.pi / (8 * (2 : ℝ)^L)),
      ramseyScheduledMass U U0 G1 G2 G3 W zero ep em hp hm hpm L omega :=
  ramsey_scheduled_phase_success U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
    zero ep em hp hm hpm L theta htheta hsignal

example (L : ℕ) : freshDataQueries (ramseyScheduledProgram U0 G1 G2 G3 W L) =
    dyadicQueryCount L (ramseyShotCount L) := ramsey_scheduled_queries U0 G1 G2 G3 W L

example (L : ℕ) :
    ∀ s ∈ ramseyScheduledProgram U0 G1 G2 G3 W L,
      s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward ∨ ∃ V, s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.gate V :=
  ramsey_scheduled_forward_only U0 G1 G2 G3 W L

#print axioms compileFreshFamily_source
#print axioms ramsey_scheduled_forward_only
end CompleteConditionalType
end InverseFreeScheduledRegression

namespace InverseFreeCalibratedRegression


-- Arbitrary unit-modulus phases, both axes and outcomes, including leaked or raw inputs.
example (d : ℕ) (ep em psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (z : ℂ) (hz : ‖z‖ = 1) (axis b : Bool) :
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct (z • psi)) b =
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct psi) b := ramsey_instrument_phase_invariant d ep em psi hp hm hpm z hz axis b

example (d : ℕ) (ep em psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) (hphi : Qatlib.Foundations.PureStateMath.Normalized phi) (axis : Bool) :
    |(2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct psi) true - 1) -
      (2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct phi) true - 1)| ≤ 4 * ‖toEuclidean_fromVec (psi - phi)‖ :=
  ramsey_signed_mean_stability d ep em psi phi hp hm hpm hpsi hphi axis

-- The ideal action is proved from the generator, not supplied as an exponential equation.
example (d : ℕ) (K : Matrix (Fin d) (Fin d) ℂ) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d)) (lp lm t : ℝ)
    (hp : K *ᵥ ep = (lp : ℂ) • ep) (hm : K *ᵥ em = (lm : ℂ) • em) :
    NormedSpace.exp (Complex.I • ((t : ℂ) • K)) *ᵥ ramseyPhaseState ep em 0 =
      Complex.exp (((t * lm : ℝ) : ℂ) * Complex.I) •
        ramseyPhaseState ep em (t * (lp - lm)) :=
  pinching_exponential_phase_state d K ep em lp lm t hp hm

open scoped Classical in
-- Full source-level type check prevents section notation from hiding the spectral hypotheses.
example (d : ℕ) (U U0 P Q H W : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hH : H.IsHermitian)
    (z : ℂ) (hz : ‖z‖ = 1) (hres : U0.conjTranspose * U = z • NormedSpace.exp (Complex.I • H))
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) (lp lm : ℝ)
    (hkp : (P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)) *ᵥ ep = (lp : ℂ) • ep)
    (hkm : (P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)) *ᵥ em = (lm : ℂ) • em)
    (hprep : ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero) = ramseyPhaseState ep em 0)
    (epsilon : ℝ) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (htheta : |4 * (lp - lm)| ≤ Real.pi / 4)
    (hsmall : (2 : ℝ)^ramseyFinalLevel epsilon * ‖H‖^2 ≤ 1 / 768) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • P
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • Q
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
        |ramseyScheduledEstimate (ramseyFinalLevel epsilon) omega - 4 * (lp - lm)| ≤ epsilon),
      ramseyScheduledMass U U0 GP GQ (GP * GQ) W zero ep em hp hm hpm
        (ramseyFinalLevel epsilon) omega) ∧
    (freshDataQueries (ramseyScheduledProgram U0 GP GQ (GP * GQ) W
      (ramseyFinalLevel epsilon)) : ℝ) < 40000 / epsilon :=
  ramsey_calibrated_fine_success_and_queries U U0 P Q H W hU hU0 hW hPid hQid hPh hQh hPQ hQP hH
    z hz hres zero ep em hp hm hpm lp lm hkp hkm hprep epsilon he0 he1 htheta hsmall

#print axioms ramsey_instrument_phase_invariant
#print axioms ramsey_signed_mean_stability
#print axioms ramsey_signed_signal_error
#print axioms localPinchingBlock_of_projective_residual
#print axioms pinching_exponential_phase_state
#print axioms local_pinching_calibrated_power_error
#print axioms ramsey_calibrated_mean_bias
#print axioms ramsey_calibrated_fine_success_and_queries

end InverseFreeCalibratedRegression

namespace InverseFreeCoupledRegression

open scoped Classical

private noncomputable def swap02 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]
private noncomputable def swap12 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 1; 0, 1, 0]
private noncomputable def coupledBase : Matrix (Fin 3) (Fin 3) ℂ := swap02 + (2 : ℂ) • swap12
private noncomputable def plusProjector : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, 0]
private noncomputable def minusProjector : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 1, 0]
private noncomputable def invSqrtTwo : ℂ := (Real.sqrt 2 : ℂ)⁻¹
private noncomputable def preparePlus : Matrix (Fin 3) (Fin 3) ℂ :=
  !![invSqrtTwo, invSqrtTwo, 0; invSqrtTwo, -invSqrtTwo, 0; 0, 0, 1]

private theorem swaps_unitary : swap02 ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    swap12 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  constructor <;> rw [Matrix.mem_unitaryGroup_iff'] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [swap02, swap12, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_apply]

private theorem coupled_hermitian : coupledBase.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coupledBase, swap02, swap12, Matrix.conjTranspose_apply]

private theorem coupled_norm : ‖coupledBase‖ ≤ 3 := by
  have hs := l2_norm_unitary_le_one swaps_unitary.1
  have ht := l2_norm_unitary_le_one swaps_unitary.2
  have ha := norm_add_le swap02 ((2 : ℂ) • swap12)
  rw [norm_smul] at ha
  norm_num at ha
  exact ha.trans (by linarith)

private theorem inv_two_sq : invSqrtTwo * invSqrtTwo = (1 / 2 : ℂ) := by
  have hh : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [invSqrtTwo, ← mul_inv, ← pow_two, hh]
  norm_num

private theorem prepare_unitary : preparePlus ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hs : preparePlus.conjTranspose = preparePlus := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [preparePlus, invSqrtTwo, Matrix.conjTranspose_apply]
  rw [Matrix.mem_unitaryGroup_iff', show star preparePlus = preparePlus from hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [preparePlus, Matrix.mul_apply, Fin.sum_univ_succ, inv_two_sq]

private theorem prepare_input : ApplyGate preparePlus (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) =
    ramseyPhaseState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1) 0 := by
  funext i
  fin_cases i <;> simp [ApplyGate, preparePlus, ramseyPhaseState, Qatlib.Foundations.PureStateMath.Ket,
    Matrix.mulVec, dotProduct, invSqrtTwo]

private theorem frame_orthogonal : Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) (Qatlib.Foundations.PureStateMath.Ket 1) = 0 := by
  simpa using Qatlib.Foundations.PureStateMath.inner_ket_ket (0 : Fin 3) (1 : Fin 3)

private theorem plus_eq_outer : plusProjector = outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [plusProjector, outerProduct_apply, Qatlib.Foundations.PureStateMath.Ket, Matrix.diagonal]
private theorem minus_eq_outer : minusProjector = outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [minusProjector, outerProduct_apply, Qatlib.Foundations.PureStateMath.Ket, Matrix.diagonal]

private theorem projectors_valid : IsOrthogonalProjector plusProjector ∧
    IsOrthogonalProjector minusProjector ∧ plusProjector * minusProjector = 0 ∧
    minusProjector * plusProjector = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [plus_eq_outer]; exact isOrthogonalProjector_outerProduct (normalized_ket _)
  · rw [minus_eq_outer]; exact isOrthogonalProjector_outerProduct (normalized_ket _)
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [plusProjector, minusProjector, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [plusProjector, minusProjector, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ]

private noncomputable def coupledHamiltonian (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (t : ℂ) • coupledBase
private theorem coupledHamiltonian_hermitian (t : ℝ) : (coupledHamiltonian t).IsHermitian := by
  change ((t : ℂ) • coupledBase).conjTranspose = (t : ℂ) • coupledBase
  rw [Matrix.conjTranspose_smul, coupled_hermitian.eq]
  simp

end InverseFreeCoupledRegression

namespace InverseFreeCoupledRegression

open scoped Classical

private theorem coupled_eigen (t : ℝ) :
    let H := coupledHamiltonian t
    let K := plusProjector * H * plusProjector + minusProjector * H * minusProjector +
      (1 - plusProjector - minusProjector) * H * (1 - plusProjector - minusProjector)
    K *ᵥ Qatlib.Foundations.PureStateMath.Ket 0 = ((2 * t : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket 0 ∧ K *ᵥ Qatlib.Foundations.PureStateMath.Ket 1 = (t : ℂ) • Qatlib.Foundations.PureStateMath.Ket 1 := by
  have h01 : minusProjector *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3) = 0 := by
    ext i; fin_cases i <;> simp [minusProjector, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec_diagonal]
  have h10 : plusProjector *ᵥ Qatlib.Foundations.PureStateMath.Ket (1 : Fin 3) = 0 := by
    ext i; fin_cases i <;> simp [plusProjector, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec_diagonal]
  have hp := pinching_rank_one_action 3 (coupledHamiltonian t) minusProjector (Qatlib.Foundations.PureStateMath.Ket 0)
    (normalized_ket _) h01 (coupledHamiltonian_hermitian t)
  have hm := pinching_rank_one_action 3 (coupledHamiltonian t) plusProjector (Qatlib.Foundations.PureStateMath.Ket 1)
    (normalized_ket _) h10 (coupledHamiltonian_hermitian t)
  dsimp only at hp hm ⊢
  rw [← plus_eq_outer] at hp
  rw [← minus_eq_outer] at hm
  have hr : (1 : Matrix (Fin 3) (Fin 3) ℂ) - minusProjector - plusProjector =
      1 - plusProjector - minusProjector := by abel
  rw [hr, add_comm (minusProjector * coupledHamiltonian t * minusProjector)
    (plusProjector * coupledHamiltonian t * plusProjector)] at hm
  have hv0 : (Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) (coupledHamiltonian t *ᵥ Qatlib.Foundations.PureStateMath.Ket 0)).re = 2 * t := by
    simp [Qatlib.Foundations.PureStateMath.Inner, Qatlib.Foundations.PureStateMath.Ket, coupledHamiltonian, coupledBase,
      swap02, swap12, Matrix.mulVec, dotProduct, mul_comm]
  have hv1 : (Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 3)) (coupledHamiltonian t *ᵥ Qatlib.Foundations.PureStateMath.Ket 1)).re = t := by
    simp [Qatlib.Foundations.PureStateMath.Inner, Qatlib.Foundations.PureStateMath.Ket, coupledHamiltonian, coupledBase,
      swap02, swap12, Matrix.mulVec, dotProduct]
  exact ⟨by simpa only [hv0] using hp, by simpa only [hv1] using hm⟩

private noncomputable def coupledScale (L : ℕ) : ℝ := 1 / (1024 * Real.sqrt ((2 : ℝ)^L))
private theorem coupled_scale_bounds (L : ℕ) :
    0 < coupledScale L ∧ coupledScale L ≤ 1 / 1024 ∧
      (2 : ℝ)^L * (coupledScale L)^2 = 1 / 1024^2 := by
  have hr : 0 < (2 : ℝ)^L := by positivity
  have hr1 : 1 ≤ (2 : ℝ)^L := one_le_pow₀ (by norm_num)
  have hs1 : 1 ≤ Real.sqrt ((2 : ℝ)^L) := by
    nlinarith [Real.sq_sqrt hr.le, Real.sqrt_nonneg ((2 : ℝ)^L)]
  refine ⟨by unfold coupledScale; positivity, ?_, ?_⟩
  · unfold coupledScale
    apply (div_le_iff₀ (by positivity : 0 < 1024 * Real.sqrt ((2 : ℝ)^L))).mpr
    nlinarith
  · unfold coupledScale
    rw [div_pow, mul_pow, Real.sq_sqrt hr.le]
    field_simp

private theorem coupled_small (L : ℕ) :
    (2 : ℝ)^L * ‖coupledHamiltonian (coupledScale L)‖^2 ≤ 1 / 768 := by
  let t := coupledScale L
  obtain ⟨ht0, _, hrt⟩ := coupled_scale_bounds L
  have hn : ‖coupledHamiltonian t‖ ≤ 3 * t := by
    rw [coupledHamiltonian, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    nlinarith [coupled_norm]
  have hs : ‖coupledHamiltonian t‖^2 ≤ 9 * t^2 := by
    nlinarith [norm_nonneg (coupledHamiltonian t)]
  calc
    _ ≤ (2 : ℝ)^L * (9 * t^2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 9 * ((2 : ℝ)^L * t^2) := by ring
    _ = 9 / 1024^2 := by rw [hrt]; ring
    _ ≤ 1 / 768 := by norm_num

private noncomputable def coupledOracle (z : ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  z • NormedSpace.exp (Complex.I • coupledHamiltonian t)

private theorem coupledOracle_unitary (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) :
    coupledOracle z t ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hE : NormedSpace.exp (Complex.I • coupledHamiltonian t) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    have he : NormedSpace.exp (Complex.I • coupledHamiltonian t) =
        HamiltonianEvolution (coupledHamiltonian t) (-1) := by simp [HamiltonianEvolution]
    rw [he]
    exact hamiltonianEvolution_unitary (coupledHamiltonian_hermitian t) (-1)
  have hr : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hzu : z ∈ unitary ℂ := by
    change star z * z = 1 ∧ z * star z = 1
    exact ⟨by rw [mul_comm]; exact hr, hr⟩
  exact Unitary.smul_mem ⟨z, hzu⟩ hE

end InverseFreeCoupledRegression

namespace InverseFreeCoupledRegression

open scoped Classical

-- Both forbidden-by-a-2D-only-test couplings are genuinely nonzero at every chosen scale.
example (L : ℕ) : (coupledHamiltonian (coupledScale L)) 0 2 ≠ 0 ∧
    (coupledHamiltonian (coupledScale L)) 1 2 ≠ 0 := by
  have ht : (coupledScale L : ℂ) ≠ 0 := by exact_mod_cast (coupled_scale_bounds L).1.ne'
  simp [coupledHamiltonian, coupledBase, swap02, swap12, ht]

-- No statistical-success, signal-bias, spectral, or smallness certificate is supplied here.
example (epsilon : ℝ) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (z : ℂ) (hz : ‖z‖ = 1) :
    let L := ramseyFinalLevel epsilon
    let t := coupledScale L
    let GP := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • plusProjector
    let GQ := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • minusProjector
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
        |ramseyScheduledEstimate L omega - 4 * t| ≤ epsilon),
      ramseyScheduledMass (coupledOracle z t) 1 GP GQ (GP * GQ) preparePlus 0
        (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1) (normalized_ket _) (normalized_ket _) frame_orthogonal L omega) ∧
    (freshDataQueries (ramseyScheduledProgram 1 GP GQ (GP * GQ) preparePlus L) : ℝ) <
      40000 / epsilon := by
  dsimp only
  let L := ramseyFinalLevel epsilon
  let t := coupledScale L
  obtain ⟨hP, hQ, hPQ, hQP⟩ := projectors_valid
  have htheta : |4 * (2 * t - t)| ≤ Real.pi / 4 := by
    have ht0 := (coupled_scale_bounds L).1
    have ht1 := (coupled_scale_bounds L).2.1
    rw [show 2 * t - t = t by ring, abs_of_pos (by dsimp [t]; positivity)]
    nlinarith [Real.pi_gt_three]
  have hh := ramsey_calibrated_fine_success_and_queries (coupledOracle z t) 1
    plusProjector minusProjector (coupledHamiltonian t) preparePlus
    (coupledOracle_unitary z hz t) (Matrix.unitaryGroup _ _).one_mem prepare_unitary
    hP.1 hQ.1 hP.2 hQ.2 hPQ hQP (coupledHamiltonian_hermitian t) z hz
    (by simp [coupledOracle]) 0 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1) (normalized_ket _) (normalized_ket _) frame_orthogonal
    (2 * t) t (coupled_eigen t).1 (coupled_eigen t).2 prepare_input epsilon he0 he1 htheta
    (coupled_small L)
  simpa only [show 2 * t - t = t by ring] using hh

#print axioms pinching_rank_one_action
#print axioms coupled_eigen
#print axioms coupled_small
#print axioms coupledOracle_unitary

end InverseFreeCoupledRegression

namespace InverseFreeCalibratedBoundaryRegression

-- Arbitrary global phase, zero residual, any q; d=0 and q=0 are included algebraically.
example (d q : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(localPinchingBlock (z • (1 : Matrix (Fin d) (Fin d) ℂ)) 1 1 1 1)^q -
      (z^4)^q • (1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 0 := by
  simpa using local_pinching_calibrated_power_error d (z • 1) 1 0 0 0 z hz
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [Matrix.IsHermitian]) q

end InverseFreeCalibratedBoundaryRegression

namespace InverseFreeCoupledRegression

-- In the high-resolution regime the target phase exceeds the requested tolerance:
-- returning zero is not already an accurate estimator of these nonzero coupled examples.
example (epsilon : ℝ) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 65536) :
    epsilon < 4 * coupledScale (ramseyFinalLevel epsilon) := by
  let L := ramseyFinalLevel epsilon
  let t := coupledScale L
  have hequarter : epsilon < 1 / 4 := by linarith
  have hpower : (2 : ℝ)^L < 1 / epsilon := by
    apply (ramsey_final_power_upper epsilon he0 hequarter).trans
    apply (div_lt_div_iff₀ (by positivity : 0 < 4 * epsilon) he0).mpr
    nlinarith [Real.pi_lt_four]
  have hre : (2 : ℝ)^L * epsilon < 1 := (lt_div_iff₀ he0).mp hpower
  have ht0 := (coupled_scale_bounds L).1
  have hrt := (coupled_scale_bounds L).2.2
  by_contra h
  have hc : 4 * t ≤ epsilon := le_of_not_gt h
  have hs : 16 * t^2 ≤ epsilon^2 := by nlinarith
  have hs2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2 : ℝ)^L)
  have heq : (2 : ℝ)^L * (16 * t^2) = 1 / 65536 := by
    calc
      _ = 16 * ((2 : ℝ)^L * t^2) := by ring
      _ = _ := by rw [hrt]; norm_num
  rw [heq] at hs2
  have hp := mul_lt_mul_of_pos_right hre he0
  nlinarith

end InverseFreeCoupledRegression

namespace InverseFreeAmplitudeReportRegression

example : localAmplitudeReport (1 / 2) 1 (-8) = 0 := by norm_num [localAmplitudeReport]
example : localAmplitudeReport (1 / 2) 1 8 = 1 := by norm_num [localAmplitudeReport]
example (a0 g t : ℝ) : 0 ≤ localAmplitudeReport a0 g t ∧ localAmplitudeReport a0 g t ≤ 1 :=
  localAmplitudeReport_mem a0 g t

-- Full deterministic contract: the target is the original Hilbert amplitude, not phase.
example (d : ℕ) (P U U0 H : Matrix (Fin d) (Fin d) ℂ) (v ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hP : IsOrthogonalProjector P) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hH : H.IsHermitian) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hres : U0.conjTranspose * U = z • NormedSpace.exp (Complex.I • H))
    (g : ℝ)
    (hgrad : localAmplitudeGradient P U0 v = (g : ℂ) • (outerProduct ep - outerProduct em))
    (alpha : ℝ) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (hbase : alpha / 2 ≤ localBaseAmplitude P U0 v)
    (hsmall : ‖H‖ ≤ localBaseAmplitude P U0 v / 2) (thetaHat : ℝ) :
    |localAmplitudeReport (localBaseAmplitude P U0 v) g thetaHat - localBaseAmplitude P U v| ≤
      |g| * |thetaHat - 4 * ((Qatlib.Foundations.PureStateMath.Inner ep (H *ᵥ ep)).re - (Qatlib.Foundations.PureStateMath.Inner em (H *ᵥ em)).re)| / 4 +
        3 * ‖H‖ ^ 2 / alpha :=
  local_amplitude_report_error d P U U0 H v ep em hP hU hU0 hH hv z hz hres
    g hgrad alpha ha0 ha1 hbase hsmall thetaHat

#print axioms local_amplitude_report_error
#print axioms local_amplitude_projective_residual
#print axioms local_frame_expectation_bound
end InverseFreeAmplitudeReportRegression

namespace InverseFreeCoupledRegression

open scoped Classical

private noncomputable def targetProjection : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 2, Complex.I / 2, 0; -Complex.I / 2, 1 / 2, 0; 0, 0, 0]
private noncomputable def amplitudeAnchor : Qatlib.Foundations.PureStateMath.QState (Fin 3) :=
  ![((Real.sqrt 2)⁻¹ : ℝ), ((Real.sqrt 2)⁻¹ : ℝ), 0]
private noncomputable def gradientScale : ℝ := (Real.sqrt 2)⁻¹ / 2

private theorem target_projection_valid : IsOrthogonalProjector targetProjection := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [targetProjection, Matrix.mul_apply, Fin.sum_univ_succ]
      <;> ring_nf <;> norm_num [Complex.I_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [targetProjection, Matrix.conjTranspose_apply]

private theorem amplitude_anchor_prepared :
    ApplyGate preparePlus (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) = amplitudeAnchor := by
  rw [prepare_input]
  ext i
  fin_cases i <;> simp [ramseyPhaseState, amplitudeAnchor, Qatlib.Foundations.PureStateMath.Ket]

private theorem amplitude_anchor_normalized : Qatlib.Foundations.PureStateMath.Normalized amplitudeAnchor := by
  rw [← amplitude_anchor_prepared]
  exact normalized_applyGate prepare_unitary (normalized_ket _)

private theorem amplitude_base : localBaseAmplitude targetProjection 1 amplitudeAnchor =
    (Real.sqrt 2)⁻¹ := by
  have hn : (localBaseAmplitude targetProjection 1 amplitudeAnchor)^2 = ((Real.sqrt 2)⁻¹)^2 := by
    change ‖toEuclidean_fromVec (targetProjection *ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ amplitudeAnchor))‖^2 = _
    rw [norm_toEuclidean_sq_eq_re_inner]
    norm_num [Qatlib.Foundations.PureStateMath.Inner, targetProjection, amplitudeAnchor, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im, map_ofNat]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hp : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have hnorm : 0 ≤ localBaseAmplitude targetProjection 1 amplitudeAnchor := norm_nonneg _
  nlinarith

private theorem gradient_vector : localGradientVector targetProjection 1 amplitudeAnchor =
    ![(1 + Complex.I) / 2, (1 - Complex.I) / 2, 0] := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  unfold localGradientVector
  rw [amplitude_base]
  ext i
  fin_cases i <;> simp [targetProjection, amplitudeAnchor] <;> field_simp
  ring

private theorem amplitude_gradient_frame :
    localAmplitudeGradient targetProjection 1 amplitudeAnchor =
      (gradientScale : ℂ) • (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) - outerProduct (Qatlib.Foundations.PureStateMath.Ket 1)) := by
  unfold localAmplitudeGradient
  rw [gradient_vector]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [amplitudeAnchor, gradientScale, outerProduct_apply, Matrix.vecMulVec,
      Qatlib.Foundations.PureStateMath.Ket, Matrix.smul_apply, Matrix.sub_apply, map_ofNat]
    <;> ring_nf <;> (simp [Complex.I_sq]; ring)

private theorem amplitude_known_bounds :
    (1 / 2 : ℝ) / 2 ≤ localBaseAmplitude targetProjection 1 amplitudeAnchor ∧
      |gradientScale| ≤ 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  rw [amplitude_base]
  constructor
  · rw [← one_div (Real.sqrt 2)]
    apply (le_div_iff₀ hp).mpr
    nlinarith
  · rw [gradientScale, abs_of_pos (by positivity)]
    have hh : (Real.sqrt 2)⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr (by nlinarith)
    linarith

private theorem amplitude_coupled_small (epsilon : ℝ) (he0 : 0 < epsilon) :
    ‖coupledHamiltonian (coupledScale (ramseyFinalLevel epsilon))‖^2 ≤
      (1 / 2 : ℝ)^2 * epsilon / 768 := by
  let L := ramseyFinalLevel epsilon
  let t := coupledScale L
  have ht0 := (coupled_scale_bounds L).1
  have hn : ‖coupledHamiltonian t‖ ≤ 3 * t := by
    rw [coupledHamiltonian, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    nlinarith [coupled_norm]
  have hs : ‖coupledHamiltonian t‖^2 ≤ 9 * t^2 := by
    nlinarith [norm_nonneg (coupledHamiltonian t)]
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2 : ℝ)^L)
  have ht := (coupled_scale_bounds L).2.2
  have he := (div_le_iff₀ (by positivity : 0 < 8 * epsilon)).mp
    (ramsey_final_power_lower epsilon he0)
  change ‖coupledHamiltonian t‖^2 ≤ (1 / 2 : ℝ)^2 * epsilon / 768
  by_contra hbad
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hbad) (by positivity : 0 < (2 : ℝ)^L)
  nlinarith [Real.pi_gt_three]

-- Arbitrary unit-modulus global phase, coupled three-dimensional dynamics,
-- and an original amplitude target with a genuinely produced known gradient.
example (z : ℂ) (hz : ‖z‖ = 1) (epsilon : ℝ)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4) :
    let L := ramseyFinalLevel epsilon
    let t := coupledScale L
    let GP := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))
    let GQ := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 3))
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |ramseyAmplitudeEstimate targetProjection 1 amplitudeAnchor gradientScale L omega -
        localBaseAmplitude targetProjection (coupledOracle z t) amplitudeAnchor| ≤ epsilon),
      ramseyScheduledMass (coupledOracle z t) 1 GP GQ (GP * GQ) preparePlus 0 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
        (normalized_ket _) (normalized_ket _) frame_orthogonal L omega) ∧
      (freshDataQueries (ramseyScheduledProgram 1 GP GQ (GP * GQ) preparePlus L) : ℝ) <
        40000 / epsilon := by
  dsimp only
  exact ramsey_calibrated_amplitude_success_and_queries 3 targetProjection
    (coupledOracle z (coupledScale (ramseyFinalLevel epsilon))) 1
    (coupledHamiltonian (coupledScale (ramseyFinalLevel epsilon))) preparePlus
    amplitudeAnchor (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1) target_projection_valid
    (coupledOracle_unitary z hz _) (Matrix.unitaryGroup _ _).one_mem prepare_unitary
    (coupledHamiltonian_hermitian _) amplitude_anchor_normalized
    (normalized_ket _) (normalized_ket _) frame_orthogonal z hz
    (by simp [coupledOracle]) 0 prepare_input gradientScale amplitude_known_bounds.2
    amplitude_gradient_frame (1 / 2) epsilon (by norm_num) (by norm_num)
    amplitude_known_bounds.1 he0 he1 (amplitude_coupled_small epsilon he0)

#print axioms amplitude_gradient_frame
#print axioms ramsey_calibrated_amplitude_success_and_queries
end InverseFreeCoupledRegression

namespace InverseFreeAmplitudeReportRegression

open scoped Classical

-- Bind every physical, geometric, precision, and output condition of G20.
example (d : ℕ) (Pi U U0 H W : Matrix (Fin d) (Fin d) ℂ) (v ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hH : H.IsHermitian) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hres : U0.conjTranspose * U = z • NormedSpace.exp (Complex.I • H))
    (zero : Fin d) (hprep : ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero) = ramseyPhaseState ep em 0)
    (g : ℝ) (hg : |g| ≤ 1)
    (hgrad : localAmplitudeGradient Pi U0 v = (g : ℂ) • (outerProduct ep - outerProduct em))
    (alpha epsilon : ℝ) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (hbase : alpha / 2 ≤ localBaseAmplitude Pi U0 v)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (hsmall : ‖H‖^2 ≤ alpha^2 * epsilon / 768) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • outerProduct ep
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • outerProduct em
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
        |ramseyAmplitudeEstimate Pi U0 v g (ramseyFinalLevel epsilon) omega -
          localBaseAmplitude Pi U v| ≤ epsilon),
      ramseyScheduledMass U U0 GP GQ (GP * GQ) W zero ep em hp hm hpm
        (ramseyFinalLevel epsilon) omega) ∧
      (freshDataQueries (ramseyScheduledProgram U0 GP GQ (GP * GQ) W
        (ramseyFinalLevel epsilon)) : ℝ) < 40000 / epsilon :=
  ramsey_calibrated_amplitude_success_and_queries d Pi U U0 H W v ep em hPi hU hU0 hW
    hH hv hp hm hpm z hz hres zero hprep g hg hgrad alpha epsilon ha0 ha1 hbase he0 he1 hsmall

end InverseFreeAmplitudeReportRegression

namespace InverseFreeResidualLogRegression

-- The complete proof works for all finite dimensions, including the empty one.
example (d : ℕ) (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hclose : ‖V - 1‖ < 2) :
    ∃ H : Matrix (Fin d) (Fin d) ℂ,
      H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = V ∧
        ‖H‖ ≤ 2 * ‖V - 1‖ :=
  phase_centered_unitary_log d V hV hclose

example (d : ℕ) :
    ∃ H : Matrix (Fin d) (Fin d) ℂ,
      H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = 1 ∧
        ‖H‖ ≤ 2 * ‖(1 : Matrix (Fin d) (Fin d) ℂ) - 1‖ :=
  phase_centered_unitary_log d 1 (Matrix.unitaryGroup _ _).one_mem (by simp)

#print axioms phase_centered_unitary_log

end InverseFreeResidualLogRegression

namespace InverseFreeProjectiveCalibrationRegression

open scoped Classical

-- Complete type, including the empty finite dimension and arbitrary phase witness.
example (d : ℕ) (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (delta : ℝ) (hd : delta < 2)
    (hclose : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ delta) :
    ∃ (z : ℂ) (H : Matrix (Fin d) (Fin d) ℂ),
      ‖z‖ = 1 ∧ H.IsHermitian ∧
      U0.conjTranspose * U = z • NormedSpace.exp (Complex.I • H) ∧
      ‖H‖ ≤ 2 * delta :=
  projective_unitary_log d U U0 hU hU0 delta hd hclose

example (d : ℕ) (Pi U U0 : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (z : ℂ) (hz : ‖z‖ = 1) :
    |localBaseAmplitude Pi U v - localBaseAmplitude Pi U0 v| ≤ ‖U - z • U0‖ :=
  local_amplitude_projective_lipschitz d Pi U U0 v hPi hv z hz

example (d : ℕ) (Pi U U0 W : Matrix (Fin d) (Fin d) ℂ) (v ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (zero : Fin d) (hprep : ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero) = ramseyPhaseState ep em 0)
    (g : ℝ) (hg : |g| ≤ 1)
    (hgrad : localAmplitudeGradient Pi U0 v = (g : ℂ) • (outerProduct ep - outerProduct em))
    (alpha epsilon : ℝ) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (htarget : alpha ≤ localBaseAmplitude Pi U v)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (hclose : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ alpha * Real.sqrt epsilon / 64) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • outerProduct ep
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • outerProduct em
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
        |ramseyAmplitudeEstimate Pi U0 v g (ramseyFinalLevel epsilon) omega -
          localBaseAmplitude Pi U v| ≤ epsilon),
      ramseyScheduledMass U U0 GP GQ (GP * GQ) W zero ep em hp hm hpm
        (ramseyFinalLevel epsilon) omega) ∧
      (freshDataQueries (ramseyScheduledProgram U0 GP GQ (GP * GQ) W
        (ramseyFinalLevel epsilon)) : ℝ) < 40000 / epsilon :=
  ramsey_projective_amplitude_success_and_queries d Pi U U0 W v ep em hPi hU hU0 hW
    hv hp hm hpm zero hprep g hg hgrad alpha epsilon ha0 ha1 htarget he0 he1 hclose

example : ∃ (z : ℂ) (H : Matrix (Fin 0) (Fin 0) ℂ),
    ‖z‖ = 1 ∧ H.IsHermitian ∧
    (1 : Matrix (Fin 0) (Fin 0) ℂ).conjTranspose * 1 = z • NormedSpace.exp (Complex.I • H) ∧
    ‖H‖ ≤ 0 := by
  have he : ‖(1 : Matrix (Fin 0) (Fin 0) ℂ) - Complex.I • 1‖ ≤ (0 : ℝ) := by
    rw [show (1 : Matrix (Fin 0) (Fin 0) ℂ) - Complex.I • 1 = 0 from Subsingleton.elim _ _]
    simp
  simpa using projective_unitary_log 0 1 1 (Matrix.unitaryGroup _ _).one_mem
    (Matrix.unitaryGroup _ _).one_mem 0 (by norm_num) ⟨Complex.I, by simp, he⟩

#print axioms projective_unitary_log
#print axioms local_amplitude_projective_lipschitz
#print axioms ramsey_projective_amplitude_success_and_queries
end InverseFreeProjectiveCalibrationRegression

namespace InverseFreeCoupledRegression

open scoped Classical

-- Zero projective error, arbitrary gauge, and nonidentity known frame U0.
example (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ (w : ℂ) (H : Matrix (Fin 3) (Fin 3) ℂ),
      ‖w‖ = 1 ∧ H.IsHermitian ∧
      preparePlus.conjTranspose * (coupledOracle z 0 * preparePlus) =
        w • NormedSpace.exp (Complex.I • H) ∧ ‖H‖ ≤ 0 := by
  simpa using projective_unitary_log 3 (coupledOracle z 0 * preparePlus) preparePlus
    ((Matrix.unitaryGroup _ _).mul_mem (coupledOracle_unitary z hz 0) prepare_unitary)
    prepare_unitary 0 (by norm_num) ⟨z, hz, by simp [coupledOracle, coupledHamiltonian]⟩

private noncomputable def projectiveScale (epsilon : ℝ) : ℝ := Real.sqrt epsilon / 1024

private theorem coupled_projective_close (z : ℂ) (hz : ‖z‖ = 1)
    (epsilon : ℝ) (he0 : 0 < epsilon) :
    ‖coupledOracle z (projectiveScale epsilon) - z • 1‖ ≤
      (1 / 2 : ℝ) * Real.sqrt epsilon / 64 := by
  let t := projectiveScale epsilon
  have ht : 0 < t := by dsimp [t, projectiveScale]; positivity
  have hn : ‖coupledHamiltonian t‖ ≤ 3 * t := by
    rw [coupledHamiltonian, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [coupled_norm]
  have he : ‖NormedSpace.exp (Complex.I • coupledHamiltonian t) - 1‖ ≤
      ‖coupledHamiltonian t‖ := by
    simpa [HamiltonianEvolution] using
      (hamiltonian_exponential_lipschitz_and_quadratic 3 (coupledHamiltonian t) (-1)
        (coupledHamiltonian_hermitian t)).1
  change ‖z • NormedSpace.exp (Complex.I • coupledHamiltonian t) - z • 1‖ ≤ _
  rw [← smul_sub, norm_smul, hz, one_mul]
  apply he.trans (hn.trans _)
  dsimp [t, projectiveScale]
  nlinarith [Real.sqrt_nonneg epsilon]

private theorem coupled_original_promise (z : ℂ) (hz : ‖z‖ = 1)
    (epsilon : ℝ) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4) :
    (1 / 2 : ℝ) ≤ localBaseAmplitude targetProjection
      (coupledOracle z (projectiveScale epsilon)) amplitudeAnchor ∧
    localBaseAmplitude targetProjection (coupledOracle z (projectiveScale epsilon))
      amplitudeAnchor ≤ 3 / 4 := by
  have he := (local_amplitude_projective_lipschitz 3 targetProjection
    (coupledOracle z (projectiveScale epsilon)) 1 amplitudeAnchor
    target_projection_valid amplitude_anchor_normalized z hz).trans
      (coupled_projective_close z hz epsilon he0)
  rw [amplitude_base] at he
  have hs : Real.sqrt epsilon ≤ 1 := by
    nlinarith [Real.sq_sqrt he0.le, Real.sqrt_nonneg epsilon]
  have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hl : (2 / 3 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hp).mpr
    nlinarith
  have hu : (Real.sqrt 2)⁻¹ ≤ (5 / 7 : ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  obtain ⟨heleft, heright⟩ := abs_le.mp he
  constructor <;> linarith

example (epsilon : ℝ) (he0 : 0 < epsilon) :
    coupledHamiltonian (projectiveScale epsilon) 0 2 ≠ 0 ∧
    coupledHamiltonian (projectiveScale epsilon) 1 2 ≠ 0 := by
  have ht : (projectiveScale epsilon : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < projectiveScale epsilon by
      unfold projectiveScale; positivity))
  constructor <;> simp [coupledHamiltonian, coupledBase, swap02, swap12, ht]

-- The signed pinched target is not swallowed by the requested precision.
example (epsilon : ℝ) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 65536) :
    epsilon < 4 * projectiveScale epsilon := by
  have hs0 := Real.sqrt_pos.mpr he0
  have hs2 := Real.sq_sqrt he0.le
  have hs1 : Real.sqrt epsilon < 1 / 256 := by nlinarith
  unfold projectiveScale
  nlinarith

-- Same actual physical record, original target, and ordinary-query ledger.
example (z : ℂ) (hz : ‖z‖ = 1) (epsilon : ℝ)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 16) :
    let t := projectiveScale epsilon
    let U := coupledOracle z t
    let GP := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))
    let GQ := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 3))
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
        |ramseyAmplitudeEstimate targetProjection 1 amplitudeAnchor gradientScale
          (ramseyFinalLevel epsilon) omega -
          localBaseAmplitude targetProjection U amplitudeAnchor| ≤ epsilon),
      ramseyScheduledMass U 1 GP GQ (GP * GQ) preparePlus 0 (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
        (normalized_ket _) (normalized_ket _) frame_orthogonal
        (ramseyFinalLevel epsilon) omega) ∧
      (freshDataQueries (ramseyScheduledProgram 1 GP GQ (GP * GQ) preparePlus
        (ramseyFinalLevel epsilon)) : ℝ) < 40000 / epsilon := by
  exact ramsey_projective_amplitude_success_and_queries 3 targetProjection
    (coupledOracle z (projectiveScale epsilon)) 1 preparePlus amplitudeAnchor (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 1)
    target_projection_valid (coupledOracle_unitary z hz _) (Matrix.unitaryGroup _ _).one_mem
    prepare_unitary amplitude_anchor_normalized (normalized_ket _) (normalized_ket _)
    frame_orthogonal 0 prepare_input gradientScale amplitude_known_bounds.2
    amplitude_gradient_frame (1 / 2) epsilon (by norm_num) (by norm_num)
    (coupled_original_promise z hz epsilon he0 (by linarith)).1 he0 (by linarith)
    ⟨z, hz, coupled_projective_close z hz epsilon he0⟩

#print axioms coupled_projective_close
#print axioms coupled_original_promise
end InverseFreeCoupledRegression

namespace InverseFreeKnownGradientRegression

-- Bind the entire known-data frame contract, not a supplied eigenbasis.
example (d : ℕ) (Pi U0 : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha0 : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) :
    Qatlib.Foundations.PureStateMath.Normalized (localGradientPlus Pi U0 v) ∧
    Qatlib.Foundations.PureStateMath.Normalized (localGradientMinus Pi U0 v) ∧
    Qatlib.Foundations.PureStateMath.Inner (localGradientPlus Pi U0 v) (localGradientMinus Pi U0 v) = 0 ∧
    localAmplitudeGradient Pi U0 v = (localGradientScale Pi U0 v : ℂ) •
      (outerProduct (localGradientPlus Pi U0 v) - outerProduct (localGradientMinus Pi U0 v)) ∧
    |localGradientScale Pi U0 v| ≤ 1 ∧
    ramseyPhaseState (localGradientPlus Pi U0 v) (localGradientMinus Pi U0 v) 0 = v :=
  local_gradient_frame d Pi U0 v hPi hU0 hv ha0 ha1

example (d : ℕ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v zero ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v zero) (Qatlib.Foundations.PureStateMath.Ket zero) = v :=
  ⟨Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary v zero hv, Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket v zero⟩

-- The state identity is total even when the normalization hypotheses are unavailable.
example (Pi U0 : Matrix (Fin 0) (Fin 0) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin 0)) :
    ramseyPhaseState (localGradientPlus Pi U0 v) (localGradientMinus Pi U0 v) 0 = v :=
  local_gradient_ramsey_state 0 Pi U0 v

private noncomputable def complexAnchor : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![3 / 5, 4 * Complex.I / 5, 0]
private theorem complex_anchor_normalized : Qatlib.Foundations.PureStateMath.Normalized complexAnchor := by
  rw [normalized_iff_inner_self]
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, complexAnchor, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]

-- Non-real relative phase, a zero coordinate and a nonzero initial basis label.
example : Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare complexAnchor 2 ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare complexAnchor 2) (Qatlib.Foundations.PureStateMath.Ket 2) = complexAnchor :=
  ⟨Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary _ _ complex_anchor_normalized,
    Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket _ _⟩

#print axioms local_gradient_vector_geometry
#print axioms local_gradient_direction_geometry
#print axioms local_gradient_frame
#print axioms local_gradient_ramsey_state
#print axioms Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary
#print axioms Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket
end InverseFreeKnownGradientRegression

namespace InverseFreeCoupledRegression
example :
    Qatlib.Foundations.PureStateMath.Normalized (localGradientPlus targetProjection 1 amplitudeAnchor) ∧
    Qatlib.Foundations.PureStateMath.Normalized (localGradientMinus targetProjection 1 amplitudeAnchor) := by
  have hs : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hf := local_gradient_frame 3 targetProjection 1 amplitudeAnchor target_projection_valid
    (Matrix.unitaryGroup _ _).one_mem amplitude_anchor_normalized
    (by rw [amplitude_base]; positivity) (by rw [amplitude_base]; exact (inv_lt_one₀ (by positivity)).mpr hs)
  exact ⟨hf.1, hf.2.1⟩
end InverseFreeCoupledRegression

namespace InverseFreeKnownFineRegression

open scoped Classical

-- Every original-promise input is bound explicitly. No frame or residual is supplied.
example (d : ℕ) (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha0 : 0 < alpha) (hab : alpha < beta) (hb1 : beta < 1)
    (htlo : alpha ≤ localBaseAmplitude Pi U v) (hthi : localBaseAmplitude Pi U v ≤ beta)
    (he0 : 0 < epsilon) (he1 : epsilon < (beta - alpha) / 4)
    (hclose : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ knownCalibrationRadius alpha beta epsilon) :
    (23 / 24 ≤ ∑ r ∈ Finset.univ.filter
      (fun r : KnownFineRecord (ramseyFinalLevel epsilon) =>
        |knownFineReport Pi U0 v (ramseyFinalLevel epsilon) r - localBaseAmplitude Pi U v| ≤ epsilon),
      knownFineMass Pi U U0 v zero hPi hU0 hv (ramseyFinalLevel epsilon) r) ∧
    (freshDataQueries (knownFineProgram Pi U0 v zero (ramseyFinalLevel epsilon)) : ℝ) <
      40000 / epsilon :=
  known_fine_success_and_queries Pi U U0 v zero hPi hU hU0 hv
    alpha beta epsilon ha0 hab hb1 htlo hthi he0 he1 hclose

example (d : ℕ) (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (L : ℕ) :
    (∑ r, knownFineMass Pi U U0 v zero hPi hU0 hv L r) = 1 :=
  known_fine_mass_sum Pi U U0 v zero hPi hU hU0 hv L

example (d : ℕ) (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (L : ℕ) :
    evaluateFresh U 1 (knownFineProgram Pi U0 v zero L) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (ramseyScheduleSize L)) ℂ :=
  known_fine_program_unitary Pi U U0 v zero hPi hU hU0 hv L

private theorem zero_projector (d : ℕ) :
    IsOrthogonalProjector (0 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨show (0 : Matrix (Fin d) (Fin d) ℂ) * 0 = 0 from zero_mul _,
    show (0 : Matrix (Fin d) (Fin d) ℂ).conjTranspose = 0 from by simp⟩
private theorem one_projector (d : ℕ) :
    IsOrthogonalProjector (1 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨show (1 : Matrix (Fin d) (Fin d) ℂ) * 1 = 1 from one_mul _,
    show (1 : Matrix (Fin d) (Fin d) ℂ).conjTranspose = 1 from by simp⟩

-- a0=0: all mass is retained at halt; fine queries are zero for every precision level.
example (U : Matrix (Fin 3) (Fin 3) ℂ) (L : ℕ) :
    knownFineMass 0 U 1 (Qatlib.Foundations.PureStateMath.Ket 0) 2 (zero_projector 3) (Matrix.unitaryGroup _ _).one_mem
      (normalized_ket _) L none = 1 ∧
    freshDataQueries (knownFineProgram 0 1 (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) 2 L) = 0 := by
  have h := known_fine_halt 0 U 1 (Qatlib.Foundations.PureStateMath.Ket 0) 2 (zero_projector 3)
    (Matrix.unitaryGroup _ _).one_mem (normalized_ket _) L
    (by simp [knownCalibrationValid, localBaseAmplitude])
  exact ⟨h.2.2.1, h.2.1⟩

-- a0=1 is the other degenerate endpoint, not a valid orthonormal pair.
example (U : Matrix (Fin 3) (Fin 3) ℂ) (L : ℕ) :
    knownFineMass 1 U 1 (Qatlib.Foundations.PureStateMath.Ket 0) 2 (one_projector 3) (Matrix.unitaryGroup _ _).one_mem
      (normalized_ket _) L none = 1 := by
  have hb : localBaseAmplitude (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 (Qatlib.Foundations.PureStateMath.Ket 0) = 1 := by
    dsimp [localBaseAmplitude]
    simp only [Matrix.one_mulVec]
    exact (Qatlib.Concepts.BlockEncoding.Postselection.normalized_iff_stateVector_norm (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))).mp (normalized_ket _)
  exact (known_fine_halt 1 U 1 (Qatlib.Foundations.PureStateMath.Ket 0) 2 (one_projector 3)
    (Matrix.unitaryGroup _ _).one_mem (normalized_ket _) L
    (by simp [knownCalibrationValid, hb])).2.2.1

#print axioms known_fine_mass_nonneg
#print axioms known_fine_mass_sum
#print axioms known_fine_program_unitary
#print axioms known_fine_forward_only
#print axioms known_fine_query_bound
#print axioms known_fine_report_mem
#print axioms known_fine_halt
#print axioms known_calibration_valid_of_projective
#print axioms known_fine_success_and_queries
end InverseFreeKnownFineRegression

namespace InverseFreeCoupledRegression

open scoped Classical

private theorem coupled_known_radius (z : ℂ) (hz : ‖z‖ = 1)
    (epsilon : ℝ) (he0 : 0 < epsilon) :
    ‖coupledOracle z (projectiveScale epsilon) - z • 1‖ ≤
      knownCalibrationRadius (1 / 2) (3 / 4) epsilon := by
  let t := projectiveScale epsilon
  have ht : 0 < t := by dsimp [t, projectiveScale]; positivity
  have hn : ‖coupledHamiltonian t‖ ≤ 3 * t := by
    rw [coupledHamiltonian, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [coupled_norm]
  have he : ‖NormedSpace.exp (Complex.I • coupledHamiltonian t) - 1‖ ≤
      ‖coupledHamiltonian t‖ := by
    simpa [HamiltonianEvolution] using
      (hamiltonian_exponential_lipschitz_and_quadratic 3 (coupledHamiltonian t) (-1)
        (coupledHamiltonian_hermitian t)).1
  change ‖z • NormedSpace.exp (Complex.I • coupledHamiltonian t) - z • 1‖ ≤ _
  rw [← smul_sub, norm_smul, hz, one_mul]
  apply he.trans (hn.trans _)
  dsimp [t, projectiveScale, knownCalibrationRadius]
  norm_num
  nlinarith [Real.sqrt_nonneg epsilon]

-- Both leakage couplings remain; the frame and preparation are produced rather than inputs.
example (z : ℂ) (hz : ‖z‖ = 1) (epsilon : ℝ)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 16) :
    (23 / 24 ≤ ∑ r ∈ Finset.univ.filter
      (fun r : KnownFineRecord (ramseyFinalLevel epsilon) =>
        |knownFineReport targetProjection 1 amplitudeAnchor (ramseyFinalLevel epsilon) r -
          localBaseAmplitude targetProjection (coupledOracle z (projectiveScale epsilon))
            amplitudeAnchor| ≤ epsilon),
      knownFineMass targetProjection (coupledOracle z (projectiveScale epsilon)) 1 amplitudeAnchor
        2 target_projection_valid (Matrix.unitaryGroup _ _).one_mem amplitude_anchor_normalized
        (ramseyFinalLevel epsilon) r) ∧
    (freshDataQueries (knownFineProgram targetProjection 1 amplitudeAnchor 2
      (ramseyFinalLevel epsilon)) : ℝ) < 40000 / epsilon := by
  have hp := coupled_original_promise z hz epsilon he0 (by linarith)
  exact known_fine_success_and_queries targetProjection (coupledOracle z (projectiveScale epsilon))
    1 amplitudeAnchor 2 target_projection_valid (coupledOracle_unitary z hz _)
    (Matrix.unitaryGroup _ _).one_mem amplitude_anchor_normalized
    (1 / 2) (3 / 4) epsilon (by norm_num) (by norm_num) (by norm_num) hp.1 hp.2 he0
    (by norm_num; exact he1) ⟨z, hz, coupled_known_radius z hz epsilon he0⟩

#print axioms coupled_known_radius
end InverseFreeCoupledRegression
