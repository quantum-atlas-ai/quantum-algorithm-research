import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitAttainment
import Qatlib.Concepts.Execution.KrausRefinement
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.InstrumentPureDistance
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.Execution.KrausRefinement.Instrument
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Fresh-device variational distance bounds, attainment identities, and threshold laws

Any finite quantum instrument (`Instrument O D E`) admits a complete Kraus refinement
(`InstrumentKrausRefinement`). Stacking those refined Kraus matrices into a single
rectangular matrix with Gram one embeds the coarse instrument readout on pure states
into a fine computational-basis Born readout after a Hilbert linear isometry.
By the triangle inequality, coarse-graining cannot increase total variation distance,
so the output distribution of any finite instrument on two normalized pure states has
total variation distance at most `sqrt (1 - ‖Inner ψ φ‖ ^ 2)`.

Specializing this general instrument bound to the actual evolving states of the fresh
sign-labeled device (`Fin (3 + n)` and `Fin 2`), and combining it with the binary
total-variation identities of the explicit attaining protocols in `FreshDeviceHelstrom`,
`FreshDeviceDimensionAttainment`, and `FreshDeviceQubitAttainment`, yields the exact
optimal variational distance curves together with their boundary and finite-threshold laws.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceTraceNorm

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open FreshDeviceAttainment FreshDeviceFeedback FreshDeviceKraus FreshDeviceReadout
open FreshDeviceHelstrom
open scoped BigOperators InnerProductSpace

section InstrumentPureTV







end InstrumentPureTV

section BinaryTVAndAttainment

/-- For any two binary probability distributions on `Bool`, the total variation distance
equals the absolute difference on the `true` event. -/
theorem binary_tv_eq_abs_true (p q : Bool → ℝ)
    (hp : p true + p false = 1) (hq : q true + q false = 1) :
    (1 / 2 : ℝ) * ∑ b : Bool, |p b - q b| = |p true - q true| := by
  rw [Fintype.sum_bool]
  have hfalse : p false - q false = -(p true - q true) := by linarith
  rw [hfalse, abs_neg]
  ring

theorem successProbability_add_failureProbability (r : ℝ) :
    successProbability r + failureProbability r = 1 := by
  unfold successProbability failureProbability
  ring

theorem failureProbability_add_successProbability (r : ℝ) :
    failureProbability r + successProbability r = 1 := by
  unfold successProbability failureProbability
  ring

theorem successProbability_sub_failureProbability (r : ℝ) :
    successProbability r - failureProbability r = Real.sqrt (1 - r ^ 2) := by
  unfold successProbability failureProbability
  ring

theorem abs_successProbability_sub_failureProbability (r : ℝ) :
    |successProbability r - failureProbability r| = Real.sqrt (1 - r ^ 2) := by
  rw [successProbability_sub_failureProbability, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Binary outcome distribution of the `Fin 3` Helstrom readout on the actual feedback run. -/
def helstromBinaryProb (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ) (T : ℕ) (b : Bool) : ℝ :=
  FreshDeviceHelstrom.actualReadoutMass K hK theta phi hc0
    (if b then plusProjector else minusProjector) eta T

/-- The `Fin 3` Helstrom binary readout attains the exact variational distance
`sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem helstromBinaryProb_tv (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (1 / 2 : ℝ) * ∑ b : Bool,
      |helstromBinaryProb K hK theta phi hc0 theta T b -
        helstromBinaryProb K hK theta phi hc0 phi T b| =
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  let q := overlapFloor (Real.cos (phi - theta)) T
  have hfull := (FreshDeviceHelstrom.actual_fullcurve_readout K hK theta phi hc0 T).2.2
  have htheta : helstromBinaryProb K hK theta phi hc0 theta T true +
      helstromBinaryProb K hK theta phi hc0 theta T false = 1 := by
    simp only [helstromBinaryProb, ↓reduceIte, Bool.false_eq_true, hfull.1, hfull.2.2.1]
    exact successProbability_add_failureProbability q
  have hphi : helstromBinaryProb K hK theta phi hc0 phi T true +
      helstromBinaryProb K hK theta phi hc0 phi T false = 1 := by
    simp only [helstromBinaryProb, ↓reduceIte, Bool.false_eq_true, hfull.2.1, hfull.2.2.2]
    exact failureProbability_add_successProbability q
  rw [binary_tv_eq_abs_true _ _ htheta hphi]
  simp only [helstromBinaryProb, ↓reduceIte, hfull.1, hfull.2.1]
  exact abs_successProbability_sub_failureProbability q

/-- Binary outcome distribution of the `Fin (3 + n)` attaining feedback readout. -/
def dimensionAttainmentProb (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ) (T : ℕ) (b : Bool) : ℝ :=
  FreshDeviceDimensionAttainment.actualReadoutMass n K theta phi hc0
    (if b then FreshDeviceDimensionAttainment.plusProjector n
      else FreshDeviceDimensionAttainment.minusProjector n) eta T

/-- In every data dimension `3 + n`, the explicit feedback protocol and binary projector
readout attain the exact variational distance `sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem dimensionAttainmentProb_tv (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (1 / 2 : ℝ) * ∑ b : Bool,
      |dimensionAttainmentProb n K theta phi hc0 theta T b -
        dimensionAttainmentProb n K theta phi hc0 phi T b| =
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) ∧
    |dimensionAttainmentProb n K theta phi hc0 theta T true -
      dimensionAttainmentProb n K theta phi hc0 phi T true| =
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  let q := overlapFloor (Real.cos (phi - theta)) T
  have hfull := (FreshDeviceDimensionAttainment.actual_fullcurve_readout n K theta phi hc0 hK T).2
  have htheta : dimensionAttainmentProb n K theta phi hc0 theta T true +
      dimensionAttainmentProb n K theta phi hc0 theta T false = 1 := by
    simp only [dimensionAttainmentProb, ↓reduceIte, Bool.false_eq_true, hfull.1, hfull.2.2.1]
    exact successProbability_add_failureProbability q
  have hphi : dimensionAttainmentProb n K theta phi hc0 phi T true +
      dimensionAttainmentProb n K theta phi hc0 phi T false = 1 := by
    simp only [dimensionAttainmentProb, ↓reduceIte, Bool.false_eq_true, hfull.2.1, hfull.2.2.2]
    exact failureProbability_add_successProbability q
  have htrue : |dimensionAttainmentProb n K theta phi hc0 theta T true -
      dimensionAttainmentProb n K theta phi hc0 phi T true| =
      Real.sqrt (1 - q ^ 2) := by
    simp only [dimensionAttainmentProb, ↓reduceIte, hfull.1, hfull.2.1]
    exact abs_successProbability_sub_failureProbability q
  refine ⟨?_, htrue⟩
  rw [binary_tv_eq_abs_true _ _ htheta hphi, htrue]

/-- In dimension `2`, the explicit qubit protocol and binary readout attain the exact
variational distance `sqrt (1 - cos (phi - theta) ^ (2 * T))`. -/
theorem qubitAttainmentProb_tv (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (1 / 2 : ℝ) * ∑ b : Bool,
      |FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 b theta T -
        FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 b phi T| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) ∧
    |FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 true theta T -
      FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 true phi T| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  let r := Real.cos (phi - theta) ^ T
  have hfull := FreshDeviceQubitAttainment.actual_qubit_fullcurve theta phi hc0 T
  have htheta : FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 true theta T +
      FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 false theta T = 1 := by
    rw [hfull.1, hfull.2.2.1]
    exact successProbability_add_failureProbability r
  have hphi : FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 true phi T +
      FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 false phi T = 1 := by
    rw [hfull.2.1, hfull.2.2.2]
    exact failureProbability_add_successProbability r
  have hpow : r ^ 2 = Real.cos (phi - theta) ^ (2 * T) := by
    dsimp only [r]
    rw [← pow_mul, mul_comm]
  have htrue : |FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 true theta T -
      FreshDeviceQubitAttainment.binaryBornMass theta phi hc0 true phi T| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
    rw [hfull.1, hfull.2.1, abs_successProbability_sub_failureProbability, hpow]
  refine ⟨?_, htrue⟩
  rw [binary_tv_eq_abs_true _ _ htheta hphi, htrue]

end BinaryTVAndAttainment

section FreshDeviceInstrumentUpperBounds

/-- Any terminal quantum instrument on the actual `Fin (3 + n)` fresh-device run has
output total variation distance at most `sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem actual_reference_run_instrument_tv
    (R O : Type) [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (n D E : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
    (initial : Space R (3 + n) 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin (3 + n) × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK theta) control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK phi) control initial T).ofLp)) o| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  let x := queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK theta) control initial T
  let y := queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK phi) control initial T
  have hx : ‖x‖ = 1 := by rw [queryRun_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [queryRun_norm, hnorm]
  have htv := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity e I x y hx hy
  have ho := FreshDeviceArbitraryDimension.actual_reference_run_overlap
    R n K hK theta phi hc control initial hnorm T
  have hsq := (sq_le_sq₀ (overlapFloor_nonneg (Real.cos (phi - theta)) T)
    (norm_nonneg (inner ℂ x y))).mpr ho
  exact htv.trans (Real.sqrt_le_sqrt (sub_le_sub_left hsq 1))

/-- Any terminal quantum instrument on the actual `Fin 3` fresh-device run has
output total variation distance at most `sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem actual_reference_run3_instrument_tv
    (R O : Type) [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (D E : ℕ) (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R 3 step →ₗᵢ[ℂ] Space R 3 step)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin 3 × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (queryRun (queryIso3 R K hK theta) control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (queryRun (queryIso3 R K hK phi) control initial T).ofLp)) o| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  let x := queryRun (queryIso3 R K hK theta) control initial T
  let y := queryRun (queryIso3 R K hK phi) control initial T
  have hx : ‖x‖ = 1 := by rw [queryRun_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [queryRun_norm, hnorm]
  have htv := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity e I x y hx hy
  have ho := actual_reference_run3_overlap R K hK theta phi hc control initial hnorm T
  have hsq := (sq_le_sq₀ (overlapFloor_nonneg (Real.cos (phi - theta)) T)
    (norm_nonneg (inner ℂ x y))).mpr ho
  exact htv.trans (Real.sqrt_le_sqrt (sub_le_sub_left hsq 1))

/-- Rectangular Gram-one readout Born TV bound for the actual `Fin 2` fresh-device run. -/
theorem actual_reference_run2_isometric_born_tv
    (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (theta phi : ℝ)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (FlagIndex (Fin 2 × R) T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R theta) control initial T).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R phi) control initial T).ofLp) z| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  let x := queryRun (queryIso2 R theta) control initial T
  let y := queryRun (queryIso2 R phi) control initial T
  have hx : ‖x‖ = 1 := by rw [queryRun_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [queryRun_norm, hnorm]
  have hborn := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.rectangular_born_tv_le_sqrt_fidelity A hA x y hx hy
  have hinner : ‖inner ℂ x y‖ ^ 2 = Real.cos (phi - theta) ^ (2 * T) := by
    dsimp only [x, y]
    rw [actual_reference_run2_inner R theta phi control initial hnorm T,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm T 2,
      pow_mul, sq_abs, ← pow_mul]
  rwa [hinner] at hborn

/-- Any terminal quantum instrument on the actual `Fin 2` fresh-device run has
output total variation distance at most `sqrt (1 - cos (phi - theta) ^ (2 * T))`. -/
theorem actual_reference_run2_instrument_tv
    (R O : Type) [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (D E : ℕ) (theta phi : ℝ)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (queryRun (queryIso2 R theta) control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (queryRun (queryIso2 R phi) control initial T).ofLp)) o| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  let x := queryRun (queryIso2 R theta) control initial T
  let y := queryRun (queryIso2 R phi) control initial T
  have hx : ‖x‖ = 1 := by rw [queryRun_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [queryRun_norm, hnorm]
  have htv := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity e I x y hx hy
  have hinner : ‖inner ℂ x y‖ ^ 2 = Real.cos (phi - theta) ^ (2 * T) := by
    dsimp only [x, y]
    rw [actual_reference_run2_inner R theta phi control initial hnorm T,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm T 2,
      pow_mul, sq_abs, ← pow_mul]
  rwa [hinner] at htv

end FreshDeviceInstrumentUpperBounds

section BoundaryAndThresholdLaws

/-- At `T = 0` queries, the overlap floor is `1`. -/
theorem overlapFloor_zero_queries (c : ℝ) : overlapFloor c 0 = 1 :=
  overlapFloor_zero c

/-- At `T = 0` queries, the optimal fresh-device variational distance is `0`. -/
theorem optimalCurve_zero_queries (c : ℝ) :
    Real.sqrt (1 - (overlapFloor c 0) ^ 2) = 0 := by
  rw [overlapFloor_zero]
  norm_num

/-- At `c = 1` (identical hypotheses `cos (phi - theta) = 1`), the overlap floor is `1`
for every query budget `T`. -/
theorem overlapFloor_cos_one (T : ℕ) : overlapFloor 1 T = 1 := by
  norm_num [overlapFloor]

/-- At `c = 1`, the optimal fresh-device variational distance is `0` for every `T`. -/
theorem optimalCurve_cos_one (T : ℕ) :
    Real.sqrt (1 - (overlapFloor 1 T) ^ 2) = 0 := by
  rw [overlapFloor_cos_one]
  norm_num

/-- At `c = 0` (orthogonal rotations `cos (phi - theta) = 0`), a single query (`1 ≤ T`)
drives the overlap floor to `0`. -/
theorem overlapFloor_cos_zero (T : ℕ) (hT : 1 ≤ T) : overlapFloor 0 T = 0 := by
  rw [overlapFloor_eq_zero_iff]
  have hhalf : (1 + (0 : ℝ)) / 2 = 1 / 2 := by ring
  rw [hhalf]
  cases T with
  | zero => omega
  | succ k =>
    have hk : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ]
    linarith

/-- At `c = 0` and `1 ≤ T`, the optimal fresh-device variational distance is `1`. -/
theorem optimalCurve_cos_zero (T : ℕ) (hT : 1 ≤ T) :
    Real.sqrt (1 - (overlapFloor 0 T) ^ 2) = 1 := by
  rw [overlapFloor_cos_zero T hT]
  norm_num

/-- For `0 ≤ c ≤ 1`, the optimal fresh-device variational distance reaches `1` (exact
discrimination) if and only if the finite clipping threshold `((1 + c) / 2) ^ T ≤ 1 / 2`
is met. -/
theorem optimalCurve_eq_one_iff_threshold (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (T : ℕ) :
    Real.sqrt (1 - (overlapFloor c T) ^ 2) = 1 ↔ ((1 + c) / 2) ^ T ≤ 1 / 2 := by
  rw [← overlapFloor_eq_zero_iff]
  constructor
  · intro h
    have hq0 : 0 ≤ overlapFloor c T := overlapFloor_nonneg c T
    have hq1 : overlapFloor c T ≤ 1 := overlapFloor_le_one c hc0 hc1 T
    have hrad : 0 ≤ 1 - (overlapFloor c T) ^ 2 := by nlinarith
    have hsq : (Real.sqrt (1 - (overlapFloor c T) ^ 2)) ^ 2 = 1 ^ 2 :=
      congrArg (fun x : ℝ => x ^ 2) h
    rw [Real.sq_sqrt hrad] at hsq
    nlinarith
  · intro h
    rw [h]
    norm_num

/-- Below the finite clipping threshold (`1 / 2 < ((1 + c) / 2) ^ T`), the optimal
fresh-device variational distance is strictly less than `1`. -/
theorem optimalCurve_lt_one_iff_before_threshold (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (T : ℕ) :
    Real.sqrt (1 - (overlapFloor c T) ^ 2) < 1 ↔ 1 / 2 < ((1 + c) / 2) ^ T := by
  have hle : Real.sqrt (1 - (overlapFloor c T) ^ 2) ≤ 1 := by
    have hq0 : 0 ≤ (overlapFloor c T) ^ 2 := sq_nonneg _
    calc
      Real.sqrt (1 - (overlapFloor c T) ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  rw [lt_iff_le_and_ne, ← not_le, ← optimalCurve_eq_one_iff_threshold c hc0 hc1 T]
  exact ⟨fun h => h.2, fun h => ⟨hle, h⟩⟩

/-- Qubit fresh-device curve at `T = 0` queries. -/
theorem qubitCurve_zero_queries (c : ℝ) :
    Real.sqrt (1 - c ^ (2 * 0)) = 0 := by
  norm_num

/-- Qubit fresh-device curve at `c = 1`. -/
theorem qubitCurve_cos_one (T : ℕ) :
    Real.sqrt (1 - (1 : ℝ) ^ (2 * T)) = 0 := by
  norm_num

/-- Qubit fresh-device curve at `c = 0` for `1 ≤ T`. -/
theorem qubitCurve_cos_zero (T : ℕ) (hT : 1 ≤ T) :
    Real.sqrt (1 - (0 : ℝ) ^ (2 * T)) = 1 := by
  have hne : 2 * T ≠ 0 := by omega
  rw [zero_pow hne]
  norm_num

/-- For `0 < c ≤ 1`, the qubit fresh-device variational distance is strictly less than `1`
at every finite query budget `T`. -/
theorem qubitCurve_lt_one_of_pos (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (T : ℕ) :
    Real.sqrt (1 - c ^ (2 * T)) < 1 := by
  have hpow_pos : 0 < c ^ (2 * T) := pow_pos hc0 (2 * T)
  have hpow_le : c ^ (2 * T) ≤ 1 := pow_le_one₀ (le_of_lt hc0) hc1
  calc
    Real.sqrt (1 - c ^ (2 * T)) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = 1 := Real.sqrt_one

end BoundaryAndThresholdLaws

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceTraceNorm
