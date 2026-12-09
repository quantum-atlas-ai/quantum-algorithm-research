import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceFeedback
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceOverlap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKraus
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReadout
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBornBound
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitReadout
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCoherentAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceArbitraryDimension
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionAttainment
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Independent literal expectations for FD1--FD16 at b339b43df.
No canonical Contracts import or type alias. Pure-control/isometric-readout
components only; no general CP, trace-norm, or parent AE completion claim.
All frozen binders, including arbitrary reference universes, remain explicit. -/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators InnerProductSpace
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceKernel FreshDevice FreshDeviceAttainment FreshDeviceReference

namespace Qatlib.Tests.InverseFreeFreshDeviceContractsRegression

universe uR

def expectedFD1 : Prop := ∀ (K : M3), K ∈ Matrix.unitaryGroup (Fin 3) ℂ →
  ∀ theta phi : ℝ, (rawCoherent3 K theta)ᴴ * rawCoherent3 K phi =
    activeDormantGram (Real.cos (phi - theta))

def expectedFD2 : Prop := ∀ (R : Type uR) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ),
  ∀ (theta phi : ℝ), 0 ≤ Real.cos (phi - theta) →
  ∀ (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0), ‖initial‖ = 1 → ∀ T : ℕ,
    overlapFloor (Real.cos (phi - theta)) T ≤
      ‖inner ℂ (queryRun (queryIso3 R K hK theta)
        control initial T)
        (queryRun (queryIso3 R K hK phi)
          control initial T)‖

def expectedFD3 : Prop := ∀ (R : Type uR) [Fintype R] [DecidableEq R] (theta phi : ℝ)
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0), ‖initial‖ = 1 → ∀ T : ℕ,
    inner ℂ (queryRun (queryIso2 R theta) control initial T)
      (queryRun (queryIso2 R phi) control initial T) =
        (Real.cos (phi - theta) : ℂ) ^ T

def expectedFD4 : Prop := ∀ (K : M3), K ∈ Matrix.unitaryGroup (Fin 3) ℂ →
  ∀ (theta phi r : ℝ), 0 ≤ r → r ≤ 1 → 0 ≤ Real.cos (phi - theta) →
    let c := Real.cos (phi - theta)
    star (canonicalLeft c r) ⬝ᵥ canonicalLeft c r = 1 ∧
    star (canonicalRight c r) ⬝ᵥ canonicalRight c r = 1 ∧
    star (canonicalLeft c r) ⬝ᵥ canonicalRight c r = (r : ℂ) ∧
    ∀ s : Bool,
      star (rawBranch3 K theta s *ᵥ canonicalLeft c r) ⬝ᵥ
        (rawBranch3 K theta s *ᵥ canonicalLeft c r) = 1 ∧
      star (rawBranch3 K phi s *ᵥ canonicalRight c r) ⬝ᵥ
        (rawBranch3 K phi s *ᵥ canonicalRight c r) = 1 ∧
      star (rawBranch3 K theta s *ᵥ canonicalLeft c r) ⬝ᵥ
        (rawBranch3 K phi s *ᵥ canonicalRight c r) = (clippedStep c r : ℂ)

def expectedFD5 : Prop := ∀ (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (history : List Bool),
  let x := FreshDeviceFeedback.feedbackRun K hK theta phi hc0 theta 0 history
    FreshDeviceFeedback.anchor
  let y := FreshDeviceFeedback.feedbackRun K hK theta phi hc0 phi 0 history
    FreshDeviceFeedback.anchor
  star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
    star x ⬝ᵥ y = (overlapFloor (Real.cos (phi - theta)) history.length : ℂ)

def expectedFD6 : Prop := ∀ (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool),
  Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (FreshDeviceFeedback.feedbackWord K hK theta phi hc0 n history) =
      history.length ∧
    Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit
      (FreshDeviceFeedback.feedbackWord K hK theta phi hc0 n history) ∧
    ∀ (eta : ℝ) (x : Fin 3 → ℂ),
      Qatlib.Foundations.QueryWordCore.Circuit.Run (ordinaryOracle3 K eta)
        (FreshDeviceFeedback.feedbackWord K hK theta phi hc0 n history) x =
          FreshDeviceFeedback.feedbackRun K hK theta phi hc0 eta n history x

/-- Actual complete history matrices, physical masses, and both attained outputs.
No desired Gram, mass, output law, or success event is an input assumption. -/
def expectedFD7 : Prop :=
  ∀ (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let A := fun (eta : ℝ) (n : ℕ) (history : FreshDeviceKraus.History T) =>
    FreshDeviceKraus.historyMatrix K hK theta phi hc0 eta n T history
  (∀ (eta : ℝ) (n : ℕ),
    (∀ history : FreshDeviceKraus.History T,
      (A eta n history)ᴴ * A eta n history = (1 / 2 : ℂ) ^ T • (1 : M3)) ∧
    (∑ history : FreshDeviceKraus.History T,
      (A eta n history)ᴴ * A eta n history) = 1 ∧
    (∀ x : Fin 3 → ℂ, star x ⬝ᵥ x = 1 →
      (∀ history : FreshDeviceKraus.History T,
        (star (A eta n history *ᵥ x) ⬝ᵥ (A eta n history *ᵥ x)).re = (1 / 2 : ℝ) ^ T) ∧
      (∑ history : FreshDeviceKraus.History T,
        (star (A eta n history *ᵥ x) ⬝ᵥ (A eta n history *ᵥ x)).re) = 1)) ∧
  (∀ history : FreshDeviceKraus.History T,
    A theta 0 history *ᵥ FreshDeviceFeedback.anchor =
        flagWeight ^ T • FreshDeviceFeedback.leftAt theta phi T ∧
      A phi 0 history *ᵥ FreshDeviceFeedback.anchor =
        flagWeight ^ T • FreshDeviceFeedback.rightAt theta phi T)

/-- A complete actual binary projector pair and its full-history threshold readout. -/
def expectedFD8 : Prop :=
  ∀ (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let P := FreshDeviceReadout.terminalProjector theta phi T
  let Q := FreshDeviceReadout.complement (FreshDeviceFeedback.leftAt theta phi T)
  (Pᴴ = P ∧ P * P = P ∧ Qᴴ = Q ∧ Q * Q = Q ∧ Pᴴ * P + Qᴴ * Q = 1) ∧
  (((1 + Real.cos (phi - theta)) / 2) ^ T ≤ 1 / 2 →
    FreshDeviceReadout.historyReadoutEvent K hK theta phi hc0 theta T = 1 ∧
      FreshDeviceReadout.historyReadoutEvent K hK theta phi hc0 phi T = 0)

def expectedFD9 : Prop :=
  ∀ (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let q := overlapFloor (Real.cos (phi - theta)) T
  FreshDeviceHelstrom.readoutUnitary theta phi hc0 T ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    FreshDeviceHelstrom.plusProjectorᴴ * FreshDeviceHelstrom.plusProjector +
      FreshDeviceHelstrom.minusProjectorᴴ * FreshDeviceHelstrom.minusProjector = 1 ∧
    FreshDeviceHelstrom.actualReadoutMass K hK theta phi hc0
      FreshDeviceHelstrom.plusProjector theta T = (1 + Real.sqrt (1 - q ^ 2)) / 2 ∧
    FreshDeviceHelstrom.actualReadoutMass K hK theta phi hc0
      FreshDeviceHelstrom.plusProjector phi T = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
    FreshDeviceHelstrom.actualReadoutMass K hK theta phi hc0
      FreshDeviceHelstrom.minusProjector theta T = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
    FreshDeviceHelstrom.actualReadoutMass K hK theta phi hc0
      FreshDeviceHelstrom.minusProjector phi T = (1 + Real.sqrt (1 - q ^ 2)) / 2

def expectedFD10 : Prop :=
  ∀ (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (_hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0), ‖initial‖ = 1 → ∀ (T : ℕ)
    (A : Matrix J (FlagIndex (Fin 3 × R) T) ℂ), Aᴴ * A = 1 →
    (1 / 2 : ℝ) * ∑ z : J,
      |Qatlib.Foundations.PureStateMath.BornProb
          (A *ᵥ (queryRun (queryIso3 R K hK theta) control initial T).ofLp) z -
        Qatlib.Foundations.PureStateMath.BornProb
          (A *ᵥ (queryRun (queryIso3 R K hK phi) control initial T).ofLp) z| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2)

/-- Actual parallel tensors: diagonal sectors, arbitrary entangled inputs,
and a normalized explicit active product probe attaining the bound. -/
def expectedFD11 : Prop :=
  ∀ (R : Type uR) [Fintype R] [DecidableEq R]
    (K : M3) (_hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (_hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let W := FreshDeviceParallel.referenceKernel R K
  ((W theta T)ᴴ * W phi T = Matrix.diagonal
    (fun i : FreshDeviceParallel.InputIndex T × R =>
      (FreshDeviceParallel.sectorWeight (Real.cos (phi - theta)) T i.1 : ℂ))) ∧
  (∀ x : FreshDeviceParallel.InputIndex T × R → ℂ, star x ⬝ᵥ x = 1 →
    star (W theta T *ᵥ x) ⬝ᵥ (W theta T *ᵥ x) = 1 ∧
    star (W phi T *ᵥ x) ⬝ᵥ (W phi T *ᵥ x) = 1 ∧
    (star (W theta T *ᵥ x) ⬝ᵥ (W phi T *ᵥ x)).im = 0 ∧
    Real.cos (phi - theta) ^ T ≤
      (star (W theta T *ᵥ x) ⬝ᵥ (W phi T *ᵥ x)).re) ∧
  (∀ r : R,
    star (FreshDeviceParallel.activeProbe R T r) ⬝ᵥ
        FreshDeviceParallel.activeProbe R T r = 1 ∧
    star (W theta T *ᵥ FreshDeviceParallel.activeProbe R T r) ⬝ᵥ
        (W phi T *ᵥ FreshDeviceParallel.activeProbe R T r) =
      (Real.cos (phi - theta) ^ T : ℂ))

/-- Actual corrected-qubit report curve and its positive-cosine finite-budget obstruction. -/
def expectedFD12 : Prop :=
  ∀ (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (theta phi : ℝ) (_hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0), ‖initial‖ = 1 → ∀ (T : ℕ)
    (A : Matrix J (FlagIndex (Fin 2 × R) T) ℂ), Aᴴ * A = 1 →
    let D := (1 / 2 : ℝ) * ∑ z : J,
      |Qatlib.Foundations.PureStateMath.BornProb
          (A *ᵥ (queryRun (queryIso2 R theta) control initial T).ofLp) z -
        Qatlib.Foundations.PureStateMath.BornProb
          (A *ᵥ (queryRun (queryIso2 R phi) control initial T).ofLp) z|
    D ≤ Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) ∧
      (0 < Real.cos (phi - theta) → D < 1)

/-- A causal common-control producer in the same raw3 run language as FD10,
with a normalized input and a complete actual rectangular binary readout. -/
def expectedFD13 : Prop :=
  ∀ (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let control := FreshDeviceCoherentAttainment.coherentControl K hK theta phi hc0
  let initial := FreshDeviceCoherentAttainment.initialVector FreshDeviceFeedback.anchor
  let A := FreshDeviceCoherentAttainment.binaryReadoutMatrix K hK theta phi hc0 T
  let mass := fun (b : Bool) (eta : ℝ) =>
    ∑ i : FreshDeviceCoherentAttainment.Index T,
      Qatlib.Foundations.PureStateMath.BornProb
        (A *ᵥ (queryRun (queryIso3 PUnit.{1} K hK eta) control initial T).ofLp)
        (if b then Sum.inl i else Sum.inr i)
  let q := overlapFloor (Real.cos (phi - theta)) T
  ‖initial‖ = 1 ∧ Aᴴ * A = 1 ∧
    mass true theta = (1 + Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass true phi = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass false theta = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass false phi = (1 + Real.sqrt (1 - q ^ 2)) / 2

/-- Full-space raw kernels and actual pure-run/readout bounds for every Fin(3+n).
The known unitary may mix all data coordinates. -/
def expectedFD14 : Prop :=
  ∀ (n : ℕ) (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (_hc0 : 0 ≤ Real.cos (phi - theta)),
  let c := Real.cos (phi - theta)
  ((FreshDeviceArbitraryDimension.rawCoherent n K theta)ᴴ *
      FreshDeviceArbitraryDimension.rawCoherent n K phi =
    (((1 + c) / 2 : ℝ) : ℂ) • (1 : FreshDeviceArbitraryDimension.M n) -
      (((1 - c) / 2 : ℝ) : ℂ) • FreshDeviceArbitraryDimension.bandSign n) ∧
  (∀ (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
    (initial : Space R (3 + n) 0), ‖initial‖ = 1 → ∀ (T : ℕ)
    (A : Matrix J (FlagIndex (Fin (3 + n) × R) T) ℂ), Aᴴ * A = 1 →
    let x := queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK theta) control initial T
    let y := queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK phi) control initial T
    overlapFloor c T ≤ ‖inner ℂ x y‖ ∧
      (1 / 2 : ℝ) * ∑ z : J,
        |Qatlib.Foundations.PureStateMath.BornProb (A *ᵥ x.ofLp) z -
          Qatlib.Foundations.PureStateMath.BornProb (A *ᵥ y.ofLp) z| ≤
        Real.sqrt (1 - (overlapFloor c T) ^ 2))

/-- Actual coherent corrected-qubit attainment, including a normalized input
and both outcomes of the complete rectangular final readout. -/
def expectedFD15 : Prop :=
  ∀ (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let A := FreshDeviceQubitAttainment.binaryReadoutMatrix theta phi hc0 T
  let mass := fun (b : Bool) (eta : ℝ) =>
    ∑ i : FreshDeviceQubitAttainment.Index T,
      Qatlib.Foundations.PureStateMath.BornProb
        (A *ᵥ (queryRun (queryIso2 PUnit.{1} eta) FreshDeviceQubitAttainment.controls
          FreshDeviceQubitAttainment.anchor T).ofLp)
        (if b then Sum.inl i else Sum.inr i)
  let r := Real.cos (phi - theta) ^ T
  ‖FreshDeviceQubitAttainment.anchor‖ = 1 ∧ Aᴴ * A = 1 ∧
    mass true theta = (1 + Real.sqrt (1 - r ^ 2)) / 2 ∧
    mass true phi = (1 - Real.sqrt (1 - r ^ 2)) / 2 ∧
    mass false theta = (1 - Real.sqrt (1 - r ^ 2)) / 2 ∧
    mass false phi = (1 + Real.sqrt (1 - r ^ 2)) / 2

/-- The full-space ordinary-query feedback producer retains every history,
with physical mass one and complete attained binary Born probabilities. -/
def expectedFD16 : Prop :=
  ∀ (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (_hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let z := FreshDeviceDimensionAttainment.frame n *ᵥ FreshDeviceFeedback.anchor
  let H := fun (eta : ℝ) (history : FreshDeviceKraus.History T) =>
    FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta 0 T history *ᵥ z
  let P := FreshDeviceDimensionAttainment.plusProjector n
  let Q := FreshDeviceDimensionAttainment.minusProjector n
  let mass := FreshDeviceDimensionAttainment.actualReadoutMass n K theta phi hc0
  let q := overlapFloor (Real.cos (phi - theta)) T
  star z ⬝ᵥ z = 1 ∧
    FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T ∈
      Matrix.unitaryGroup (Fin (3 + n)) ℂ ∧
    (∀ eta : ℝ,
      (∀ history : FreshDeviceKraus.History T,
        (star (H eta history) ⬝ᵥ H eta history).re = (1 / 2 : ℝ) ^ T) ∧
      (∑ history : FreshDeviceKraus.History T, (star (H eta history) ⬝ᵥ H eta history).re) = 1) ∧
    Pᴴ * P + Qᴴ * Q = 1 ∧
    mass P theta T = (1 + Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass P phi T = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass Q theta T = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass Q phi T = (1 + Real.sqrt (1 - q ^ 2)) / 2


-- FD1--FD16 are intentionally copied as complete independent types above.
theorem bindFD1 : expectedFD1 := FreshDeviceKernel.rawCoherent3_cross

theorem bindFD2 : expectedFD2 := by
  intro R _ _ K hK theta phi hc control initial hi T
  exact FreshDeviceReference.actual_reference_run3_overlap R K hK theta phi hc control initial hi T

theorem bindFD3 : expectedFD3 := by
  intro R _ _ theta phi control initial hi T
  exact FreshDeviceReference.actual_reference_run2_inner R theta phi control initial hi T

theorem bindFD4 : expectedFD4 := FreshDeviceAttainment.canonical_actual_pair_data

theorem bindFD5 : expectedFD5 := FreshDeviceFeedback.actual_feedback_terminal_gram

theorem bindFD6 : expectedFD6 := by
  intro K hK theta phi hc n history
  refine ⟨FreshDeviceFeedback.feedbackWord_queryCount K hK theta phi hc n history,
    FreshDeviceFeedback.feedbackWord_unitary K hK theta phi hc n history, ?_⟩
  intro eta x
  exact FreshDeviceFeedback.feedbackWord_run K hK theta phi hc eta n history x

theorem bindFD7 : expectedFD7 := by
  intro K hK theta phi hc T
  dsimp only
  constructor
  · intro eta n
    refine ⟨?_, FreshDeviceKraus.historyMatrix_complete K hK theta phi hc eta n T, ?_⟩
    · intro history
      exact FreshDeviceKraus.historyMatrix_gram K hK theta phi hc eta n T history
    · intro x hx
      refine ⟨?_, FreshDeviceKraus.historyMatrix_total_mass K hK theta phi hc eta n T x hx⟩
      intro history
      exact FreshDeviceKraus.historyMatrix_mass K hK theta phi hc eta n T history x hx
  · intro history
    exact FreshDeviceKraus.actual_subnormalized_outputs K hK theta phi hc T history

theorem bindFD8 : expectedFD8 := by
  intro K hK theta phi hc T
  exact ⟨FreshDeviceReadout.terminal_projector_pair theta phi hc T,
    FreshDeviceReadout.actual_threshold_readout K hK theta phi hc T⟩

theorem bindFD9 : expectedFD9 := by
  intro K hK theta phi hc T
  simpa only [FreshDeviceHelstrom.successProbability, FreshDeviceHelstrom.failureProbability]
    using FreshDeviceHelstrom.actual_fullcurve_readout K hK theta phi hc T

theorem bindFD10 : expectedFD10 :=
  FreshDeviceBornBound.actual_reference_run3_isometric_born_tv

theorem bindFD11 : expectedFD11 := by
  intro R _ _ K hK theta phi hc T
  dsimp only
  refine ⟨FreshDeviceParallel.actual_parallel_cross R K hK theta phi T, ?_, ?_⟩
  · intro x hx
    exact FreshDeviceParallel.actual_parallel_same_input R K hK theta phi hc T x hx
  · intro r
    exact ⟨FreshDeviceParallel.activeProbe_normalized R T r,
      FreshDeviceParallel.actual_active_product_probe R K hK theta phi T r⟩

theorem bindFD12 : expectedFD12 := by
  intro R J _ _ _ _ theta phi hc control initial hi T A hA
  dsimp only
  refine ⟨FreshDeviceQubitReadout.actual_reference_run2_isometric_born_tv
    R J theta phi hc control initial hi T A hA, ?_⟩
  intro hpos
  exact FreshDeviceQubitReadout.actual_reference_run2_no_finite_perfect
    R J theta phi hpos control initial hi T A hA

theorem bindFD13 : expectedFD13 := by
  intro K hK theta phi hc T
  dsimp only
  refine ⟨FreshDeviceCoherentAttainment.initial_anchor_norm,
    FreshDeviceCoherentAttainment.binaryReadoutMatrix_gram K hK theta phi hc T, ?_⟩
  simpa only [FreshDeviceCoherentAttainment.binaryBornMass, Qatlib.Foundations.PureStateMath.BornProb,
    FreshDeviceHelstrom.successProbability, FreshDeviceHelstrom.failureProbability]
    using FreshDeviceCoherentAttainment.actual_binary_fullcurve K hK theta phi hc T

theorem bindFD14 : expectedFD14 := by
  intro n R J _ _ _ _ K hK theta phi hc
  dsimp only
  constructor
  · rw [FreshDeviceArbitraryDimension.rawCoherent_cross n K hK,
      FreshDeviceArbitraryDimension.gram_two_band]
  · intro control initial hi T A hA
    exact ⟨FreshDeviceArbitraryDimension.actual_reference_run_overlap
      R n K hK theta phi hc control initial hi T,
      FreshDeviceArbitraryDimension.actual_reference_run_isometric_born_tv
      R J n K hK theta phi hc control initial hi T A hA⟩

theorem bindFD15 : expectedFD15 := by
  intro theta phi hc T
  dsimp only
  refine ⟨FreshDeviceQubitAttainment.anchor_norm,
    FreshDeviceQubitAttainment.binaryReadoutMatrix_gram theta phi hc T, ?_⟩
  simpa only [FreshDeviceQubitAttainment.binaryBornMass, FreshDeviceQubitAttainment.run,
    Qatlib.Foundations.PureStateMath.BornProb, FreshDeviceHelstrom.successProbability,
    FreshDeviceHelstrom.failureProbability]
    using FreshDeviceQubitAttainment.actual_qubit_fullcurve theta phi hc T

theorem bindFD16 : expectedFD16 := by
  intro n K hK theta phi hc T
  dsimp only
  refine ⟨FreshDeviceDimensionAttainment.initial_normalized n,
    FreshDeviceDimensionAttainment.readoutUnitary_unitary n theta phi hc T, ?_, ?_⟩
  · intro eta
    refine ⟨?_, FreshDeviceDimensionAttainment.actual_history_total_mass
      n K theta phi hc hK eta 0 T FreshDeviceFeedback.anchor FreshDeviceReadout.anchor_normalized⟩
    intro history
    exact FreshDeviceDimensionAttainment.actual_history_mass
      n K theta phi hc hK eta 0 T history FreshDeviceFeedback.anchor FreshDeviceReadout.anchor_normalized
  · simpa only [FreshDeviceHelstrom.successProbability, FreshDeviceHelstrom.failureProbability]
      using FreshDeviceDimensionAttainment.actual_fullcurve_readout n K theta phi hc hK T

#print axioms bindFD1
#print axioms bindFD2
#print axioms bindFD3
#print axioms bindFD4
#print axioms bindFD5
#print axioms bindFD6
#print axioms bindFD7
#print axioms bindFD8
#print axioms bindFD9
#print axioms bindFD10
#print axioms bindFD11
#print axioms bindFD12
#print axioms bindFD13
#print axioms bindFD14
#print axioms bindFD15
#print axioms bindFD16

end Qatlib.Tests.InverseFreeFreshDeviceContractsRegression
