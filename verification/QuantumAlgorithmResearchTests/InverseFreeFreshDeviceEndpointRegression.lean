import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceInstrumentBridge
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionCoherent
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitFeedback
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceTraceNorm
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCPCompilation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallelLedger
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiased
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiasedRun
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBiasedOrder
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAmplitudeConsumer
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceGeneralGenerator
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceEndpoint
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.InstrumentPureDistance
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Independent literal expectations for `FD17`--`FD28` (`S4-OPEN-FRESH-DEVICE / G46`).
No canonical Contracts import or type alias.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators InnerProductSpace
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceKernel FreshDevice FreshDeviceAttainment FreshDeviceReference

namespace Qatlib.Tests.InverseFreeFreshDeviceEndpointRegression

def expectedFD17 : Prop :=
  ∀ (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let ρ₀ := Qatlib.Foundations.PureStateMath.Reflection.outerProduct
    (FreshDeviceDimensionAttainment.frame n *ᵥ FreshDeviceFeedback.anchor)
  let I := fun eta => FreshDeviceInstrumentBridge.dimProtocolInstrument n K hK theta phi hc0 eta T
  let q := overlapFloor (Real.cos (phi - theta)) T
  (∀ eta : ℝ,
    ∑ history : FreshDeviceKraus.History T,
      (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta 0 T history)ᴴ *
        FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta 0 T history = 1) ∧
  Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I theta) ρ₀ true = (1 + Real.sqrt (1 - q ^ 2)) / 2 ∧
  Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I phi) ρ₀ true = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
  Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I theta) ρ₀ false = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
  Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I phi) ρ₀ false = (1 + Real.sqrt (1 - q ^ 2)) / 2 ∧
  (1 / 2 : ℝ) * ∑ b : Bool,
    |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I theta) ρ₀ b -
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I phi) ρ₀ b| =
    Real.sqrt (1 - q ^ 2)

def expectedFD18 : Prop :=
  ∀ (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (_hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (step : ℕ) (history : List Bool),
  let w := FreshDeviceDimensionCoherent.dimFeedbackWord n K theta phi hc0 step history
  let x := FreshDeviceDimensionCoherent.dimFeedbackRun n K theta phi hc0 theta 0 history
    (FreshDeviceDimensionAttainment.frame n *ᵥ FreshDeviceFeedback.anchor)
  let y := FreshDeviceDimensionCoherent.dimFeedbackRun n K theta phi hc0 phi 0 history
    (FreshDeviceDimensionAttainment.frame n *ᵥ FreshDeviceFeedback.anchor)
  Qatlib.Foundations.QueryWordCore.Circuit.QueryCount w = history.length ∧
    Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit w ∧
    (∀ (eta : ℝ) (z : Fin (3 + n) → ℂ),
      Qatlib.Foundations.QueryWordCore.Circuit.Run (FreshDeviceArbitraryDimension.ordinaryOracle n K eta) w z =
        FreshDeviceDimensionCoherent.dimFeedbackRun n K theta phi hc0 eta step history z) ∧
    star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
    star x ⬝ᵥ y = (overlapFloor (Real.cos (phi - theta)) history.length : ℂ)

def expectedFD19 : Prop :=
  ∀ (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ),
  let initial := FreshDeviceDimensionCoherent.dimInitialVector n
    (FreshDeviceDimensionAttainment.frame n *ᵥ FreshDeviceFeedback.anchor)
  let A := FreshDeviceDimensionCoherent.dimBinaryReadoutMatrix n K theta phi hc0 T
  let mass := fun (b : Bool) (eta : ℝ) =>
    FreshDeviceDimensionCoherent.dimBinaryBornMass n K hK theta phi hc0 b eta T
  let q := overlapFloor (Real.cos (phi - theta)) T
  ‖initial‖ = 1 ∧ Aᴴ * A = 1 ∧
    mass true theta = (1 + Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass true phi = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass false theta = (1 - Real.sqrt (1 - q ^ 2)) / 2 ∧
    mass false phi = (1 + Real.sqrt (1 - q ^ 2)) / 2 ∧
    (1 / 2 : ℝ) * ∑ b : Bool, |mass b theta - mass b phi| = Real.sqrt (1 - q ^ 2)

def expectedFD20 : Prop :=
  ∀ (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ)
    (history : List Bool),
  let c := Real.cos (phi - theta)
  let w := FreshDeviceQubitFeedback.feedbackWord2 K hK theta phi hc0 0 history
  let ρ₀ := Qatlib.Foundations.PureStateMath.Reflection.outerProduct FreshDeviceQubitFeedback.qubitAnchor
  let I := fun eta => FreshDeviceQubitFeedback.protocolInstrument2 K hK theta phi hc0 eta T
  Qatlib.Foundations.QueryWordCore.Circuit.QueryCount w = history.length ∧
    Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit w ∧
    (∀ (eta : ℝ) (x : Fin 2 → ℂ),
      Qatlib.Foundations.QueryWordCore.Circuit.Run (FreshDeviceQubitFeedback.ordinaryOracle2 K eta) w x =
        FreshDeviceQubitFeedback.feedbackRun2 K hK theta phi hc0 eta 0 history x) ∧
    (∀ eta : ℝ,
      ∑ h : FreshDeviceKraus.History T,
        (FreshDeviceQubitFeedback.historyMatrix2 K hK theta phi hc0 eta 0 T h)ᴴ *
          FreshDeviceQubitFeedback.historyMatrix2 K hK theta phi hc0 eta 0 T h = 1) ∧
    Qatlib.Foundations.PureStateMath.IsDensityOperator ρ₀ ∧
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I theta) ρ₀ true = (1 + Real.sqrt (1 - c ^ (2 * T))) / 2 ∧
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I phi) ρ₀ true = (1 - Real.sqrt (1 - c ^ (2 * T))) / 2 ∧
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I theta) ρ₀ false = (1 - Real.sqrt (1 - c ^ (2 * T))) / 2 ∧
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I phi) ρ₀ false = (1 + Real.sqrt (1 - c ^ (2 * T))) / 2 ∧
    (1 / 2 : ℝ) * ∑ b : Bool,
      |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I theta) ρ₀ b -
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I phi) ρ₀ b| =
      Real.sqrt (1 - c ^ (2 * T))

def expectedFD21 : Prop :=
  (∀ (O : Type) [Fintype O] [DecidableEq O] (D E : ℕ)
    (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Fin D)),
    Qatlib.Foundations.PureStateMath.Normalized ψ → Qatlib.Foundations.PureStateMath.Normalized φ →
    (1 / 2 : ℝ) * ∑ o : O,
      |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct ψ) o -
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct φ) o| ≤
      Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2)) ∧
  (∀ (R O : Type) [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (n D E : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (_hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
    (initial : Space R (3 + n) 0), ‖initial‖ = 1 → ∀ (T : ℕ)
    (e : FlagIndex (Fin (3 + n) × R) T ≃ Fin D) (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E),
    (1 / 2 : ℝ) * ∑ o : O,
      |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
          (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK theta) control initial T).ofLp)) o -
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
          (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK phi) control initial T).ofLp)) o| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2)) ∧
  (∀ (R O : Type) [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (D E : ℕ) (theta phi : ℝ)
    (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
    (initial : Space R 2 0), ‖initial‖ = 1 → ∀ (T : ℕ)
    (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E),
    (1 / 2 : ℝ) * ∑ o : O,
      |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
          (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (queryIso2 R theta) control initial T).ofLp)) o -
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
          (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (queryIso2 R phi) control initial T).ofLp)) o| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)))

def expectedFD22 : Prop :=
  ∀ (c : ℝ) (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1) (T : ℕ),
  Real.sqrt (1 - (overlapFloor c 0) ^ 2) = 0 ∧
    Real.sqrt (1 - (overlapFloor 1 T) ^ 2) = 0 ∧
    (1 ≤ T → Real.sqrt (1 - (overlapFloor 0 T) ^ 2) = 1) ∧
    (Real.sqrt (1 - (overlapFloor c T) ^ 2) = 1 ↔ ((1 + c) / 2) ^ T ≤ 1 / 2) ∧
    (Real.sqrt (1 - (overlapFloor c T) ^ 2) < 1 ↔ 1 / 2 < ((1 + c) / 2) ^ T) ∧
    Real.sqrt (1 - c ^ (2 * 0)) = 0 ∧
    Real.sqrt (1 - (1 : ℝ) ^ (2 * T)) = 0 ∧
    (1 ≤ T → Real.sqrt (1 - (0 : ℝ) ^ (2 * T)) = 1) ∧
    (0 < c → Real.sqrt (1 - c ^ (2 * T)) < 1)

def expectedFD23 : Prop :=
  (∀ (R L O : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O]
    (n D E : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (_hc0 : 0 ≤ Real.cos (phi - theta))
    (M : ∀ step, L → Matrix (FreshDeviceCPCompilation.CPFlagIndex (Fin (3 + n) × R) L step)
      (FreshDeviceCPCompilation.CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, FreshDeviceCPCompilation.CPSpace R L (3 + n) step →ₗᵢ[ℂ]
      FreshDeviceCPCompilation.CPSpace R L (3 + n) step)
    (initial : FreshDeviceCPCompilation.CPSpace R L (3 + n) 0), ‖initial‖ = 1 → ∀ (T : ℕ)
    (e : FreshDeviceCPCompilation.CPFlagIndex (Fin (3 + n) × R) L T ≃ Fin D)
    (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E),
    overlapFloor (Real.cos (phi - theta)) T ≤
      ‖inner ℂ (FreshDeviceCPCompilation.cpRun R L n K hK theta M hM control initial T)
        (FreshDeviceCPCompilation.cpRun R L n K hK phi M hM control initial T)‖ ∧
    (1 / 2 : ℝ) * ∑ o : O,
      |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
          (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (FreshDeviceCPCompilation.cpRun R L n K hK theta M hM control initial T).ofLp)) o -
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
          (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (FreshDeviceCPCompilation.cpRun R L n K hK phi M hM control initial T).ofLp)) o| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2)) ∧
  (∀ (R L O : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O]
    (D E : ℕ) (theta phi : ℝ)
    (M : ∀ step, L → Matrix (FreshDeviceCPCompilation.CPFlagIndex (Fin 2 × R) L step)
      (FreshDeviceCPCompilation.CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, FreshDeviceCPCompilation.CPSpace R L 2 step →ₗᵢ[ℂ]
      FreshDeviceCPCompilation.CPSpace R L 2 step)
    (initial : FreshDeviceCPCompilation.CPSpace R L 2 0), ‖initial‖ = 1 → ∀ (T : ℕ)
    (e : FreshDeviceCPCompilation.CPFlagIndex (Fin 2 × R) L T ≃ Fin D)
    (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E),
    inner ℂ (FreshDeviceCPCompilation.cpRun2 R L theta M hM control initial T)
        (FreshDeviceCPCompilation.cpRun2 R L phi M hM control initial T) =
      (Real.cos (phi - theta) : ℂ) ^ T ∧
    (1 / 2 : ℝ) * ∑ o : O,
      |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
          (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (FreshDeviceCPCompilation.cpRun2 R L theta M hM control initial T).ofLp)) o -
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
          (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (FreshDeviceCPCompilation.cpRun2 R L phi M hM control initial T).ofLp)) o| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)))

def expectedFD24 : Prop :=
  ∀ (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (n : ℕ) (K_dim : FreshDeviceArbitraryDimension.M n)
    (_hK_dim : K_dim ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ)
    (history : FreshDeviceKraus.History T),
  let c := Real.cos (phi - theta)
  let r := c ^ T
  let A_par := FreshDeviceParallelLedger.parallelBinaryReadoutMatrix K hK theta phi hc0 T
  let mass := fun (b : Bool) (eta : ℝ) =>
    FreshDeviceParallelLedger.parallelBinaryBornMass K hK theta phi hc0 b eta T
  (∀ (x : FreshDeviceParallel.InputIndex T × R → ℂ), star x ⬝ᵥ x = 1 →
    ∀ (A : Matrix J (FreshDeviceParallel.OutputIndex T × R) ℂ), Aᴴ * A = 1 →
    let D := (1 / 2 : ℝ) * ∑ z : J,
      |Qatlib.Foundations.PureStateMath.BornProb (A *ᵥ (FreshDeviceParallel.referenceKernel R K theta T *ᵥ x)) z -
        Qatlib.Foundations.PureStateMath.BornProb (A *ᵥ (FreshDeviceParallel.referenceKernel R K phi T *ᵥ x)) z|
    D ≤ Real.sqrt (1 - c ^ (2 * T)) ∧ (0 < c → D < 1)) ∧
  A_parᴴ * A_par = 1 ∧
  mass true theta = (1 + Real.sqrt (1 - r ^ 2)) / 2 ∧
  mass true phi = (1 - Real.sqrt (1 - r ^ 2)) / 2 ∧
  mass false theta = (1 - Real.sqrt (1 - r ^ 2)) / 2 ∧
  mass false phi = (1 + Real.sqrt (1 - r ^ 2)) / 2 ∧
  (1 / 2 : ℝ) * ∑ b : Bool, |mass b theta - mass b phi| = Real.sqrt (1 - c ^ (2 * T)) ∧
  (FreshDeviceParallelLedger.dimParallelKernel n K_dim theta T)ᴴ *
      FreshDeviceParallelLedger.dimParallelKernel n K_dim phi T =
    FreshDeviceParallelLedger.dimParallelGram n c T ∧
  Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (FreshDeviceParallelLedger.parallelHistoryWord history) = T ∧
  Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit (FreshDeviceParallelLedger.parallelHistoryWord history)

def expectedFD25 : Prop :=
  (∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (K : M3), K ∈ Matrix.unitaryGroup (Fin 3) ℂ →
    ∀ (theta phi : ℝ),
      (FreshDeviceBiased.biasedCoherent3 p K theta)ᴴ *
          FreshDeviceBiased.biasedCoherent3 p K phi =
        FreshDeviceBiased.biasedGram3 p (phi - theta) ∧
      (FreshDeviceBiased.biasedCoherent3 p K theta)ᴴ *
          FreshDeviceBiased.biasedCoherent3 p K theta = 1) ∧
  (FreshDeviceBiased.biasedOverlapFloor (3 / 4) (Real.pi / 3) 2 = 0 ∧
    overlapFloor (Real.cos (Real.pi / 3)) 2 = 1 / 8) ∧
  (∀ (p c : ℝ), 0 < p → p < 1 → 0 < c → ∀ (T : ℕ),
    Real.sqrt (1 - FreshDeviceBiased.classicalBiasedKappa p c ^ (2 * T)) < 1)

def expectedFD26 : Prop :=
  ∀ (n : ℕ)
    (K_dim : FreshDeviceArbitraryDimension.M n)
    (hK_dim : K_dim ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (K_3 : M3) (_hK_3 : K_3 ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (K_2 : M2) (hK_2 : K_2 ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (T : ℕ) (history : FreshDeviceKraus.History T),
  let c := Real.cos (phi - theta)
  let q := overlapFloor c T
  let ρ_dim := Qatlib.Foundations.PureStateMath.Reflection.outerProduct
    (FreshDeviceDimensionAttainment.frame n *ᵥ FreshDeviceFeedback.anchor)
  let I_dim := fun eta => FreshDeviceInstrumentBridge.dimProtocolInstrument n K_dim hK_dim theta phi hc0 eta T
  let ρ_2 := Qatlib.Foundations.PureStateMath.Reflection.outerProduct FreshDeviceQubitFeedback.qubitAnchor
  let I_2 := fun eta => FreshDeviceQubitFeedback.protocolInstrument2 K_2 hK_2 theta phi hc0 eta T
  ((1 / 2 : ℝ) * ∑ b : Bool,
      |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I_dim theta) ρ_dim b -
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I_dim phi) ρ_dim b| =
    Real.sqrt (1 - q ^ 2)) ∧
  Qatlib.Foundations.QueryWordCore.Circuit.QueryCount
    (FreshDeviceDimensionCoherent.dimFeedbackWord n K_dim theta phi hc0 0
      (FreshDeviceKraus.historyList history)) = T ∧
  (FreshDeviceDimensionCoherent.dimBinaryReadoutMatrix n K_dim theta phi hc0 T)ᴴ *
    FreshDeviceDimensionCoherent.dimBinaryReadoutMatrix n K_dim theta phi hc0 T = 1 ∧
  ((1 / 2 : ℝ) * ∑ b : Bool,
      |FreshDeviceDimensionCoherent.dimBinaryBornMass n K_dim hK_dim theta phi hc0 b theta T -
        FreshDeviceDimensionCoherent.dimBinaryBornMass n K_dim hK_dim theta phi hc0 b phi T| =
    Real.sqrt (1 - q ^ 2)) ∧
  ((1 / 2 : ℝ) * ∑ b : Bool,
      |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I_2 theta) ρ_2 b -
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (I_2 phi) ρ_2 b| =
    Real.sqrt (1 - c ^ (2 * T))) ∧
  Qatlib.Foundations.QueryWordCore.Circuit.QueryCount
    (FreshDeviceQubitFeedback.feedbackWord2 K_2 hK_2 theta phi hc0 0
      (FreshDeviceKraus.historyList history)) = T ∧
  (Real.sqrt (1 - q ^ 2) = 1 ↔ ((1 + c) / 2) ^ T ≤ 1 / 2) ∧
  ((1 / 2 : ℝ) * ∑ b : Bool,
      |FreshDeviceParallelLedger.parallelBinaryBornMass K_3 _hK_3 theta phi hc0 b theta T -
        FreshDeviceParallelLedger.parallelBinaryBornMass K_3 _hK_3 theta phi hc0 b phi T| =
    Real.sqrt (1 - c ^ (2 * T))) ∧
  Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (FreshDeviceParallelLedger.parallelHistoryWord history) = T

def expectedFD27 : Prop :=
  (∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (K : M2), K ∈ Matrix.unitaryGroup (Fin 2) ℂ →
    ∀ (theta phi : ℝ),
      (FreshDeviceBiased.biasedCoherent2 p K theta)ᴴ *
          FreshDeviceBiased.biasedCoherent2 p K phi =
        FreshDeviceBiased.biasedGram2 p (phi - theta) ∧
      (FreshDeviceBiased.biasedCoherent2 p K theta)ᴴ *
          FreshDeviceBiased.biasedCoherent2 p K theta = 1) ∧
  (∀ (p delta : ℝ),
    ((min p (1 - p) : ℝ) : ℂ) • FreshDeviceKernel.rotation2 delta +
        ((min p (1 - p) : ℝ) : ℂ) • FreshDeviceKernel.rotation2 (-delta) =
      (FreshDeviceBiased.classicalBiasedKappa p (Real.cos delta) : ℂ) • (1 : M2)) ∧
  (∀ (K : M2), K ∈ Matrix.unitaryGroup (Fin 2) ℂ → ∀ (theta : ℝ),
    star FreshDeviceBiased.biasedTwoQueryLeft ⬝ᵥ FreshDeviceBiased.biasedTwoQueryLeft = 1 ∧
      star FreshDeviceBiased.biasedTwoQueryRight ⬝ᵥ FreshDeviceBiased.biasedTwoQueryRight = 1 ∧
      star FreshDeviceBiased.biasedTwoQueryLeft ⬝ᵥ FreshDeviceBiased.biasedTwoQueryRight = (1 / 2 : ℂ) ∧
      star (FreshDeviceQubitFeedback.rawBranch2 K theta false *ᵥ FreshDeviceBiased.biasedTwoQueryLeft) ⬝ᵥ
          (FreshDeviceQubitFeedback.rawBranch2 K (theta + Real.pi / 3) false *ᵥ
            FreshDeviceBiased.biasedTwoQueryRight) = (-1 / 4 : ℂ) ∧
      star (FreshDeviceQubitFeedback.rawBranch2 K theta true *ᵥ FreshDeviceBiased.biasedTwoQueryLeft) ⬝ᵥ
          (FreshDeviceQubitFeedback.rawBranch2 K (theta + Real.pi / 3) true *ᵥ
            FreshDeviceBiased.biasedTwoQueryRight) = (3 / 4 : ℂ) ∧
      star (FreshDeviceBiased.biasedCoherent2 (3 / 4) K theta *ᵥ FreshDeviceBiased.biasedTwoQueryLeft) ⬝ᵥ
          (FreshDeviceBiased.biasedCoherent2 (3 / 4) K (theta + Real.pi / 3) *ᵥ
            FreshDeviceBiased.biasedTwoQueryRight) = 0) ∧
  (∀ (t B h : ℝ) (d : ℕ → ℝ), 0 ≤ B → 0 ≤ h → (∀ n, 0 ≤ d n) →
    d 1 ≤ |t| * h →
    (∀ n, 1 ≤ n → (d (n + 1)) ^ 2 ≤ (d n) ^ 2 + 2 * |t| * B * (d n) + t ^ 2 * h ^ 2) →
    ∀ (T : ℕ), 1 ≤ T → d T ≤ |t| * ((T - 1 : ℝ) * B + Real.sqrt T * h)) ∧
  (∀ (delta m : ℝ) (T : ℕ), 0 < delta → 0 ≤ m →
    (1 / 3 : ℝ) ≤ Real.sqrt ((T : ℝ) * (delta ^ 2 + 2 * m * delta)) →
    1 / (9 * (delta ^ 2 + 2 * m * delta)) ≤ (T : ℝ) ∧
      (1 / 27 : ℝ) ≤ (T : ℝ) * max (delta ^ 2) (m * delta)) ∧
  (∀ (c2T : ℝ), c2T ≤ 4 / 5 → (1 / 3 : ℝ) < Real.sqrt (1 - c2T)) ∧
  (∀ (delta m : ℝ), 0 < delta → m ≤ 1 → 16 * delta ≤ m →
    (1 / 3 : ℝ) < (25 / 48 : ℝ) ∧
      (25 / 48 : ℝ) < (5 / 6 : ℝ) - Real.sqrt (delta / m + delta ^ 2))

def expectedFD28 : Prop :=
  (∀ (theta phi : ℝ) (T : ℕ),
    1 - (T : ℝ) * (phi - theta) ^ 2 / 2 ≤ overlapFloor (Real.cos (phi - theta)) T ∧
      Real.sqrt (1 - overlapFloor (Real.cos (phi - theta)) T ^ 2) ≤
        Real.sqrt (T : ℝ) * |phi - theta| ∧
      (((1 + Real.cos (phi - theta)) / 2) ^ T ≤ 1 / 2 →
        2 ≤ (T : ℝ) * (phi - theta) ^ 2)) ∧
  (∀ (alpha beta eps ahat : ℝ) (T : ℕ),
    0 < alpha → alpha < beta → beta < 1 → 0 < eps →
    eps ≤ Real.sqrt (1 - ((alpha + beta) / 2) ^ 2) * (beta - alpha) / 16 →
    (1 / 3 : ℝ) ≤
      Real.sqrt (1 - overlapFloor (Real.cos ((4 * eps / Real.sqrt (1 - ((alpha + beta) / 2) ^ 2)) -
        (-(4 * eps / Real.sqrt (1 - ((alpha + beta) / 2) ^ 2))))) T ^ 2) →
    let a0 : ℝ := (alpha + beta) / 2
    let b0 : ℝ := Real.sqrt (1 - a0 ^ 2)
    let u : ℝ := 4 * eps / b0
    alpha ≤ FreshDeviceBiased.freshModelAmplitude a0 b0 u ∧
      FreshDeviceBiased.freshModelAmplitude a0 b0 u ≤ beta ∧
      alpha ≤ FreshDeviceBiased.freshModelAmplitude a0 b0 (-u) ∧
      FreshDeviceBiased.freshModelAmplitude a0 b0 (-u) ≤ beta ∧
      2 * eps < FreshDeviceBiased.freshModelAmplitude a0 b0 u -
        FreshDeviceBiased.freshModelAmplitude a0 b0 (-u) ∧
      ¬(|ahat - FreshDeviceBiased.freshModelAmplitude a0 b0 u| ≤ eps ∧
        |ahat - FreshDeviceBiased.freshModelAmplitude a0 b0 (-u)| ≤ eps) ∧
      1 / (36 * u ^ 2) ≤ (T : ℝ) ∧
      b0 ^ 2 / (576 * eps ^ 2) ≤ (T : ℝ))

theorem bindFD17 : expectedFD17 := by
  intro n K hK theta phi hc0 T
  dsimp only
  have hfull := FreshDeviceInstrumentBridge.dimProtocolInstrument_fullcurve n K hK theta phi hc0 T
  have htv := (FreshDeviceEndpoint.dimProtocolInstrument_tv n K hK theta phi hc0 T).1
  refine ⟨fun eta => FreshDeviceInstrumentBridge.dimHistoryMatrix_complete n K hK theta phi hc0 eta 0 T,
    ?_⟩
  simpa only [FreshDeviceHelstrom.successProbability, FreshDeviceHelstrom.failureProbability]
    using ⟨hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2, htv⟩

theorem bindFD18 : expectedFD18 := by
  intro n K hK theta phi hc0 step history
  dsimp only
  have hgram := FreshDeviceDimensionCoherent.actual_dim_feedback_terminal_gram n K hK theta phi hc0 history
  refine ⟨FreshDeviceDimensionCoherent.dimFeedbackWord_queryCount n K theta phi hc0 step history,
    FreshDeviceDimensionCoherent.dimFeedbackWord_unitary n K hK theta phi hc0 step history,
    fun eta z => FreshDeviceDimensionCoherent.dimFeedbackWord_run n K theta phi hc0 eta step history z,
    hgram.1, hgram.2.1, hgram.2.2⟩

theorem bindFD19 : expectedFD19 := by
  intro n K hK theta phi hc0 T
  dsimp only
  have hfull := FreshDeviceDimensionCoherent.actual_dim_binary_fullcurve n K hK theta phi hc0 T
  have htv := (FreshDeviceEndpoint.dimCoherentBinary_tv n K hK theta phi hc0 T).1
  refine ⟨FreshDeviceDimensionCoherent.dimInitial_anchor_norm n,
    FreshDeviceDimensionCoherent.dimBinaryReadoutMatrix_gram n K hK theta phi hc0 T, ?_⟩
  simpa only [FreshDeviceHelstrom.successProbability, FreshDeviceHelstrom.failureProbability]
    using ⟨hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2, htv⟩

theorem bindFD20 : expectedFD20 := by
  intro K hK theta phi hc0 T history
  dsimp only
  have hfull := FreshDeviceQubitFeedback.actual_late_classical_qubit_fullcurve K hK theta phi hc0 T
  have htv := (FreshDeviceEndpoint.lateClassicalQubit_tv K hK theta phi hc0 T).1
  exact ⟨FreshDeviceQubitFeedback.feedbackWord2_queryCount K hK theta phi hc0 0 history,
    FreshDeviceQubitFeedback.feedbackWord2_unitary K hK theta phi hc0 0 history,
    fun eta x => FreshDeviceQubitFeedback.feedbackWord2_run K hK theta phi hc0 eta 0 history x,
    fun eta => FreshDeviceQubitFeedback.historyMatrix2_complete K hK theta phi hc0 eta 0 T,
    hfull.1, hfull.2.2.2.2.2.2.1, hfull.2.2.2.2.2.2.2.1,
    hfull.2.2.2.2.2.2.2.2.1, hfull.2.2.2.2.2.2.2.2.2, htv⟩

theorem bindFD21 : expectedFD21 := by
  refine ⟨?_, ?_, ?_⟩
  · intro O _ _ D E I ψ φ hψ hφ
    exact Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_pure_tv_le_sqrt_fidelity I ψ φ hψ hφ
  · intro R O _ _ _ _ n D E K hK theta phi hc control initial hnorm T e I
    exact FreshDeviceTraceNorm.actual_reference_run_instrument_tv R O n D E K hK theta phi hc
      control initial hnorm T e I
  · intro R O _ _ _ _ D E theta phi control initial hnorm T e I
    exact FreshDeviceTraceNorm.actual_reference_run2_instrument_tv R O D E theta phi
      control initial hnorm T e I

theorem bindFD22 : expectedFD22 := by
  intro c hc0 hc1 T
  exact ⟨FreshDeviceTraceNorm.optimalCurve_zero_queries c,
    FreshDeviceTraceNorm.optimalCurve_cos_one T,
    FreshDeviceTraceNorm.optimalCurve_cos_zero T,
    FreshDeviceTraceNorm.optimalCurve_eq_one_iff_threshold c hc0 hc1 T,
    FreshDeviceTraceNorm.optimalCurve_lt_one_iff_before_threshold c hc0 hc1 T,
    FreshDeviceTraceNorm.qubitCurve_zero_queries c,
    FreshDeviceTraceNorm.qubitCurve_cos_one T,
    FreshDeviceTraceNorm.qubitCurve_cos_zero T,
    fun hc_pos => FreshDeviceTraceNorm.qubitCurve_lt_one_of_pos c hc_pos hc1 T⟩

theorem bindFD23 : expectedFD23 := by
  refine ⟨?_, ?_⟩
  · intro R L O _ _ _ _ _ _ n D E K hK theta phi hc0 M hM control initial hnorm T e I
    exact ⟨FreshDeviceCPCompilation.cpRun_overlap R L n K hK theta phi hc0 M hM control initial hnorm T,
      FreshDeviceCPCompilation.cp_protocol_fresh_device_tv_bound R L O n D E K hK theta phi hc0
        M hM control initial hnorm T e I⟩
  · intro R L O _ _ _ _ _ _ D E theta phi M hM control initial hnorm T e I
    exact ⟨FreshDeviceCPCompilation.cpRun2_inner R L theta phi M hM control initial hnorm T,
      FreshDeviceCPCompilation.cp_protocol_qubit_fresh_device_tv_bound R L O D E theta phi
        M hM control initial hnorm T e I⟩

theorem bindFD24 : expectedFD24 := by
  intro R J _ _ _ _ n K_dim hK_dim K hK theta phi hc0 T history
  dsimp only
  have hfull := FreshDeviceParallelLedger.actual_parallel_binary_fullcurve K hK theta phi hc0 T
  have htv := (FreshDeviceEndpoint.parallelBinary_tv K hK theta phi hc0 T).1
  refine ⟨?_, FreshDeviceParallelLedger.parallelBinaryReadoutMatrix_gram K hK theta phi hc0 T, ?_⟩
  · intro x hx A hA
    exact ⟨FreshDeviceParallelLedger.actual_parallel_isometric_born_tv R J K hK theta phi hc0 T x hx A hA,
      fun hc_pos => FreshDeviceParallelLedger.actual_parallel_no_finite_perfect
        R J K hK theta phi hc_pos T x hx A hA⟩
  · simpa only [FreshDeviceHelstrom.successProbability, FreshDeviceHelstrom.failureProbability]
      using ⟨hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2, htv,
        FreshDeviceParallelLedger.dimParallelKernel_cross n K_dim hK_dim theta phi T,
        FreshDeviceParallelLedger.parallelHistoryWord_queryCount history,
        FreshDeviceParallelLedger.parallelHistoryWord_unitary history⟩

theorem bindFD25 : expectedFD25 := by
  refine ⟨?_, FreshDeviceBiased.biased_two_query_zero_at_three_quarters_pi_div_three, ?_⟩
  · intro p hp0 hp1 K hK theta phi
    exact ⟨FreshDeviceBiased.biasedCoherent3_cross p hp0 hp1 K hK theta phi,
      FreshDeviceBiased.biasedCoherent3_isometry p hp0 hp1 K hK theta⟩
  · intro p c hp0 hp1 hc0 T
    exact FreshDeviceBiased.classicalBiased_tv_bound_lt_one p c hp0 hp1 hc0 T

theorem bindFD26 : expectedFD26 :=
  FreshDeviceEndpoint.fresh_device_g46_complete_endpoint

theorem bindFD27 : expectedFD27 := by
  refine ⟨?_, FreshDeviceBiased.classicalBiased_stinespring_cross,
    FreshDeviceBiased.biasedTwoQuery_actual_orthogonality,
    FreshDeviceBiased.nonzero_mean_distance_recurrence,
    FreshDeviceBiased.biased_constant_error_query_lower,
    FreshDeviceBiased.biased_weak_regime_tv_gt_one_third,
    FreshDeviceBiased.biased_strong_regime_tv_gt_one_third⟩
  intro p hp0 hp1 K hK theta phi
  exact ⟨FreshDeviceBiased.biasedCoherent2_cross p hp0 hp1 K hK theta phi,
    FreshDeviceBiased.biasedCoherent2_isometry p hp0 hp1 K hK theta⟩

theorem bindFD28 : expectedFD28 := by
  refine ⟨?_, FreshDeviceBiased.fresh_device_interior_amplitude_minimax_lower⟩
  intro theta phi T
  exact ⟨FreshDeviceBiased.one_sub_queries_mul_sq_div_two_le_overlapFloor theta phi T,
    FreshDeviceBiased.optimalCurve_le_sqrt_queries_mul_abs_diff theta phi T,
    FreshDeviceBiased.perfect_threshold_sampling_scale_lower theta phi T⟩

def expectedFD29 : Prop :=
  (∀ {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1),
    (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (m : ℕ) (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument Ω N m),
      FreshDeviceGeneralGenerator.finiteTotalVariation
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (FreshDeviceGeneralGenerator.pureState ψ))
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (FreshDeviceGeneralGenerator.pureState φ)) ≤
        Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2)) ∧
    FreshDeviceGeneralGenerator.finiteTotalVariation
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
        (FreshDeviceGeneralGenerator.helstromAttainingInstrument ψ φ hψ hφ)
        (FreshDeviceGeneralGenerator.pureState ψ))
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
        (FreshDeviceGeneralGenerator.helstromAttainingInstrument ψ φ hψ hφ)
        (FreshDeviceGeneralGenerator.pureState φ)) =
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2)) ∧
  (∀ (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : FreshDeviceGeneralGenerator.IsReflectionSquareGenerator H P)
    (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (eA eD : EuclideanSpace ℂ (Fin d)),
    ‖eA‖ = 1 → P.toEuclideanLin eA = eA →
    ‖eD‖ = 1 → P.toEuclideanLin eD = 0 →
    ∀ (θ ϕ : ℝ), 0 ≤ Real.cos (ϕ - θ) → ∀ (T : ℕ),
    (∀ (ctrl : ∀ n, Space R d n →ₗᵢ[ℂ] Space R d n) (ψ₀ : Space R d 0), ‖ψ₀‖ = 1 →
      overlapFloor (Real.cos (ϕ - θ)) T ≤
        ‖inner ℂ
          (queryRun (FreshDeviceGeneralGenerator.genStepQueryIso R h hK θ) ctrl ψ₀ T)
          (queryRun (FreshDeviceGeneralGenerator.genStepQueryIso R h hK ϕ) ctrl ψ₀ T)‖) ∧
    ∃ (ctrl : ∀ n, Space R d n →ₗᵢ[ℂ] Space R d n)
      (ψ₀ : Space R d 0)
      (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument Bool (Fintype.card (FlagIndex (Fin d × R) T)) 2),
      ‖ψ₀‖ = 1 ∧
      inner ℂ
        (queryRun (FreshDeviceGeneralGenerator.genStepQueryIso R h hK θ) ctrl ψ₀ T)
        (queryRun (FreshDeviceGeneralGenerator.genStepQueryIso R h hK ϕ) ctrl ψ₀ T) =
        (overlapFloor (Real.cos (ϕ - θ)) T : ℂ) ∧
      FreshDeviceGeneralGenerator.finiteTotalVariation
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I
          (FreshDeviceGeneralGenerator.canonicalPureState
            (queryRun (FreshDeviceGeneralGenerator.genStepQueryIso R h hK θ) ctrl ψ₀ T)))
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I
          (FreshDeviceGeneralGenerator.canonicalPureState
            (queryRun (FreshDeviceGeneralGenerator.genStepQueryIso R h hK ϕ) ctrl ψ₀ T))) =
        FreshDeviceGeneralGenerator.optimalCurve (Real.cos (ϕ - θ)) T)

def expectedFD30 : Prop :=
  (∀ (R O : Type) [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (D E : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ), 0 ≤ Real.cos (phi - theta) →
    ∀ (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
      (initial : Space R 2 0), ‖initial‖ = 1 → ∀ (T : ℕ)
      (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E),
      FreshDeviceBiased.biasedOverlapFloor p (phi - theta) T ≤
        ‖inner ℂ
          (queryRun (FreshDeviceBiasedRun.biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T)
          (queryRun (FreshDeviceBiasedRun.biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T)‖ ∧
      (1 / 2 : ℝ) * ∑ o : O,
        |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (FreshDeviceBiasedRun.biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T).ofLp)) o -
          Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (FreshDeviceBiasedRun.biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T).ofLp)) o| ≤
        Real.sqrt (1 - (FreshDeviceBiased.biasedOverlapFloor p (phi - theta) T) ^ 2)) ∧
  (∀ (R O : Type) [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (D E : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ), 0 < Real.cos (phi - theta) →
    ∀ (control : ∀ step, Space R 2 (2 * step) →ₗᵢ[ℂ] Space R 2 (2 * step))
      (initial : Space R 2 0), ‖initial‖ = 1 → ∀ (T : ℕ)
      (e : FlagIndex (Fin 2 × R) (2 * T) ≃ Fin D) (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E),
      (1 / 2 : ℝ) * ∑ o : O,
        |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (E := fun step => Space R 2 (2 * step))
              (FreshDeviceBiasedRun.classicalPurifiedLeftIso R p hp0 hp1 K hK theta) control initial T).ofLp)) o -
          Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (E := fun step => Space R 2 (2 * step))
              (FreshDeviceBiasedRun.classicalPurifiedRightIso R p hp0 hp1 K hK phi) control initial T).ofLp)) o| ≤
        Real.sqrt (1 - FreshDeviceBiased.classicalBiasedKappa p (Real.cos (phi - theta)) ^ (2 * T)) ∧
      Real.sqrt (1 - FreshDeviceBiased.classicalBiasedKappa p (Real.cos (phi - theta)) ^ (2 * T)) < 1)

def expectedFD31 : Prop :=
  (∀ (R : Type) [Fintype R] [DecidableEq R] (O : Type) [Fintype O] [DecidableEq O]
    (D E : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ), theta ≠ phi →
    ∀ (control : ∀ step, Space R 2 step →ₗᵢ[ℂ] Space R 2 step)
      (initial : Space R 2 0), ‖initial‖ = 1 → ∀ (T : ℕ)
      (e : FlagIndex (Fin 2 × R) T ≃ Fin D) (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E),
      (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * ∑ o : O,
        |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (FreshDeviceBiasedRun.biasedQueryIso2 R p hp0 hp1 K hK theta) control initial T).ofLp)) o -
          Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
            (queryRun (FreshDeviceBiasedRun.biasedQueryIso2 R p hp0 hp1 K hK phi) control initial T).ofLp)) o| →
      let delta : ℝ := |phi - theta|
      let m : ℝ := |2 * p - 1|
      1 / (9 * (delta ^ 2 + 2 * m * delta)) ≤ (T : ℝ) ∧
        (1 / 27 : ℝ) ≤ (T : ℝ) * max (delta ^ 2) (m * delta)) ∧
  (∀ (p delta : ℝ), 0 ≤ p → p ≤ 1 → 0 < delta → 16 * delta ≤ |2 * p - 1| →
    let m : ℝ := |2 * p - 1|
    let T : ℕ := Nat.ceil (1 / (m * delta))
    let D : ℝ := ∑ h : FreshDeviceKraus.History T,
      FreshDeviceBiasedOrder.biasedHistoryProb p T h *
        |Real.sin (delta * FreshDeviceBiasedOrder.signedWalkSum T h)|
    1 / (m * delta) ≤ (T : ℝ) ∧
      (T : ℝ) ≤ 2 / (m * delta) ∧
      2 / (m * delta) ≤ 32 * min (1 / delta ^ 2) (1 / (m * delta)) ∧
      (5 / 6 : ℝ) - Real.sqrt (delta / m + delta ^ 2) ≤ D ∧
      (25 / 48 : ℝ) < D ∧
      (1 / 3 : ℝ) < D)

def expectedFD32 : Prop :=
  (∀ (n : ℕ) (a0 b0 eta : ℝ),
    FreshDeviceAmplitudeConsumer.freshTrueAmplitude n a0 b0 eta =
      |FreshDeviceBiased.freshModelAmplitude a0 b0 eta|) ∧
  (∀ (S R O : Type) [Fintype S] [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    (n D E : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ), 0 ≤ Real.cos (phi - theta) →
    ∀ (control : ∀ step, Space R (3 + n) step →ₗᵢ[ℂ] Space R (3 + n) step)
      (w : S → ℝ), (∀ s : S, 0 ≤ w s) → ∑ s : S, w s = 1 →
      ∀ (initial : S → Space R (3 + n) 0), (∀ s : S, ‖initial s‖ = 1) → ∀ (T : ℕ)
      (e : FlagIndex (Fin (3 + n) × R) T ≃ Fin D) (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O D E),
      (1 / 2 : ℝ) * ∑ o : O,
        |Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I
            (∑ s : S, (w s : ℂ) • Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
              (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK theta)
                control (initial s) T).ofLp)) o -
          Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I
            (∑ s : S, (w s : ℂ) • Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.BornBridge.relabelState e
              (queryRun (FreshDeviceArbitraryDimension.queryIso R n K hK phi)
                control (initial s) T).ofLp)) o| ≤
        Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2))

theorem bindFD29 : expectedFD29 := by
  refine ⟨?_, ?_⟩
  · intro N ψ φ hψ hφ
    have h := FreshDeviceGeneralGenerator.pure_instrument_tv_supremum_eq_sqrt_one_sub_sq ψ φ hψ hφ
    exact ⟨h.1, h.2.1⟩
  · intro R _ _ _ d H P K h hK eA eD heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 T
    refine ⟨?_, (FreshDeviceGeneralGenerator.gen_nontrivial_kernel_attainment
      R h hK eA eD heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 T).2⟩
    intro ctrl ψ₀ hψ₀
    exact (FreshDeviceGeneralGenerator.gen_nontrivial_kernel_tv_upper R h hK θ ϕ hc0 T ctrl ψ₀ hψ₀).2.1

theorem bindFD30 : expectedFD30 := by
  refine ⟨?_, ?_⟩
  · intro R O _ _ _ _ D E p hp0 hp1 K hK theta phi hc0 control initial hnorm T e I
    exact ⟨FreshDeviceBiasedRun.actual_biased_coherent_run_overlap R p hp0 hp1 K hK theta phi hc0 control initial hnorm T,
      FreshDeviceBiasedRun.actual_biased_coherent_run_instrument_tv R O D E p hp0 hp1 K hK theta phi hc0 control initial hnorm T e I⟩
  · intro R O _ _ _ _ D E p hp0 hp1 K hK theta phi hc0 control initial hnorm T e I
    exact FreshDeviceBiasedRun.actual_classical_biased_purified_run_instrument_tv R O D E p hp0 hp1 K hK theta phi hc0 control initial hnorm T e I

theorem bindFD31 : expectedFD31 :=
  ⟨FreshDeviceBiasedOrder.actual_biased_coherent_run_constant_error_query_lower,
    FreshDeviceBiasedOrder.strong_bias_walk_expectation_gt_one_third⟩

theorem bindFD32 : expectedFD32 :=
  ⟨FreshDeviceAmplitudeConsumer.freshTrueAmplitude_eq_abs_modelAmplitude,
    FreshDeviceAmplitudeConsumer.actual_reference_run_mixed_state_instrument_tv⟩

#print axioms bindFD17
#print axioms bindFD18
#print axioms bindFD19
#print axioms bindFD20
#print axioms bindFD21
#print axioms bindFD22
#print axioms bindFD23
#print axioms bindFD24
#print axioms bindFD25
#print axioms bindFD26
#print axioms bindFD27
#print axioms bindFD28
#print axioms bindFD29
#print axioms bindFD30
#print axioms bindFD31
#print axioms bindFD32

end Qatlib.Tests.InverseFreeFreshDeviceEndpointRegression
