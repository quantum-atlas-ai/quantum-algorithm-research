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
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath.Reflection

/-!
# Unified `G46` Endpoint for Fresh Reflection Device Finite-Query Discrimination

This module packages the complete formal closure of `S4-OPEN-FRESH-DEVICE / G46`:

1. **Optimal Terminal Variational / Half-Trace Distance & General CP Upper Bounds**:
   - In dimension `3 + n` (nonzero active `ran(P)` and dormant `ker(P)` coordinates) for any
     known unitary `K ∈ unitaryGroup (Fin (3 + n)) ℂ`, any initial purification, intermediate
     parameter-independent CP / Kraus interventions, common isometric controls, and terminal
     typed `Instrument` has output total variation distance at most
     `sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)` (`cp_protocol_fresh_device_tv_bound`,
     `actual_reference_run_instrument_tv`).
   - In dimension `2` (`P = I`, active plane `H = Y` only), any such protocol has output total
     variation distance at most `sqrt (1 - cos (phi - theta) ^ (2 * T))`
     (`cp_protocol_qubit_fresh_device_tv_bound`, `actual_reference_run2_instrument_tv`).

2. **Exact Attaining Protocols, Complete Readouts, Typed `Instrument`, and Query Ledgers**:
   - **Dimension `3 + n` late-classical & typed `Instrument`**:
     `dimProtocolInstrument` (`Instrument Bool (3 + n) (3 + n)`) and `dimFeedbackWord`
     (`QueryCount = T`) attain `(1 ± sqrt (1 - overlapFloor c T ^ 2)) / 2` and exact binary
     total variation distance `sqrt (1 - overlapFloor c T ^ 2)` (`dimProtocolInstrument_tv`).
   - **Dimension `3 + n` causal common-control `queryRun`**:
     `dimCoherentControl` and `dimBinaryReadoutMatrix` (`Aᴴ * A = 1`) on `queryRun` attain
     the same four coarse Born probabilities and exact binary total variation distance
     `sqrt (1 - overlapFloor c T ^ 2)` (`dimCoherentBinary_tv`).
   - **Dimension `2` late-classical feedback & typed `Instrument` (arbitrary known `K : M2`)**:
     `protocolInstrument2` (`Instrument Bool 2 2`) and `feedbackWord2` (`QueryCount = T`)
     attain `(1 ± sqrt (1 - c ^ (2 * T))) / 2` and exact binary total variation distance
     `sqrt (1 - c ^ (2 * T))` (`lateClassicalQubit_tv`).

3. **Boundary Regimes (`T = 0`, `c = 1`, `c = 0`) and Exact Finite-Perfect Threshold**:
   - `T = 0` and `c = 1` give optimal variational distance `0`; `c = 0` with `1 ≤ T` gives `1`.
   - For `0 ≤ c ≤ 1`, the `Fin (3 + n)` optimal curve reaches `1` if and only if
     `((1 + c) / 2) ^ T ≤ 1 / 2` (`optimalCurve_eq_one_iff_threshold`), whereas for `0 < c ≤ 1`
     the `Fin 2` curve and the parallel tensor curve remain strictly below `1` at every finite `T`.

4. **Parallel Comparison & Biased-Label Bifurcation**:
   - Parallel tensor queries have sharp Born-TV bound `sqrt (1 - c ^ (2 * T))`
     (`actual_parallel_isometric_born_tv`), no finite perfect discrimination for `0 < c`
     (`actual_parallel_no_finite_perfect`), and attaining binary Helstrom readout with exact TV
     `sqrt (1 - c ^ (2 * T))` (`parallelBinary_tv`).
   - Biased-label (`p ∈ [0, 1]`) coherent vs. late-classical bifurcation from `FreshDeviceBiased`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceEndpoint

open Matrix
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open FreshDeviceAttainment FreshDeviceFeedback FreshDeviceKraus FreshDeviceReadout
open FreshDeviceHelstrom FreshDeviceParallel
open FreshDeviceCoherentAttainment FreshDeviceArbitraryDimension
open FreshDeviceDimensionAttainment
open FreshDeviceInstrumentBridge FreshDeviceDimensionCoherent
open FreshDeviceQubitFeedback FreshDeviceTraceNorm
open FreshDeviceCPCompilation FreshDeviceParallelLedger FreshDeviceBiased
open scoped BigOperators

/-! ## 1. Exact Binary Total-Variation Identities for New Attaining Readouts -/

/-- The `Fin 3` typed `protocolInstrument : Instrument Bool 3 3` on `outerProduct anchor`
attains the exact binary total variation distance
`sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem protocolInstrument3_tv
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let ρ₀ := outerProduct anchor
    let I := fun eta => protocolInstrument K hK theta phi hc0 eta T
    let q := overlapFloor (Real.cos (phi - theta)) T
    (1 / 2 : ℝ) * ∑ b : Bool,
      |instrumentProb (I theta) ρ₀ b - instrumentProb (I phi) ρ₀ b| =
      Real.sqrt (1 - q ^ 2) ∧
    |instrumentProb (I theta) ρ₀ true - instrumentProb (I phi) ρ₀ true| =
      Real.sqrt (1 - q ^ 2) := by
  let ρ₀ := outerProduct anchor
  let I := fun eta => protocolInstrument K hK theta phi hc0 eta T
  let q := overlapFloor (Real.cos (phi - theta)) T
  have hfull := protocolInstrument_fullcurve K hK theta phi hc0 T
  have htheta : instrumentProb (I theta) ρ₀ true + instrumentProb (I theta) ρ₀ false = 1 := by
    rw [hfull.1, hfull.2.2.1]
    exact successProbability_add_failureProbability q
  have hphi : instrumentProb (I phi) ρ₀ true + instrumentProb (I phi) ρ₀ false = 1 := by
    rw [hfull.2.1, hfull.2.2.2]
    exact failureProbability_add_successProbability q
  have htrue : |instrumentProb (I theta) ρ₀ true - instrumentProb (I phi) ρ₀ true| =
      Real.sqrt (1 - q ^ 2) := by
    rw [hfull.1, hfull.2.1]
    exact abs_successProbability_sub_failureProbability q
  refine ⟨?_, htrue⟩
  rw [binary_tv_eq_abs_true _ _ htheta hphi, htrue]

/-- In every data dimension `3 + n`, the typed `dimProtocolInstrument : Instrument Bool (3 + n) (3 + n)`
on `outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)` attains the exact binary total
variation distance `sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem dimProtocolInstrument_tv
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let ρ₀ := outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)
    let I := fun eta => dimProtocolInstrument n K hK theta phi hc0 eta T
    let q := overlapFloor (Real.cos (phi - theta)) T
    (1 / 2 : ℝ) * ∑ b : Bool,
      |instrumentProb (I theta) ρ₀ b - instrumentProb (I phi) ρ₀ b| =
      Real.sqrt (1 - q ^ 2) ∧
    |instrumentProb (I theta) ρ₀ true - instrumentProb (I phi) ρ₀ true| =
      Real.sqrt (1 - q ^ 2) := by
  let ρ₀ := outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)
  let I := fun eta => dimProtocolInstrument n K hK theta phi hc0 eta T
  let q := overlapFloor (Real.cos (phi - theta)) T
  have hfull := dimProtocolInstrument_fullcurve n K hK theta phi hc0 T
  have htheta : instrumentProb (I theta) ρ₀ true + instrumentProb (I theta) ρ₀ false = 1 := by
    rw [hfull.1, hfull.2.2.1]
    exact successProbability_add_failureProbability q
  have hphi : instrumentProb (I phi) ρ₀ true + instrumentProb (I phi) ρ₀ false = 1 := by
    rw [hfull.2.1, hfull.2.2.2]
    exact failureProbability_add_successProbability q
  have htrue : |instrumentProb (I theta) ρ₀ true - instrumentProb (I phi) ρ₀ true| =
      Real.sqrt (1 - q ^ 2) := by
    rw [hfull.1, hfull.2.1]
    exact abs_successProbability_sub_failureProbability q
  refine ⟨?_, htrue⟩
  rw [binary_tv_eq_abs_true _ _ htheta hphi, htrue]

/-- In every data dimension `3 + n`, the causal common-control `queryRun` protocol and complete
rectangular binary readout `dimBinaryReadoutMatrix` attain the exact binary total variation
distance `sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem dimCoherentBinary_tv
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let p := fun eta b => dimBinaryBornMass n K hK theta phi hc0 b eta T
    let q := overlapFloor (Real.cos (phi - theta)) T
    (1 / 2 : ℝ) * ∑ b : Bool, |p theta b - p phi b| = Real.sqrt (1 - q ^ 2) ∧
      |p theta true - p phi true| = Real.sqrt (1 - q ^ 2) := by
  let p := fun eta b => dimBinaryBornMass n K hK theta phi hc0 b eta T
  let q := overlapFloor (Real.cos (phi - theta)) T
  have hfull := actual_dim_binary_fullcurve n K hK theta phi hc0 T
  have htheta : p theta true + p theta false = 1 := by
    change dimBinaryBornMass n K hK theta phi hc0 true theta T +
      dimBinaryBornMass n K hK theta phi hc0 false theta T = 1
    rw [hfull.1, hfull.2.2.1]
    exact successProbability_add_failureProbability q
  have hphi : p phi true + p phi false = 1 := by
    change dimBinaryBornMass n K hK theta phi hc0 true phi T +
      dimBinaryBornMass n K hK theta phi hc0 false phi T = 1
    rw [hfull.2.1, hfull.2.2.2]
    exact failureProbability_add_successProbability q
  have htrue : |p theta true - p phi true| = Real.sqrt (1 - q ^ 2) := by
    change |dimBinaryBornMass n K hK theta phi hc0 true theta T -
      dimBinaryBornMass n K hK theta phi hc0 true phi T| = Real.sqrt (1 - q ^ 2)
    rw [hfull.1, hfull.2.1]
    exact abs_successProbability_sub_failureProbability q
  refine ⟨?_, htrue⟩
  rw [binary_tv_eq_abs_true _ _ htheta hphi, htrue]

/-- In dimension `2`, the late-classical feedback protocol and typed `protocolInstrument2 : Instrument Bool 2 2`
for arbitrary known `K ∈ unitaryGroup (Fin 2) ℂ` attain the exact binary total variation distance
`sqrt (1 - cos (phi - theta) ^ (2 * T))`. -/
theorem lateClassicalQubit_tv
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let ρ₀ := outerProduct qubitAnchor
    let I := fun eta => protocolInstrument2 K hK theta phi hc0 eta T
    (1 / 2 : ℝ) * ∑ b : Bool,
      |instrumentProb (I theta) ρ₀ b - instrumentProb (I phi) ρ₀ b| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) ∧
    |instrumentProb (I theta) ρ₀ true - instrumentProb (I phi) ρ₀ true| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  let ρ₀ := outerProduct qubitAnchor
  let I := fun eta => protocolInstrument2 K hK theta phi hc0 eta T
  let r := Real.cos (phi - theta) ^ T
  have hfull := actual_late_classical_qubit_fullcurve K hK theta phi hc0 T
  have htr_theta : instrumentProb (I theta) ρ₀ true = successProbability r := by
    rw [hfull.2.2.2.2.2.2.1, ← successProbability_pow]
  have htr_phi : instrumentProb (I phi) ρ₀ true = failureProbability r := by
    rw [hfull.2.2.2.2.2.2.2.1, ← failureProbability_pow]
  have hfa_theta : instrumentProb (I theta) ρ₀ false = failureProbability r := by
    rw [hfull.2.2.2.2.2.2.2.2.1, ← failureProbability_pow]
  have hfa_phi : instrumentProb (I phi) ρ₀ false = successProbability r := by
    rw [hfull.2.2.2.2.2.2.2.2.2, ← successProbability_pow]
  have htheta : instrumentProb (I theta) ρ₀ true + instrumentProb (I theta) ρ₀ false = 1 := by
    rw [htr_theta, hfa_theta]
    exact successProbability_add_failureProbability r
  have hphi : instrumentProb (I phi) ρ₀ true + instrumentProb (I phi) ρ₀ false = 1 := by
    rw [htr_phi, hfa_phi]
    exact failureProbability_add_successProbability r
  have hpow : r ^ 2 = Real.cos (phi - theta) ^ (2 * T) := by
    dsimp only [r]
    rw [← pow_mul, Nat.mul_comm T 2]
  have htrue : |instrumentProb (I theta) ρ₀ true - instrumentProb (I phi) ρ₀ true| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
    rw [htr_theta, htr_phi, abs_successProbability_sub_failureProbability, hpow]
  refine ⟨?_, htrue⟩
  rw [binary_tv_eq_abs_true _ _ htheta hphi, htrue]

/-- The parallel active-product probe and complete rectangular binary Helstrom readout
`parallelBinaryReadoutMatrix` attain the exact parallel binary total variation distance
`sqrt (1 - cos (phi - theta) ^ (2 * T))`. -/
theorem parallelBinary_tv
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let p := fun eta b => parallelBinaryBornMass K hK theta phi hc0 b eta T
    (1 / 2 : ℝ) * ∑ b : Bool, |p theta b - p phi b| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) ∧
    |p theta true - p phi true| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  let p := fun eta b => parallelBinaryBornMass K hK theta phi hc0 b eta T
  let r := Real.cos (phi - theta) ^ T
  have hfull := actual_parallel_binary_fullcurve K hK theta phi hc0 T
  have htheta : p theta true + p theta false = 1 := by
    change parallelBinaryBornMass K hK theta phi hc0 true theta T +
      parallelBinaryBornMass K hK theta phi hc0 false theta T = 1
    rw [hfull.1, hfull.2.2.1]
    exact successProbability_add_failureProbability r
  have hphi : p phi true + p phi false = 1 := by
    change parallelBinaryBornMass K hK theta phi hc0 true phi T +
      parallelBinaryBornMass K hK theta phi hc0 false phi T = 1
    rw [hfull.2.1, hfull.2.2.2]
    exact failureProbability_add_successProbability r
  have hpow : r ^ 2 = Real.cos (phi - theta) ^ (2 * T) := by
    dsimp only [r]
    rw [← pow_mul, Nat.mul_comm T 2]
  have htrue : |p theta true - p phi true| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
    change |parallelBinaryBornMass K hK theta phi hc0 true theta T -
      parallelBinaryBornMass K hK theta phi hc0 true phi T| =
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T))
    rw [hfull.1, hfull.2.1, abs_successProbability_sub_failureProbability, hpow]
  refine ⟨?_, htrue⟩
  rw [binary_tv_eq_abs_true _ _ htheta hphi, htrue]

/-! ## 2. Unified `G46` Master Endpoint Theorem -/

/-- **Master `G46` Endpoint (`S4-OPEN-FRESH-DEVICE`)**:
Simultaneously certifies for every data dimension `3 + n` (with active-plus-dormant coordinates)
and dimension `2` (`P = I`), every known unitary `K_dim ∈ unitaryGroup (Fin (3 + n)) ℂ` and
`K_2 ∈ unitaryGroup (Fin 2) ℂ`, every hypothesis pair `(theta, phi)` with
`0 ≤ c = cos (phi - theta)`, and every query budget `T : ℕ`:
1. Exact all-dimensional (`Fin (3 + n)`) typed-`Instrument` TV attainment `sqrt (1 - overlapFloor c T ^ 2)`
   and ordinary-query ledger `QueryCount = T`;
2. Exact all-dimensional (`Fin (3 + n)`) causal `queryRun` + Gram-one binary readout TV attainment
   `sqrt (1 - overlapFloor c T ^ 2)`;
3. Exact late-classical `Fin 2` typed-`Instrument` TV attainment `sqrt (1 - c ^ (2 * T))`
   and ordinary-query ledger `QueryCount = T` for arbitrary known `K_2`;
4. Exact finite-perfect discrimination threshold `((1 + c) / 2) ^ T ≤ 1 / 2` in dimension `3 + n`;
5. Exact parallel binary Helstrom TV attainment `sqrt (1 - c ^ (2 * T))` and parallel slot ledger
   `QueryCount = T`. -/
theorem fresh_device_g46_complete_endpoint
    (n : ℕ)
    (K_dim : FreshDeviceArbitraryDimension.M n)
    (hK_dim : K_dim ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (K_3 : M3) (hK_3 : K_3 ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (K_2 : M2) (hK_2 : K_2 ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (T : ℕ) (history : History T) :
    let c := Real.cos (phi - theta)
    let q := overlapFloor c T
    let ρ_dim := outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)
    let I_dim := fun eta => dimProtocolInstrument n K_dim hK_dim theta phi hc0 eta T
    let ρ_2 := outerProduct qubitAnchor
    let I_2 := fun eta => protocolInstrument2 K_2 hK_2 theta phi hc0 eta T
    -- (1) All-dimensional typed Instrument TV attainment & query ledger
    ((1 / 2 : ℝ) * ∑ b : Bool,
        |instrumentProb (I_dim theta) ρ_dim b - instrumentProb (I_dim phi) ρ_dim b| =
      Real.sqrt (1 - q ^ 2)) ∧
    QueryCount (dimFeedbackWord n K_dim theta phi hc0 0 (historyList history)) = T ∧
    -- (2) All-dimensional causal queryRun + Gram-one binary readout TV attainment
    (dimBinaryReadoutMatrix n K_dim theta phi hc0 T)ᴴ *
      dimBinaryReadoutMatrix n K_dim theta phi hc0 T = 1 ∧
    ((1 / 2 : ℝ) * ∑ b : Bool,
        |dimBinaryBornMass n K_dim hK_dim theta phi hc0 b theta T -
          dimBinaryBornMass n K_dim hK_dim theta phi hc0 b phi T| =
      Real.sqrt (1 - q ^ 2)) ∧
    -- (3) Late-classical Fin 2 typed Instrument TV attainment & query ledger
    ((1 / 2 : ℝ) * ∑ b : Bool,
        |instrumentProb (I_2 theta) ρ_2 b - instrumentProb (I_2 phi) ρ_2 b| =
      Real.sqrt (1 - c ^ (2 * T))) ∧
    QueryCount (feedbackWord2 K_2 hK_2 theta phi hc0 0 (historyList history)) = T ∧
    -- (4) Exact finite-perfect discrimination threshold in dimension 3 + n
    (Real.sqrt (1 - q ^ 2) = 1 ↔ ((1 + c) / 2) ^ T ≤ 1 / 2) ∧
    -- (5) Parallel binary Helstrom TV attainment & parallel query ledger
    ((1 / 2 : ℝ) * ∑ b : Bool,
        |parallelBinaryBornMass K_3 hK_3 theta phi hc0 b theta T -
          parallelBinaryBornMass K_3 hK_3 theta phi hc0 b phi T| =
      Real.sqrt (1 - c ^ (2 * T))) ∧
    QueryCount (parallelHistoryWord history) = T := by
  have h1 := (dimProtocolInstrument_tv n K_dim hK_dim theta phi hc0 T).1
  have h1q : QueryCount (dimFeedbackWord n K_dim theta phi hc0 0 (historyList history)) = T := by
    rw [dimFeedbackWord_queryCount n K_dim theta phi hc0 0 (historyList history),
      historyList_length]
  have h2g := dimBinaryReadoutMatrix_gram n K_dim hK_dim theta phi hc0 T
  have h2 := (dimCoherentBinary_tv n K_dim hK_dim theta phi hc0 T).1
  have h3 := (lateClassicalQubit_tv K_2 hK_2 theta phi hc0 T).1
  have h3q := actual_qubit_history_queryCount K_2 hK_2 theta phi hc0 0 T history
  have h4 := optimalCurve_eq_one_iff_threshold (Real.cos (phi - theta)) hc0 (Real.cos_le_one _) T
  have h5 := (parallelBinary_tv K_3 hK_3 theta phi hc0 T).1
  have h5q := parallelHistoryWord_queryCount history
  exact ⟨h1, h1q, h2g, h2, h3, h3q, h4, h5, h5q⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceEndpoint
