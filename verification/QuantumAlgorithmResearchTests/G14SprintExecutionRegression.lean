module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionTrace
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionLCUShared
import Mathlib.Tactic.NormNum

/-! # Strict consumers for the measured G14 execution bridge -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintExecutionRegression

open Matrix
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open scoped ComplexOrder

/-- For two amplification rounds the concrete emitted word pays three forward
and two inverse input queries, plus both supplied reflection words per round. -/
example :
    let prep : Word 1 := [.inputF, .gate .body (.h 0)]
    let word := amplifiedWord prep [.t 0, .tdg 0] [.h 0] 2
    quantumCharge .forward word = 3 ∧ quantumCharge .adjoint word = 2 ∧
      quantumCharge .sourceReflection word = 4 ∧ quantumCharge .successReflection word = 2 :=
  amplifiedWord_singlePreparation_counts [.h 0] [.t 0, .tdg 0] [.h 0] 2

private def oneWireDecode : List Bool → Option (Word 1)
  | [false] => some [.gate .body (.t 0)]
  | [true] => some [.gate .body (.tdg 0)]
  | _ => none

private def hadamardDecode : List Bool → Option (Word 1)
  | [false] => some [.gate .body (.h 0)]
  | _ => none

/-- A zero-cap physical history has unit failure mass and an empty event list. -/
example (layout : Bool × Unit ≃ Reg 1) (resident : Residents 0) (x : QState (Reg 1)) :
    runHistory layout false (1 : Matrix Unit Unit ℂ) oneWireDecode
      (fun _ : CoinRecord 0 => [false]) 0 resident x [] = some ⟨none, 1, [], resident⟩ :=
  runHistory_zero layout false 1 oneWireDecode (fun _ => [false]) resident x

/-- A recorded rejected one actually reenters at zero and costs six native gates. -/
example (U : Matrix (Reg 1) (Reg 1) ℂ) :
    executeWord U (recoveryWord (List.finRange 1) (fun _ => true)) (Ket (fun _ => true)) =
      Ket (ZeroStr 1) ∧
    quantumCharge .native (recoveryWord (List.finRange 1) (fun _ => true)) = 6 ∧
    quantumCharge .forward (recoveryWord (List.finRange 1) (fun _ => true)) = 0 ∧
    quantumCharge .adjoint (recoveryWord (List.finRange 1) (fun _ => true)) = 0 :=
  ⟨recoveryWord_zero U _, rfl, rfl, rfl⟩

/-- The addressed word in a one-bit cold frame pays the actual transfer and scan. -/
example : dispatch oneWireDecode [false] none =
    some ⟨[false], 10, 0, 4, [.gate .body (.t 0)]⟩ :=
  dispatch_cold oneWireDecode [false] [.gate .body (.t 0)] rfl

/-- The same resident frame pays only its comparison and scan on the next access. -/
example : dispatch oneWireDecode [false] (some [false]) =
    some ⟨[false], 0, 2, 4, [.gate .body (.t 0)]⟩ :=
  dispatch_warm oneWireDecode [false] [.gate .body (.t 0)] rfl

/-- The inverse phase opcode cannot be replayed from a stale frame of the same length. -/
example : dispatch oneWireDecode [false] (some [true]) = none :=
  dispatch_mismatch oneWireDecode [false] [true] (by decide)

/-- A rejected Hadamard shot and its accepted continuation share one physical installation. -/
example (layout : Bool × Unit ≃ Reg 1) (hOne : layout (true, ()) = (fun _ => true)) :
    (runHistory layout false (1 : Matrix Unit Unit ℂ) hadamardDecode
        (fun _ : CoinRecord 0 => [false]) 2 (fun _ => none) (Ket (ZeroStr 1))
        [(0, some (true, ())), (0, none)]).map (fun r =>
      (eventTotal (classicalEventCharge .installTicks) r.events,
        eventTotal (classicalEventCharge .comparePairs) r.events,
        eventTotal (classicalEventCharge .scanSteps) r.events,
        eventTotal (quantumEventCharge .recovery) r.events,
        eventTotal (classicalEventCharge .retries) r.events)) = some (10, 2, 8, 6, 1) := by
  let j : CoinRecord 0 := 0
  let frame : CoinRecord 0 → List Bool := fun _ => [false]
  let cache : Residents 0 := fun _ => none
  let word : Word 1 := [.gate .body (.h 0)]
  let cold : Dispatch 1 := ⟨[false], 10, 0, 4, word⟩
  let warm : Dispatch 1 := ⟨[false], 0, 2, 4, word⟩
  have hCold : dispatch hadamardDecode (frame j) (cache j) = some cold :=
    dispatch_cold hadamardDecode [false] word rfl
  have hWarm : dispatch hadamardDecode (frame j)
      (Function.update cache j (some cold.bytes) j) = some warm := by
    rw [Function.update_self]
    exact dispatch_warm hadamardDecode [false] word rfl
  have hReject : (true, ()).1 ≠ false := by decide
  have hPhysical := runHistory_reject_continue layout false 1 hadamardDecode frame cache
    (Ket (ZeroStr 1)) j 0 cold hCold (true, ()) hReject [(j, none)]
  have hAccept := runHistory_accept layout false 1 hadamardDecode frame
    (Function.update cache j (some cold.bytes)) (Ket (ZeroStr 1)) j 0 warm hWarm
  change (runHistory layout false (1 : Matrix Unit Unit ℂ) hadamardDecode frame 2 cache
    (Ket (ZeroStr 1)) [(j, some (true, ())), (j, none)]).map _ = _
  rw [hPhysical, hAccept, hOne]
  have reset : recoveryWord (List.finRange 1) (fun _ => true) =
      [.gate .reset (.h 0), .gate .reset (.t 0), .gate .reset (.t 0),
        .gate .reset (.t 0), .gate .reset (.t 0), .gate .reset (.h 0)] := rfl
  simp only [Option.map_some, reset, eventTotal_append, dispatchEvents, cold, warm, word,
    List.map_cons, List.map_nil]
  simp [eventTotal, classicalEventCharge, quantumEventCharge, opcodeCharge]

/-- Equal acceptance probabilities can still hide a physically different relative phase. -/
example :
    let plus : QState (Bool × Bool) := fun _ => ((1 / 2 : ℝ) : ℂ)
    let minus : QState (Bool × Bool) := fun z =>
      ((if z.1 && z.2 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) : ℂ)
    Normalized plus ∧ Normalized minus ∧
      MeasureProb plus (flagEvent true) = 1 / 2 ∧ MeasureProb minus (flagEvent true) = 1 / 2 ∧
      conditionedDensity (1 / 2) (flagRetainedOperator true plus) ≠
        conditionedDensity (1 / 2) (flagRetainedOperator true minus) :=
  relativePhase_same_mass_distinct_density

/-- The capped physical cache program consumes its raw ideal comparison and returns the
success guarantee and a trace-one conditional density at full trace-norm tolerance. -/
example {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] {q b : ℕ}
    (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (List (Opcode q))) (frames : Fin (2 ^ b) → List Bool)
    (words : Fin (2 ^ b) → List (Opcode q)) (hdecode : ∀ j, decode (frames j) = some (words j))
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hwords : ∀ j op, op ∈ words j → opcodeLegal op)
    (ideal ρ : Matrix I I ℂ) (pIdeal ε : ℝ) (ζ : ℚ)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hρ : Matrix.traceNorm ρ = 1)
    (hp : (1 / 8 : ℝ) ≤ pIdeal) (ht : Matrix.trace ideal = (pIdeal : ℂ))
    (hi : Matrix.traceNorm (ideal - (pIdeal : ℂ) • ρ) ≤ pIdeal * (ε / 2))
    (hw : Matrix.traceNorm (shotOperator layout flag U words - ideal) ≤ ε / 128) :
    let out := cachedRun layout flag U decode frames (16 * Nat.clog 2 (Nat.ceil (1 / ζ))) (fun _ => none)
    let density := ((out.success⁻¹ : ℝ) : ℂ) • out.accepted
    1 - (ζ : ℝ) ≤ out.success ∧ density.PosSemidef ∧ Matrix.trace density = 1 ∧
      Matrix.traceNorm (density - ρ) ≤ ε :=
  cachedRun_from_ideal layout flag U decode frames words hdecode hU hwords ideal ρ pIdeal ε ζ
    hζ₀ hζ₁ hε₀ hε₁ hρ hp ht hi hw

/-- The rational cap depends on the tolerance value even when it has a large denominator. -/
example : 16 * rationalFailurePrecision (1023 / 1024) = 16 ∧
    16 * rationalFailurePrecision (1 / 3) = 32 := by decide +kernel

/-- A three-term realization executes exactly one forward call and three actual native gates
when there is one preparation gate and one selection gate. -/
example :
    quantumCharge .forward (sharedNativeAttempt [.h (0 : Fin 1)] [.t 0]) = 1 ∧
    quantumCharge .adjoint (sharedNativeAttempt [.h (0 : Fin 1)] [.t 0]) = 0 ∧
    quantumCharge .native (sharedNativeAttempt [.h (0 : Fin 1)] [.t 0]) = 3 :=
  sharedNativeAttempt_counts [.h 0] [.t 0]

/-- Canonical serialized phase instructions decode in their original order. -/
example : decodeNativeWord (nativeWordBits [.t 0, .tdg 0]) = some [.t 0, .tdg 0] :=
  decodeNativeWord_roundtrip [.t 0, .tdg 0]

/-- The serialized native comparator decodes into the measured controller's word. -/
example :
    dispatchSharedAttempt 1 (nativeWordBits (nativeBlockWord [.h 0] [.t 0])) =
      some (sharedNativeAttempt [.h (0 : Fin 1)] [.t 0]) :=
  dispatchSharedAttempt_roundtrip [.h (0 : Fin 1)] [.t 0] (by decide) (by decide)

/-- Scaling all coefficients leaves the actual amplified three-term circuit the same with the
same arbitrary input unitary. -/
example (scale : ℝ) (hscale : 0 < scale) (c : Fin 3 → ℂ) (terms : Fin 3 → Matrix Bool Bool ℂ)
    (U : Matrix Bool Bool ℂ) (i₀ : Bool) (r : ℕ) :
    Qatlib.Concepts.LchsSimulation.StaticLchs.staticLchsCompile (fun j => (scale : ℂ) * c j)
        terms U 0 i₀ r =
      Qatlib.Concepts.LchsSimulation.StaticLchs.staticLchsCompile c terms U 0 i₀ r :=
  amplifiedCompile_scale scale c terms U i₀ r hscale

end QuantumAlgorithmResearchTests.G14SprintExecutionRegression
