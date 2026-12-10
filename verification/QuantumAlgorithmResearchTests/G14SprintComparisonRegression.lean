module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintComparisonWindow
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReflectionLayout
import Mathlib.Tactic.NormNum

/-! # Strict consumers of the nonzero-round measured LCU comparison -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintComparisonRegression

open Matrix
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

private def criticalInput : RawG14Input :=
  ⟨1, 1 / 2, 1 / 2, 1 / 2, 1, 0, [⟨1, [.x], [.z], false, false⟩]⟩

private def oneRoundRecord : CoinRecord 2 :=
  (dyadicCoinPair 1).symm (false, 1)

/-- The two-bit fair sampler actually selects a positive coherent round. -/
private theorem oneRoundRecord_value : dyadicLCURound 1 oneRoundRecord = 1 := by
  rw [oneRoundRecord, dyadicLCURound_pair]
  rfl

private def phaseLetters (q : ℕ) (role : Role) : Word q :=
  if h : 0 < q then List.replicate 4 (.gate role (.t ⟨0, h⟩)) else []

/-- The elementary phase word consists of four valid single-wire T gates. -/
private theorem phase_legal (q : ℕ) (role : Role) (h : 0 < q) :
    ∀ op ∈ phaseLetters q role, opcodeLegal op := by
  intro op ho
  have he : op = .gate role (.t ⟨0, h⟩) := List.eq_of_mem_replicate
    (by simpa only [phaseLetters, dite_eq_left h] using ho)
  subst op
  trivial

/-- All four phase gates are paid and require neither oracle direction. -/
private theorem phase_charge (q : ℕ) (role : Role) (h : 0 < q) :
    quantumCharge .forward (phaseLetters q role) = 0 ∧
      quantumCharge .adjoint (phaseLetters q role) = 0 ∧
      quantumCharge .native (phaseLetters q role) = 4 := by
  simp [phaseLetters, h, quantumCharge, opcodeCharge]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The critical Pauli input emits a full round with its actual source and success
reflections. The expanded word reaches the cache decoder with both oracle directions. -/
example :
    ∃ (out : FiniteSetup) (word : Word (reflectionWidth out.wires)),
      compileRawBounded criticalInput 0 = some out ∧
      emitCheckedRawShot criticalInput 0 (dyadicLCURound 1 oneRoundRecord) =
        some ⟨reflectionWidth out.wires, word⟩ ∧
      let frame := amplifiedFrameBits word
      dispatch (decodeAmplifiedFrame (reflectionWidth out.wires)) frame none =
        some ⟨frame, frame.length * (2 * frame.length + 5) + 3, 0, 2 * frame.length + 2, word⟩ ∧
        quantumCharge .forward word = 2 ∧ quantumCharge .adjoint word = 1 ∧
        quantumCharge .native word = 804 := by
  have hOut : (compileRawBounded criticalInput 0).map
      (fun out => (out.wires, out.forward.length)) = some (5, 176) := by decide +kernel
  cases h : compileRawBounded criticalInput 0 with
  | none =>
    rw [h] at hOut
    cases hOut
  | some out =>
    have hSize : (out.wires, out.forward.length) = (5, 176) := by
      rw [h] at hOut
      exact Option.some.inj hOut
    have hw : out.wires = 5 := congrArg Prod.fst hSize
    have hLen : out.forward.length = 176 := congrArg Prod.snd hSize
    obtain ⟨word, hemit, hlegal, hF, hB, hG⟩ :=
      emitCheckedRawShot_success criticalInput 0 out h 1
    refine ⟨out, word, rfl, ?_, dispatch_cold _ _ _ (decodeAmplifiedFrame_roundtrip _ hlegal),
      hF, hB, ?_⟩
    · simpa only [oneRoundRecord_value] using hemit
    rw [hG, hLen, hw, sourceReflectionCodes_length]
    decide

/-- The exact cold/warm dispatch of a nonzero round sends the one physical history through the
same cache that records forward and adjoint oracle slots and the two paid phase words. -/
example :
    let prepare : Word 1 := [.inputF]
    let source := phaseLetters 1 .sourceReflection
    let mark := phaseLetters 1 .successReflection
    let rounds : CoinRecord 0 → ℕ := fun _ => 1
    let word := commonLCUWords prepare source mark rounds 0
    let frame := commonLCUFrames prepare source mark rounds 0
    dispatch (decodeAmplifiedFrame 1) frame none =
      some ⟨frame, frame.length * (2 * frame.length + 5) + 3, 0, 2 * frame.length + 2, word⟩ ∧
    dispatch (decodeAmplifiedFrame 1) frame (some frame) =
      some ⟨frame, 0, (compareFrames frame frame).2, 2 * frame.length + 2, word⟩ ∧
    quantumCharge .forward word = 2 ∧ quantumCharge .adjoint word = 1 ∧
    quantumCharge .native word = 8 := by
  dsimp only
  let prepare : Word 1 := [.inputF]
  let rounds : CoinRecord 0 → ℕ := fun _ => 1
  have hp : ∀ op ∈ prepare, opcodeLegal op := by
    intro op h
    have he : op = .inputF := List.mem_singleton.mp h
    subst op
    trivial
  have hs := phase_legal 1 .sourceReflection (by decide)
  have hm := phase_legal 1 .successReflection (by decide)
  obtain ⟨hsF, hsB, hsN⟩ := phase_charge 1 .sourceReflection (by decide)
  obtain ⟨hmF, hmB, hmN⟩ := phase_charge 1 .successReflection (by decide)
  obtain ⟨hF, hB, hN⟩ :=
    singlePreparation_amplified_charges prepare _ _ rfl rfl hsF hsB hmF hmB 1
  have hprep : quantumCharge .native prepare = 0 := rfl
  rw [hprep, hsN, hmN] at hN
  exact ⟨commonLCU_cold prepare _ _ rounds 0 hp hs hm,
    commonLCU_warm prepare _ _ rounds 0 hp hs hm, hF, hB, hN⟩

/-- For one coherent iteration, the common measured cache returns the same guaranteed
trace-one density for the physical scaled target and its normalized comparison target. -/
example {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] {q : ℕ}
    (layout : A × I ≃ Reg q) (flag : A) (U F : Matrix I I ℂ)
    (prepare source mark : Word q)
    (hp : ∀ op ∈ prepare, opcodeLegal op)
    (hs : ∀ op ∈ source, opcodeLegal op)
    (hm : ∀ op ∈ mark, opcodeLegal op)
    (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (scale : ℝ) (hscale : 0 < scale) (i₀ : I) (ideal : Matrix I I ℂ) (p ε : ℝ) (ζ : ℚ)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hρ : Matrix.traceNorm (staticLchsOutputDensity (F *ᵥ (U *ᵥ Ket i₀))) = 1)
    (hfloor : (1 / 8 : ℝ) ≤ p) (htrace : Matrix.trace ideal = (p : ℂ))
    (hIdeal : Matrix.traceNorm
      (ideal - (p : ℂ) • staticLchsOutputDensity (F *ᵥ (U *ᵥ Ket i₀))) ≤ p * (ε / 2))
    (hword : Matrix.traceNorm
      (shotOperator layout flag U (fun _ : CoinRecord 0 => amplifiedPhysicalWord prepare source mark 1)
        - ideal) ≤ ε / 128) :
    let out := cachedRun layout flag U (decodeAmplifiedFrame q)
      (fun _ : CoinRecord 0 => amplifiedFrameBits (amplifiedPhysicalWord prepare source mark 1))
      (16 * rationalFailurePrecision ζ) (fun _ => none)
    let density := conditionedDensity out.success out.accepted
    1 - (ζ : ℝ) ≤ out.success ∧ density.PosSemidef ∧ Matrix.trace density = 1 ∧
      Matrix.traceNorm (density - staticLchsOutputDensity (F *ᵥ (U *ᵥ Ket i₀))) ≤ ε ∧
      Matrix.traceNorm (density - staticLchsOutputDensity
        (((scale : ℂ) • F) *ᵥ (U *ᵥ Ket i₀))) ≤ ε :=
  commonLCU_matched_output layout flag U
    (fun _ : CoinRecord 0 => amplifiedPhysicalWord prepare source mark 1)
    (fun _ => amplifiedPhysicalWord_legal prepare source mark hp hs hm 1)
    hU F _ scale hscale rfl i₀ ideal p ε ζ hζ₀ hζ₁ hε₀ hε₁ hρ hfloor htrace hIdeal hword

/-- With two actual forward slots, the measured forward bill multiplies two by
the probability of reaching each cap index. No query is charged for a reset. -/
example {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] {q : ℕ}
    (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ) (word : Word q)
    (hword : ∀ op ∈ word, opcodeLegal op) (hf : quantumCharge .forward word = 2) (cap : ℕ) :
    expectedTraceCharge layout flag U (decodeAmplifiedFrame q)
        (fun _ : CoinRecord 0 => amplifiedFrameBits word)
        (quantumEventCharge .forward) cap (fun _ => none) =
      2 * ∑ k ∈ Finset.range cap, (shotRejectMass layout flag U
        (fun _ : CoinRecord 0 => word)) ^ k := by
  have hAvg : (∑ _ : CoinRecord 0, coinWeight 0 * (quantumCharge .forward word : ℝ)) = 2 := by
    rw [← Finset.sum_mul, coinWeight_total, one_mul, hf]
    rfl
  rw [expectedLCU_queryCharge layout flag U (fun _ : CoinRecord 0 => word)
    (fun _ => hword) .forward (.inl rfl) cap _ (fun _ => .inl rfl)]
  rw [hAvg]

end QuantumAlgorithmResearchTests.G14SprintComparisonRegression
