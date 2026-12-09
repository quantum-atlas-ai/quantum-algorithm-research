import QuantumAlgorithmResearch.LCHSCommutatorScaling.ScheduleEnvelope
import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedTrial
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedule
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independent complete contracts for actual initialized trials and the
shared original-input parameter front end. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Qatlib.Tests.LCHSInitializedSchedule
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator ENNReal BigOperators

/-- G52: every actual precision/iteration schedule grows logarithmically in a
single explicit magnitude and gap envelope. Input bit length is still separate. -/
def G52 : Prop :=
  ∀ (a ω t ε ζ : ℚ), 0 < a → a < ω → 0 < ε → ε ≤ 1 → 0 < ζ → ζ < 1 →
    let E := rationalParameterEnvelope a ω t ε ζ
    let b := rationalPrecisionBits E
    2 ≤ E ∧
    rationalCoefficientFrequencyBits a ω t ε ≤ 19 * b ∧
    rationalCoefficientPhaseScale a ω t ε ≤ 3 * b ∧
    rationalCoefficientPhasePrecision a ω t ε ≤ 21 * b + 2 ∧
    rationalGeneratedPrepareBits a ω ε ≤ 22 * b ∧
    rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) ≤ 14 * b ∧
    rationalRetryFuel ζ ≤ 8 * b

/-- G53: the actual initialization/reset instrument feeds the actual generated
word and label measurement, retaining leaf-dependent costs and the post-state. -/
def G53 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n),
    regPauliString n p * regPauliString n q = -(regPauliString n q * regPauliString n p) →
    0 < a → a < ω → 0 < ε → ε ≤ 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r),
      let y := rationalLocalGeneratedRun n p q B a ω t ε i₀
      let raw := localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ
      let law := localInitializedTrial n p q B a ω t ε i₀ s hB ρ
      let M : ℕ := 2 ^ s
      (raw.map (fun z => ((z.1.2.1, z.1.2.2), z.2))) =
        rationalBornTrialLaw s y hy (localPhysicalSuccessSet n) ∧
      law.map (fun z => (z.output, z.core)) =
        rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun z => z.output = none) ≤ ENNReal.ofReal (7/8 : ℝ) ∧
      (∀ (κ : LocalResetLeaf n) (bits : Reg (s+1)) (o : Bool) (k : ℕ),
        raw ((κ, bits, o), k) =
          instrumentPMF (QuantumAlgorithmResearch.DenseHistory.wireResetInstrument
            (localPhysicalQubits n)) ρ.property κ *
            rationalBornTrialLaw s y hy (localPhysicalSuccessSet n) ((bits,o),k)) ∧
      (∀ (r : ℕ) (κ : LocalResetLeaf n) (o : Bool)
          (A : Operator (2 ^ localPhysicalQubits n)),
        (localInitializedInstrument n p q B a ω t ε i₀ r hB).branch (κ,o) A =
          Matrix.trace ((QuantumAlgorithmResearch.DenseHistory.wireResetInstrument
            (localPhysicalQubits n)).branch κ A) •
            outerProduct (relabelState (localPhysicalFinCode n)
              (ProjectiveBranch (Projector (localPhysicalSuccessSet n)) o (y r)))) ∧
      (∀ z ∈ law.support,
        let leaf := observedLeaf 1
          (QuantumAlgorithmResearch.DenseHistory.wireResetProgram (localPhysicalQubits n))
          z.resetLeaf
        z.initializationGates = leaf.gates + (localPhysicalInitializationFlips n i₀).length ∧
        z.initializationMeasurements = leaf.measurements ∧
        z.initializationGates ≤ localPhysicalQubits n + (2+n) ∧
        z.initializationMeasurements = localPhysicalQubits n ∧
        z.labelMeasurements = 1 ∧
        z.core 0 = s+1 ∧ z.core 1 = 0 ∧ z.core 2 ≤ 2*M-1 ∧
        z.core 3 ≤ M*(38*n+83) ∧
        localInitializedQuantumOverhead z ≤ M*(38*n+83) + 2*localPhysicalQubits n + (2+n) + 1 ∧
        (∀ φ, z.output = some φ → Qatlib.Foundations.PureStateMath.Normalized φ ∧
          z.physical.val = outerProduct (relabelState (localPhysicalFinCode n)
            (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
          Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) a ω)) *ᵥ
                (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ)))

/-- G54: a shared unnormalized integer front end computes every actual schedule
from binary rational inputs. Bounds cover payload calls and data widths; parsing,
control, storage and primitive arithmetic time are not silently included. -/
def G54 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    let a := A.value
    let ω := Ω.value
    let t := T.value
    let ε := E.value
    let ζ := Z.value
    let run := computedRawSchedule A Ω T E Z
    let r := run.value
    let L := A.bits + Ω.bits + T.bits + E.bits + Z.bits
    (∀ x ∈ r.fractions, x.Valid) ∧
    r.ratio.value = rationalFrequencyRatio a ω ∧
    r.lower.value = rationalFrequencyLower a ω ∧
    r.roughRadius.value = rationalFamilyRadius a ω ∧
    r.sensitivity.value = rationalFrequencySensitivity a ω t ∧
    r.frequencyBits = rationalCoefficientFrequencyBits a ω t ε ∧
    r.frequency.value = rationalCoefficientFrequency a ω t ε ∧
    r.phaseArgument.value = rationalCoefficientFrequency a ω t ε * t ∧
    r.phaseScale = rationalCoefficientPhaseScale a ω t ε ∧
    r.phasePrecision = rationalCoefficientPhasePrecision a ω t ε ∧
    r.prepareBits = rationalGeneratedPrepareBits a ω ε ∧
    r.tightLower.value = rationalTightFrequencyLower a ω t ε ∧
    r.tightRadius.value = rationalTightFamilyRadius a ω t ε ∧
    r.windowBits = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) ∧
    r.retryFuel = rationalRetryFuel ζ ∧
    run.calls.length ≤ C * (1 + r.frequencyBits + r.phaseScale + r.phasePrecision +
      r.prepareBits + r.windowBits + r.retryFuel) ∧
    (∀ call ∈ run.calls, call.width ≤ C * (L + r.frequencyBits + 1)) ∧
    (∀ x ∈ r.integers, x.natAbs.size ≤ C * (L + r.frequencyBits + 1))

example : G52 := rational_parameter_schedule_envelope
example : G53 := rational_local_initialized_trial
example : G54 := raw_generated_schedule_correct_and_work

-- Tiny magnitude does not imply a short rational representation: keep bit length separate.
example (a ω t ε ζ : ℚ) (ha : 0 < a) (haw : a < ω) (he : 0 < ε)
    (he1 : ε ≤ 1) (hz : 0 < ζ) (hz1 : ζ < 1) :
    0 < rationalPrecisionBits (rationalParameterEnvelope a ω t ε ζ) := by
  have hE := (rational_parameter_schedule_envelope a ω t ε ζ ha haw he he1 hz hz1).1
  apply Nat.clog_pos (by decide)
  apply Nat.lt_ceil.mpr
  norm_num only [Nat.cast_one]
  exact lt_of_lt_of_le (by norm_num) hE

-- Zero and negative numerators use actual totalized inverse and precision branches.
example : (rawScheduleInv ⟨0, 7⟩).value.num = 0 ∧
    (rawScheduleInv ⟨0, 7⟩).value.den = 1 ∧
    (rawScheduleInv ⟨0, 7⟩).calls.length = 4 := by decide
example : (rawScheduleInv ⟨-3, 7⟩).value.num = -7 ∧
    (rawScheduleInv ⟨-3, 7⟩).value.den = 3 ∧
    (rawScheduleInv ⟨-3, 7⟩).calls.length = 4 := by decide
example : (rawSchedulePrecision ⟨-3, 7⟩).value = 0 ∧
    (rawSchedulePrecision ⟨-3, 7⟩).calls.length = 1 := by decide
example : (rawSchedulePrecision ⟨8, 1⟩).value = 3 ∧
    (rawSchedulePrecision ⟨8, 1⟩).calls.length = 7 := by decide
example : (rawSchedulePrecision ⟨9, 1⟩).value = 4 ∧
    (rawSchedulePrecision ⟨9, 1⟩).calls.length = 9 := by decide

-- Retain the unconditional strong semantic consumer as well.
example (A Ω T E Z : BinaryRationalInput) :
    let a := A.value
    let ω := Ω.value
    let t := T.value
    let ε := E.value
    let ζ := Z.value
    let r := (computedRawSchedule A Ω T E Z).value
    (∀ x ∈ r.fractions, x.Valid) ∧
    r.ratio.value = rationalFrequencyRatio a ω ∧
    r.lower.value = rationalFrequencyLower a ω ∧
    r.roughRadius.value = rationalFamilyRadius a ω ∧
    r.sensitivity.value = rationalFrequencySensitivity a ω t ∧
    r.frequencyBits = rationalCoefficientFrequencyBits a ω t ε ∧
    r.frequency.value = rationalCoefficientFrequency a ω t ε ∧
    r.phaseArgument.value = rationalCoefficientFrequency a ω t ε*t ∧
    r.phaseScale = rationalCoefficientPhaseScale a ω t ε ∧
    r.phasePrecision = rationalCoefficientPhasePrecision a ω t ε ∧
    r.prepareBits = rationalGeneratedPrepareBits a ω ε ∧
    r.tightLower.value = rationalTightFrequencyLower a ω t ε ∧
    r.tightRadius.value = rationalTightFamilyRadius a ω t ε ∧
    r.windowBits = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) ∧
    r.retryFuel = rationalRetryFuel ζ := raw_generated_schedule_semantics A Ω T E Z

-- Consume the actual generated front end and the independent envelope theorem.
-- Input representation length remains in the width bound.
example : ∃ C : ℕ, 0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    let b := rationalPrecisionBits
      (rationalParameterEnvelope A.value Ω.value T.value E.value Z.value)
    let L := A.bits + Ω.bits + T.bits + E.bits + Z.bits
    let run := computedRawSchedule A Ω T E Z
    run.calls.length ≤ C * (87*b+3) ∧
    (∀ call ∈ run.calls, call.width ≤ C * (L+19*b+1)) ∧
    (∀ x ∈ run.value.integers, x.natAbs.size ≤ C * (L+19*b+1)) := by
  obtain ⟨C, hC, h⟩ := raw_generated_schedule_correct_and_work
  refine ⟨C, hC, ?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1
  obtain ⟨_, _, _, _, _, hk, _, _, hs, hp, hb, _, _, hw, ht,
      hcalls, hwidth, hout⟩ := h A Ω T E Z ha haw he he1 hz hz1
  obtain ⟨_, hk', hs', hp', hb', hw', ht'⟩ :=
    rational_parameter_schedule_envelope A.value Ω.value T.value E.value Z.value
      ha haw he he1 hz hz1
  refine ⟨hcalls.trans (Nat.mul_le_mul_left C ?_), ?_, ?_⟩
  · rw [hk, hs, hp, hb, hw, ht]
    omega
  · intro call hm
    apply (hwidth call hm).trans
    apply Nat.mul_le_mul_left
    rw [hk]
    omega
  · intro x hm
    apply (hout x hm).trans
    apply Nat.mul_le_mul_left
    rw [hk]
    omega

end Qatlib.Tests.LCHSInitializedSchedule
