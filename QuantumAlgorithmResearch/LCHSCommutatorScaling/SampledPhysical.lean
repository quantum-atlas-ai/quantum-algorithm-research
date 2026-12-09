import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratedPhysical
import QuantumAlgorithmResearch.LCHSCommutatorScaling.TightRadius
import QuantumAlgorithmResearch.LCHSCommutatorScaling.SampledAmplification
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LabelOutput
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual fair-bit sampling and label-only quantum output for the generated
numerical circuit. The explicit bit count is fixed by an equality to the executable
schedule; it can always be instantiated by that value and reflexivity. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G31: the sampled generated word returns an accurate coherent data state. -/
theorem rational_sampled_physical_consumer :
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω t ε : ℚ) (i₀ : I) (s : ℕ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
    let c := rationalGeneratedCoefficients a ω t ε
    let b := rationalGeneratedPrepareBits a ω ε
    let M : ℕ := 2 ^ s
    let O := select (phaseAbsorbed (rationalRescaledCoefficients c.1 c.2.1 c.2.2)
      (rationalRescaledUnitaries P Q))
    let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
    let word : ℕ → List (Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep (Option (Fin 2) × I)) := fun r => rationalRescaledAAWord I c.1 c.2.1 c.2.2 b i₀ r
    let y : ℕ → Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × I) := fun r => ApplyGate (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T (word r))
      (Qatlib.Foundations.PureStateMath.Ket (none, i₀))
    let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
    0 < M ∧ (M : ℝ) ≤ 32 * D ^ 2 + 2 ∧
    (∀ bits : Reg (s + 1),
      let r := (rationalWindowRound s bits).val
      let v : Qatlib.Foundations.PureStateMath.QState I := fun i => y r (none, i)
      Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedCircuitValid (word r) ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedDataQueries (word r) ≤ 2 * M - 1 ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedInputQueries (word r) ≤ 2 * M - 1 ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedFixedGates (word r) ≤ 10 * M - 6 ∧
      ProjectiveConditionalState (Projector S) true (y r) =
        (ConditionalState v).map (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2)))) ∧
      (∀ φ : Qatlib.Foundations.PureStateMath.QState I, ConditionalState v = some φ →
        Qatlib.Foundations.PureStateMath.Normalized φ ∧ Matrix.traceNorm (outerProduct φ -
          staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix I I ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))) ∧
    (1 / 8 : ℝ) ≤ ∑ bits : Reg (s + 1),
      (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
        Qatlib.Foundations.PureStateMath.MeasureProb (y (rationalWindowRound s bits).val) S := by
  intro I _ _ P Q B a ω t ε i₀ s hP hQ hPP hQQ hPQ hB ha haω hε hε1 hs
  dsimp only
  let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
  let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
  let R := rationalTightFamilyRadius a ω t ε
  let c := rationalGeneratedCoefficients a ω t ε
  let b := rationalGeneratedPrepareBits a ω ε
  let M : ℕ := 2 ^ s
  let w := rationalRescaledWeights c.1 c.2.1 c.2.2
  let β : ℝ := rationalWeightMass w
  let O := select (phaseAbsorbed (rationalRescaledCoefficients c.1 c.2.1 c.2.2)
    (rationalRescaledUnitaries P Q))
  let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
  let A := Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O (rationalWeightLCUWord I w b)
  let C := A * T
  let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
  let word := fun r => rationalRescaledAAWord I c.1 c.2.1 c.2.2 b i₀ r
  let y : ℕ → Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × I) := fun r =>
    ApplyGate (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T (word r)) (Qatlib.Foundations.PureStateMath.Ket (none, i₀))
  obtain ⟨_, _, hβpos, _, _, _, hp0, hrounds, _⟩ :=
    rational_generated_physical_consumer I P Q B a ω t ε i₀
      hP hQ hPP hQQ hPQ hB ha haω hε hε1
  change 0 < β at hβpos
  change 1 / (16 * D ^ 4) ≤ Qatlib.Foundations.PureStateMath.MeasureProb (y 0) S at hp0
  have hmass : 0 < rationalWeightMass w := by
    have hh : (0 : ℝ) < (rationalWeightMass w : ℝ) := hβpos
    exact_mod_cast hh
  obtain ⟨_, _, _, hDR, hRupper⟩ := rational_tight_radius_bounds a ω t ε ha haω hε hε1
  change D ≤ (R : ℝ) at hDR
  change (R : ℝ) ≤ 2 * D at hRupper
  obtain ⟨_, _, _, hν, _, _, _, _⟩ := rational_frequency_actual_bounds_and_precision a ω ha haω
  have hD1 : 1 ≤ D := by
    have hh : 0 ≤ (|(ω : ℝ)| + |(a : ℝ)|) / ν := by positivity
    dsimp only [D]
    linarith
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) hD1
  have hR1 : 1 ≤ R := by exact_mod_cast hD1.trans hDR
  have hR : 0 < (R : ℝ) := hD.trans_le hDR
  obtain ⟨_, _, _, _, _, henc⟩ := rational_rescaled_actual_block_encoding I P Q
    (a : ℝ) (ω : ℝ) (Real.cos (ν * (t : ℝ))) (Real.sin (ν * (t : ℝ)) / ν)
    c.1 c.2.1 c.2.2 b hP hQ hβpos
  have hA : A ∈ Matrix.unitaryGroup (Option (Fin 2) × I) ℂ := henc.unitary
  have hT : T ∈ Matrix.unitaryGroup (Option (Fin 2) × I) ℂ :=
    tensorGate_unitary (Matrix.unitaryGroup (Option (Fin 2)) ℂ).one_mem hB
  have hC : C ∈ Matrix.unitaryGroup (Option (Fin 2) × I) ℂ :=
    (Matrix.unitaryGroup _ ℂ).mul_mem hA hT
  have hrun (r : ℕ) : y r =
      Run (preparedMark S) (preparedAACircuit C (none, i₀) r) (Qatlib.Foundations.PureStateMath.Ket (none, i₀)) :=
    (rational_rescaled_expanded_amplification I P Q B c.1 c.2.1 c.2.2 b i₀ r
      hP hQ hB hmass).2.2.2.2.2
  have hzero : y 0 = preparedAAState C (none, i₀) := by
    rw [hrun]
    simp only [preparedAACircuit, RepeatCircuit, List.append_nil,
      run_gate, run_nil, preparedAAState]
  have hpR : 1 / (16 * (R : ℝ) ^ 4) ≤ Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState C (none, i₀)) S := by
    rw [← hzero]
    apply LE.le.trans _ hp0
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hDR 4) (by norm_num))
  have hsample := rational_sampled_amplification_success (Option (Fin 2) × I)
    C (none, i₀) S R hC hR1 hpR
  change s = rationalAmplificationBits R at hs
  dsimp only at hsample
  rw [← hs] at hsample
  obtain ⟨_, hMbound, havg⟩ := hsample
  have hM : 0 < M := by dsimp [M]; positivity
  have hMreal : (M : ℝ) ≤ 32 * D ^ 2 + 2 := by
    have hm : (M : ℝ) ≤ 8 * (R : ℝ) ^ 2 + 2 := by
      simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using hMbound
    have hsq := pow_le_pow_left₀ hR.le hRupper 2
    nlinarith
  refine ⟨hM, hMreal, ?_, ?_⟩
  · intro bits
    let r := (rationalWindowRound s bits).val
    have hrM : r < M := (rationalWindowRound s bits).isLt
    obtain ⟨hv, hd, hi, hf, he⟩ := hrounds r
    obtain ⟨hlabel, hstate⟩ := rational_label_conditional_output I (Option (Fin 2)) (y r) none
    refine ⟨hv, ?_, ?_, ?_, hlabel, ?_⟩
    · rw [hd]; omega
    · rw [hi]; omega
    · rw [hf]; omega
    · intro φ hφ
      obtain ⟨hp, hnorm, hdensity⟩ := hstate φ hφ
      refine ⟨hnorm, ?_⟩
      rw [hdensity]
      exact he hp
  · change (1 / 8 : ℝ) ≤ ∑ bits : Reg (s + 1),
      (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
        Qatlib.Foundations.PureStateMath.MeasureProb (y (rationalWindowRound s bits).val) S
    simp_rw [hrun]
    exact havg

end QuantumAlgorithmResearch.LCHSCommutatorScaling
