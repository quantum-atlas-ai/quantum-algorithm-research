import QuantumAlgorithmResearch.LCHSCommutatorScaling.SampledPhysical
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerCoefficients
import QuantumAlgorithmResearch.LCHSCommutatorScaling.TightRadius
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitWindow
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independent contracts and finite-input consumers of the generated algorithm. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Qatlib.Tests.LCHSGeneratedAlgorithm
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator

/-- G22: finite rational phase and frequency errors propagate to the actual three
coefficients; the lower frequency bound is explicit and paid by G23. -/
def G22 : Prop :=
  ∀ (a ω t νhat ℓ : ℚ) (ν eν eφ : ℝ) (z : GaussianRat),
    0 < ℓ → (ℓ : ℝ) ≤ ν → ℓ ≤ νhat →
    |(νhat : ℝ) - ν| ≤ eν →
    ‖gaussianRatComplex z -
      Complex.exp (((νhat * t : ℚ) : ℂ) * Complex.I)‖ ≤ eφ →
    rationalRescaledCoefficientError (a : ℝ) (ω : ℝ)
      (Real.cos (ν * (t : ℝ))) (Real.sin (ν * (t : ℝ)) / ν)
      z.1 (ω * z.2 / νhat) (a * z.2 / νhat) ≤
      eφ * (1 + (|(ω : ℝ)| + |(a : ℝ)|) / (ℓ : ℝ)) +
      eν * (|(t : ℝ)| + (|(ω : ℝ)| + |(a : ℝ)|) *
        (|(t : ℝ)| / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2))

/-- G23: the actual rational bisection supplies frequency bounds and a precision
chosen from a rational tolerance, without an approximation promise. -/
def G23 : Prop :=
  ∀ (a ω : ℚ), 0 < a → a < ω →
    let q := rationalFrequencyRatio a ω
    let L := rationalFrequencyLower a ω
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    0 < q ∧ q < 1 ∧ 0 < L ∧ 0 < ν ∧
    ν ^ 2 = (ω : ℝ) ^ 2 - (a : ℝ) ^ 2 ∧ (L : ℝ) ≤ ν ∧
    (∀ k : ℕ, ν ≤ (rationalFrequencyUpper a ω k : ℝ) ∧
      rationalFrequencyUpper a ω k ≤ ω ∧
      |(rationalFrequencyUpper a ω k : ℝ) - ν| ≤ (ω : ℝ) / (2 : ℝ) ^ k) ∧
    (∀ ε : ℚ, 0 < ε →
      |(rationalFrequencyUpper a ω (rationalPrecisionBits (ω / ε)) : ℝ) - ν| ≤
        (ε : ℝ))

/-- G24: automatic coefficient generation from finite rational input. No frequency,
phase, or coefficient approximation promise is an input to this statement. -/
def G24 : Prop :=
  ∀ (a ω t ε : ℚ), 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let R : ℝ := rationalFamilyRadius a ω
    let c := rationalGeneratedCoefficients a ω t ε
    1 ≤ R ∧ 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν ≤ R ∧
    rationalRescaledCoefficientError (a : ℝ) (ω : ℝ)
      (Real.cos (ν * (t : ℝ))) (Real.sin (ν * (t : ℝ)) / ν)
      c.1 c.2.1 c.2.2 ≤ (ε : ℝ) / (8 * R)

/-- G25: the actual fair-bit source has exactly the half-zero/half-uniform
window law and charges all `s+1` bits. Any success or cost observable can consume it. -/
def G25 : Prop :=
  ∀ s : ℕ,
    (∀ (j : Fin (2 ^ s)) (n : ℕ),
      rationalWindowLaw s (j, n) =
        if n = s + 1 then
          ENNReal.ofReal (staticLchsIterationWeight (2 ^ s) j)
        else 0) ∧
    (∀ f : Fin (2 ^ s) → ℝ,
      (∑ bits : Reg (s + 1),
        (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
          f (rationalWindowRound s bits)) =
        (∑ j : Fin (2 ^ s), staticLchsIterationWeight (2 ^ s) j * f j))

/-- G26: the computed frequency interval supplies a radius within a constant
factor of the true radius, preserving quadratic amplification dependence. -/
def G26 : Prop :=
  ∀ (a ω t ε : ℚ), 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    let L1 := rationalTightFrequencyLower a ω t ε
    let R1 := rationalTightFamilyRadius a ω t ε
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
    0 < L1 ∧ (L1 : ℝ) ≤ ν ∧ ν ≤ 2 * (L1 : ℝ) ∧
      D ≤ (R1 : ℝ) ∧ (R1 : ℝ) ≤ 2 * D

/-- G27: original rational parameters automatically supply the actual numerical
word and its physical error guarantee, with no input accuracy promise. -/
def G27 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω t ε : ℚ) (i₀ : I),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let coeff := rationalGeneratedCoefficients a ω t ε
    let c' := coeff.1
    let h' := coeff.2.1
    let d' := coeff.2.2
    let b := rationalGeneratedPrepareBits a ω ε
    let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
    let δ := rationalRescaledCoefficientError a ω
      (Real.cos (ν * t)) (Real.sin (ν * t) / ν) c' h' d'
    let w := rationalRescaledWeights c' h' d'
    let β : ℝ := (rationalWeightMass w : ℚ)
    let η := δ + 128 * β / (2 : ℝ) ^ b
    let O := select (phaseAbsorbed (rationalRescaledCoefficients c' h' d')
      (rationalRescaledUnitaries P Q))
    let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
    let word := fun r => rationalRescaledAAWord I c' h' d' b i₀ r
    let y := fun r => ApplyGate (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T (word r))
      (Qatlib.Foundations.PureStateMath.Ket (none, i₀))
    let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
    let m := staticLchsWindow β (1 / D)
    η ≤ 1 / (2 * D) ∧ 4 * η * D ≤ (ε : ℝ) ∧
    0 < β ∧ β ≤ D + δ ∧ 0 < m ∧ (m : ℝ) ≤ 2 * D * (D + δ) + 1 ∧
    1 / (16 * D ^ 4) ≤ Qatlib.Foundations.PureStateMath.MeasureProb (y 0) S ∧
    (∀ r : ℕ,
      Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedCircuitValid (word r) ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedDataQueries (word r) = 2 * r + 1 ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedInputQueries (word r) = 2 * r + 1 ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedFixedGates (word r) = 10 * r + 4 ∧
      (0 < Qatlib.Foundations.PureStateMath.MeasureProb (y r) S →
        Matrix.traceNorm
          (staticLchsOutputDensity (fun i => y r (none, i)) -
            staticLchsOutputDensity
              (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix I I ℂ) +
                Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))) ∧
    (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j * Qatlib.Foundations.PureStateMath.MeasureProb (y j.val) S


/-- G28: an actual integer implementation returns the same generated phase,
with explicit Taylor, first-rounding and every squaring-prefix data widths.
This statement does not assert total bit-time. -/
def G28 : Prop :=
  (∀ (θ : ℚ) (s h : ℕ), |θ| ≤ (2 : ℚ) ^ s / 2 →
    let p := 2 * s + 2 + h
    let D := θ.den * 2 ^ s
    let W := (p + 1) * (D.size + (p + 1).size) + 2
    let H := QuantumAlgorithmResearch.DenseHistory.integerTaylorRecord θ.num D p
    let Z := fun n => QuantumAlgorithmResearch.DenseHistory.integerDyadicSquares
      (2 ^ p) (QuantumAlgorithmResearch.DenseHistory.integerHornerRound (2 ^ p) H) n
    QuantumAlgorithmResearch.DenseHistory.integerDyadicValue p
        (QuantumAlgorithmResearch.DenseHistory.integerPhase θ s p) =
      QuantumAlgorithmResearch.DenseHistory.rationalPhaseApprox θ s p ∧
    H.re.natAbs.size ≤ W ∧ H.im.natAbs.size ≤ W ∧ H.den.size ≤ W ∧
    (H.re * (2 ^ p : ℕ)).natAbs.size ≤ W + p + 1 ∧
    (H.im * (2 ^ p : ℕ)).natAbs.size ≤ W + p + 1 ∧
    (∀ n : ℕ, n ≤ s →
      (Z n).1.natAbs.size ≤ p + 2 ∧ (Z n).2.natAbs.size ≤ p + 2 ∧
      ((Z n).1 * (Z n).1).natAbs.size ≤ 2 * p + 4 ∧
      ((Z n).2 * (Z n).2).natAbs.size ≤ 2 * p + 4 ∧
      ((Z n).1 * (Z n).2).natAbs.size ≤ 2 * p + 4 ∧
      ((Z n).1 * (Z n).1 - (Z n).2 * (Z n).2).natAbs.size ≤ 2 * p + 4 ∧
      ((Z n).1 * (Z n).2 + (Z n).1 * (Z n).2).natAbs.size ≤ 2 * p + 4)) ∧
  (∀ a ω t ε : ℚ,
    let θ := rationalCoefficientFrequency a ω t ε * t
    let s := rationalCoefficientPhaseScale a ω t ε
    let p := rationalCoefficientPhasePrecision a ω t ε
    QuantumAlgorithmResearch.DenseHistory.integerDyadicValue p
      (QuantumAlgorithmResearch.DenseHistory.integerPhase θ s p) =
      rationalGeneratedPhase a ω t ε)

/-- G29: the fair-bit window is chosen from a rational radius and attains the
constant success rate with a quadratic, explicitly bounded window. -/
def G29 : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (A : Matrix J J ℂ)
    (x₀ : J) (S : Finset J) (R : ℚ),
    A ∈ Matrix.unitaryGroup J ℂ → 1 ≤ R →
    1 / (16 * (R : ℝ) ^ 4) ≤ Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState A x₀) S →
    let s := rationalAmplificationBits R
    let M := 2 ^ s
    0 < M ∧ (M : ℝ) ≤ 8 * (R : ℝ) ^ 2 + 2 ∧
    (1 / 8 : ℝ) ≤ ∑ bits : Reg (s + 1),
      (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
        Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S)
          (preparedAACircuit A x₀ (rationalWindowRound s bits).val) (Qatlib.Foundations.PureStateMath.Ket x₀)) S

/-- G30: measuring only the chosen label preserves a coherent conditional data
state; the actual returned state's density is the one used by G27. -/
def G30 : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (y : Qatlib.Foundations.PureStateMath.QState (J × I)) (j₀ : J),
    let S := Finset.univ.filter (fun x : J × I => x.1 = j₀)
    let v := fun i => y (j₀, i)
    ProjectiveConditionalState (Projector S) true y =
      (ConditionalState v).map (TensorState (Qatlib.Foundations.PureStateMath.Ket j₀)) ∧
    (∀ φ : Qatlib.Foundations.PureStateMath.QState I, ConditionalState v = some φ →
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S ∧ Qatlib.Foundations.PureStateMath.Normalized φ ∧ outerProduct φ = staticLchsOutputDensity v)

/-- G31: actual fair bits select an automatically generated numerical word;
only the label is measured and every returned coherent data state is accurate. -/
def G31 : Prop :=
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
        Qatlib.Foundations.PureStateMath.MeasureProb (y (rationalWindowRound s bits).val) S

example : G22 := rational_rescaled_coefficient_generation
example : G23 := rational_frequency_actual_bounds_and_precision
example : G24 := rational_generated_coefficient_error
example : G25 := rational_window_actual_joint_law_and_expectation
example : G26 := rational_tight_radius_bounds
example : G27 := rational_generated_physical_consumer
example : G28 := rational_integer_phase_data_widths
example : G29 := rational_sampled_amplification_success
example : G30 := rational_label_conditional_output
example : G31 := rational_sampled_physical_consumer

/-- Zero bisection precision still gives a positive upper frequency. -/
example : rationalFrequencyUpper 3 5 0 = 5 := by
  norm_num [rationalFrequencyUpper, rationalSqrtBracket]

/-- The one-bit window always chooses zero and charges that bit. -/
example : rationalWindowLaw 0 (⟨0, by norm_num⟩, 1) = 1 := by
  rw [(rational_window_actual_joint_law_and_expectation 0).1]
  norm_num [staticLchsIterationWeight]

/-- An impossible bit ledger has no probability mass. -/
example (j : Fin (2 ^ 3)) : rationalWindowLaw 3 (j, 3) = 0 := by
  rw [(rational_window_actual_joint_law_and_expectation 3).1]
  norm_num

/-- Near the critical gap, irrational frequency and negative time are supported. -/
example :
    let a : ℚ := 999 / 1000
    let ν := Real.sqrt (1 - (a : ℝ) ^ 2)
    let R : ℝ := rationalFamilyRadius a 1
    let c := rationalGeneratedCoefficients a 1 (-3) (1 / 1024)
    rationalRescaledCoefficientError (a : ℝ) 1
      (Real.cos (ν * (-3))) (Real.sin (ν * (-3)) / ν)
      c.1 c.2.1 c.2.2 ≤ (1 : ℝ) / 1024 / (8 * R) := by
  have h := (rational_generated_coefficient_error (999 / 1000) 1 (-3) (1 / 1024)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg, one_pow] using h

/-- Stating the original automatic-input endpoint as a function of the bit count
keeps dependent register types symbolic during elaboration. -/
private def sampledSuccess (I : Type) [Fintype I] [DecidableEq I]
    (P Q B : Matrix I I ℂ) (a ω t ε : ℚ) (i₀ : I) (s : ℕ) : Prop :=
  let c := rationalGeneratedCoefficients a ω t ε
  let b := rationalGeneratedPrepareBits a ω ε
  let O := select (phaseAbsorbed (rationalRescaledCoefficients c.1 c.2.1 c.2.2)
    (rationalRescaledUnitaries P Q))
  let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
  let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
  (1 / 8 : ℝ) ≤ ∑ bits : Reg (s + 1),
    (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
      Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T
        (rationalRescaledAAWord I c.1 c.2.1 c.2.2 b i₀
          (rationalWindowRound s bits).val)) (Qatlib.Foundations.PureStateMath.Ket (none, i₀))) S

/-- No bit-count or approximation promise is supplied by this consumer. -/
example (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω t ε : ℚ) (i₀ : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ)
    (ha : 0 < a) (haω : a < ω) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    sampledSuccess I P Q B a ω t ε i₀
      (rationalAmplificationBits (rationalTightFamilyRadius a ω t ε)) := by
  exact (rational_sampled_physical_consumer I P Q B a ω t ε i₀ _
    hP hQ hPP hQQ hPQ hB ha haω hε hε1 rfl).2.2.2

end Qatlib.Tests.LCHSGeneratedAlgorithm
