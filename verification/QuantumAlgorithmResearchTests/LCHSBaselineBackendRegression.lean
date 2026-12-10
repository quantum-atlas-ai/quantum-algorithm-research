import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalScaling
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalReset
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisectionWidth
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Independent complete contracts: fair normalized baseline, actual reset
and shared integer numerical kernels. Costs keep their declared units. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Qatlib.Tests.LCHSBaselineBackend
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator ENNReal BigOperators

/-- G48: a direct normalized finite local LCU baseline is unchanged by a
positive common coefficient factor, including all-zero data and zero tails. -/
def G48 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (c h d u : ℚ) (b : ℕ) (i₀ : Reg n) (r : ℕ),
    0 < u →
    let scaled := localPhysicalAAWord n p q (u * c) (u * h) (u * d) b i₀ r
    let plain := localPhysicalAAWord n p q c h d b i₀ r
    scaled = plain ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount scaled = Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount plain ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount scaled = Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount plain ∧
    (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
      (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
      Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O scaled *ᵥ ψ = Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O plain *ᵥ ψ)

/-- G49: the exact normalized LCU is unchanged by every positive real factor,
so exponential attenuation may be instantiated without assuming it rational. -/
def G49 : Prop :=
  ∀ (J I : Type) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (c : J → ℂ) (U : J → Matrix I I ℂ) (j₀ : J) (u : ℝ),
    0 < u →
    let scaled := fun j => (u : ℂ) * c j
    coefficientMass scaled = u * coefficientMass c ∧
    coefficientPrepare scaled j₀ = coefficientPrepare c j₀ ∧
    phaseAbsorbed scaled U = phaseAbsorbed c U ∧
    coefficientLCUUnitary scaled U j₀ = coefficientLCUUnitary c U j₀

/-- G50: reuse the actual wire measurement/feedback reset and the paid source
flips to initialize the physical word, including arbitrary unnormalized inputs. -/
def G50 : Prop :=
  ∀ (n : ℕ) (i₀ : Reg n),
    let m := (2 + n) + ((2 + n) - 1)
    let program := QuantumAlgorithmResearch.DenseHistory.wireResetProgram m
    let flips := localPhysicalInitializationFlips n i₀
    observedWellFormed program ∧
    (∀ i : Fin (observedLeafCount program),
      let l := observedLeaf (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) program i
      l.accepted = true ∧ l.queries = 0 ∧ l.measurements = m ∧ l.gates ≤ m) ∧
    reflectionLegal flips ∧ flips.length ≤ 2 + n ∧
    (∀ ρ : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ,
      localPhysicalZeroReset n ρ = Matrix.trace ρ •
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)) ∧
      localPhysicalInitialization n i₀ ρ = Matrix.trace ρ •
        outerProduct (localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀))) ∧
      Matrix.trace (localPhysicalInitialization n i₀ ρ) = Matrix.trace ρ ∧
      (Matrix.trace ρ = 1 → localPhysicalInitialization n i₀ ρ =
        outerProduct (localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀)))))

/-- G51: actual unnormalized integer kernels produce exactly the existing
frequency and PREPARE data. Their traces count integer payload calls only. -/
def G51 : Prop :=
  (∀ (N : ℤ) (D k : ℕ), 0 < D →
    let q : ℚ := (N : ℚ) / (D : ℚ)
    let z := integerDyadicBisection N D k
    z.scale = (2 : ℤ) ^ k ∧ 0 ≤ z.low ∧ z.high = z.low + 1 ∧ z.high ≤ z.scale ∧
    (z.low : ℚ) / z.scale = (rationalSqrtBracket q k).1 ∧
    (z.high : ℚ) / z.scale = (rationalSqrtBracket q k).2.1 ∧
    z.calls.length = 9 * k ∧
    (∀ call ∈ z.calls, call.width ≤ (integerDyadicWorkBound N D k).size)) ∧
  (∀ (N : ℤ) (D k : ℕ), 0 < D →
    let q : ℚ := (N : ℚ) / (D : ℚ)
    let z := integerDyadicPayoff N D k
    0 < z.den ∧ integerDyadicPayoffValue z = rationalPayoffCS q k ∧
    z.calls.length = 18 * k + 8 ∧
    (∀ call ∈ z.calls, call.width ≤ (2 * integerDyadicWorkBound N D k).size)) ∧
  (∀ (a ω t ε : ℚ),
    let q := rationalFrequencyRatio a ω
    let k := rationalCoefficientFrequencyBits a ω t ε
    let z := integerDyadicBisection q.num q.den k
    ω * ((z.high : ℚ) / z.scale) = rationalCoefficientFrequency a ω t ε ∧
    z.calls.length = 9 * k ∧
    (∀ call ∈ z.calls, call.width ≤ (integerDyadicWorkBound q.num q.den k).size)) ∧
  (∀ (a ω t ε : ℚ) (j : Fin 2),
    let c := rationalGeneratedCoefficients a ω t ε
    let w := rationalRescaledWeights c.1 c.2.1 c.2.2
    let q := rationalWeightRatio w j
    let k := rationalGeneratedPrepareBits a ω ε
    let z := integerDyadicPayoff q.num q.den k
    let cs := integerDyadicPayoffValue z
    rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w k j ∧
    0 < z.den ∧ z.calls.length = 18 * k + 8 ∧
    (∀ call ∈ z.calls, call.width ≤ (2 * integerDyadicWorkBound q.num q.den k).size))

example : G48 := local_physical_word_positive_scale
example : G49 := coefficient_lcu_positive_scale
example : G50 := local_physical_initialization_actual
example : G51 := integer_dyadic_generated_consumers

-- The all-zero numerical table has zero tails, but still has scaling invariance.
example (n : ℕ) (p q : Fin n → Fin 4) (b r : ℕ) (i₀ : Reg n) :
    localPhysicalAAWord n p q (7 * 0) (7 * 0) (7 * 0) b i₀ r =
      localPhysicalAAWord n p q 0 0 0 b i₀ r :=
  (local_physical_word_positive_scale n p q 0 0 0 7 b i₀ r (by norm_num)).1

-- Positive real attenuation is not assumed to be rational or bounded away from zero.
example (c : Fin 3 → ℂ) (a t : ℝ) :
    coefficientPrepare (fun j => (Real.exp (-a*t) : ℂ) * c j) 0 =
      coefficientPrepare c 0 :=
  coefficientPrepare_positive_scale c 0 _ (Real.exp_pos _)

-- Arbitrary trace-zero inputs, including unnormalized failure pieces, reset to zero.
example (n : ℕ) (i₀ : Reg n)
    (ρ : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
    (hρ : Matrix.trace ρ = 0) : localPhysicalInitialization n i₀ ρ = 0 := by
  rw [(local_physical_initialization_actual n i₀).2.2.2.2 ρ |>.2.1, hρ, zero_smul]

-- Non-dyadic and unreduced fractions use the same endpoint convention.
example : let z := integerDyadicBisection 2 3 4
    z.low = 13 ∧ z.high = 14 ∧ z.scale = 16 ∧ z.calls.length = 36 := by decide
example : (integerDyadicBisection 2 4 3).low =
    (integerDyadicBisection 1 2 3).low := by decide
example : let z := integerDyadicBisection (-1) 3 3
    z.low = 0 ∧ z.high = 1 ∧ z.scale = 8 := by decide
example : let z := integerDyadicPayoff 1 1 3
    z.cosine = 15 ∧ z.sine = 112 ∧ z.den = 113 ∧ z.calls.length = 62 := by decide
example : integerDyadicPayoffValue (integerDyadicPayoff 1 2 0) = (1, 0) := by
  norm_num [integerDyadicPayoffValue, integerDyadicPayoff, integerDyadicBisection,
    IntegerDyadicCall.value]

-- Actual trace widths are linear in both encoded integer inputs and precision.
example (N : ℤ) (D k : ℕ) (hD : 0 < D) (c : IntegerDyadicCall)
    (hc : c ∈ (integerDyadicPayoff N D k).calls) :
    c.width ≤ N.natAbs.size + D.size + 2*k + 8 :=
  ((integer_dyadic_generated_consumers.2.1 N D k hD).2.2.2 c hc).trans
    (integer_dyadic_work_bound_width N D k).2

-- The fair baseline consumer identifies the ORIGINAL physical matrix exponential.
example
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : ν ≠ 0) (hsq : ν^2 = ω^2 - a^2) :
    let c := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν*t)) (Real.sin (ν*t)/ν)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let physical := fun j => (Real.exp (-a*t) : ℂ) * c j
    (∑ j : Fin 3, physical j • V j) =
      NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) + Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) ∧
    coefficientLCUUnitary physical V 0 = coefficientLCUUnitary c V 0 ∧
    (∀ r : ℕ, staticLchsCompile physical V B 0 i₀ r = staticLchsCompile c V B 0 i₀ r) :=
  physical_normalized_lcu_baseline I P Q B a ω ν t i₀ hPP hQQ hPQ hν hsq

end Qatlib.Tests.LCHSBaselineBackend
