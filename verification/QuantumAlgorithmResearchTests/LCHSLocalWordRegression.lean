import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryExpected
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWord
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! Independent complete contracts for actual resource expectations and the
finite local realization, including all-zero coefficient and empty-data cases. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Qatlib.Tests.LCHSLocalWord
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator ENNReal

/-- G38: expectations of the actual accumulated ledger, with the same physical
output and failure event as the fresh retry program. -/
def G38 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω t ε ζ : ℚ) (i₀ : I) (s : ℕ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    0 < ζ → ζ < 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalGeneratedRun P Q B a ω t ε i₀ r),
      let law := rationalRetryRun (rationalGeneratedTrial P Q B a ω t ε i₀ s hy)
        (rationalRetryFuel ζ)
      let M : ℕ := 2 ^ s
      let C : RationalResourceLedger := ![s + 1, 2 * M - 1, 2 * M - 1, 10 * M - 6]
      let E := fun i : Fin 4 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => (rationalRetryRunLedger x.1 i : ℝ≥0∞))
      let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
      let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ ledger, x.1 = Sum.inr ledger) ≤
        ENNReal.ofReal (ζ : ℝ) ∧
      E 0 = ((s + 1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧
      (∀ i : Fin 4, E i ≤ 8 * (C i : ℝ≥0∞)) ∧
      E 1 ≤ ENNReal.ofReal (512 * D ^ 2 + 24) ∧
      E 2 ≤ ENNReal.ofReal (512 * D ^ 2 + 24) ∧
      E 3 ≤ ENNReal.ofReal (2560 * D ^ 2 + 112) ∧
      (∀ x ∈ law.support, ∀ φ ledger, x.1 = Sum.inl (φ, ledger) →
        Qatlib.Foundations.PureStateMath.Normalized φ ∧ Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
          (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix I I ℂ) +
            Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))

/-- G39: actual finite local tables implement the full phase-absorbed Pauli
SELECT on every coherent input; the unused fourth label is fixed. -/
def G39 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ),
    let codes := localPauliSelectCodes n p q c h d
    let C := localSelectCircuit codes
    let E := localLabelDataPadding n
    let O := select (phaseAbsorbed (rationalRescaledCoefficients c h d)
      (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q)))
    Function.Injective (localLabelDataCode n) ∧ Eᴴ * E = 1 ∧
    (∀ g : LocalSelectCode n, localSelectMatrix g ∈ Matrix.unitaryGroup (Reg 2 × Reg n) ℂ) ∧
    codes.length = 2 * n + 1 ∧ IsUnitaryCircuit C ∧ QueryCount C = 0 ∧
    GateCount C = 2 * n + 1 ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n),
      Run (1 : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) C (E *ᵥ ψ) = E *ᵥ (O *ᵥ ψ)) ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg n),
      Run (1 : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) C
        (TensorState (Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) ψ) =
          TensorState (Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) ψ)

/-- G40: a paid local source reflection for any known binary basis source,
including clean workspace restoration and its finite one-wire alphabet. -/
def G40 : Prop :=
  ∀ (n : ℕ) (x : Reg n),
    let gs := localSourceSteps n x
    reflectionLegal gs ∧ gs.length ≤ 34 * n + 4 ∧
    (∀ w U, Sum.inl (w, U) ∈ gs → sourceOneWireAlphabet U) ∧
    QueryCount (reflectionCompile gs) = 0 ∧
    GateCount (reflectionCompile gs) = gs.length ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg n),
      Run (1 : Matrix (Reg (n + (n - 1))) (Reg (n + (n - 1))) ℂ)
        (reflectionCompile gs) (reflectionEmbed n ψ) =
          reflectionEmbed n (ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket x))) ψ))

/-- G41: the same numerical amplification word has an actual local expansion
with clean workspace restoration, paid input queries and a linear gate budget. -/
def G41 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (c h d : ℚ) (b : ℕ) (i₀ : Reg n) (r : ℕ),
    B ∈ Matrix.unitaryGroup (Reg n) ℂ →
    let word := localPhysicalAAWord n p q c h d b i₀ r
    let O := select (phaseAbsorbed (rationalRescaledCoefficients c h d)
      (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q)))
    let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
    let source := localSourceSteps (2 + n)
      (localDataJoin n (explicitThreeLabelCode none, i₀))
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount word = 2 * r + 1 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word =
      (2 * r + 1) * (2 * n + 5) + r * (source.length + 1) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word ≤ r * (38 * n + 83) + 2 * n + 5 ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n),
      Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate (localPhysicalInput n B) word *ᵥ localPhysicalEmbed n ψ =
        localPhysicalEmbed n
          (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T
            (rationalRescaledAAWord (Reg n) c h d b i₀ r) *ᵥ ψ))


example : G38 := rational_generated_retry_expected_resources
example : G39 := local_pauli_select_actual
example : G40 := local_source_reflection_actual
example : G41 := local_physical_word_actual

/-- The phase of a zero imaginary coefficient is exactly one. -/
example : rationalImagSignPhase 0 = (1, 0) := by decide

/-- The empty data register still executes the finite label phase instruction. -/
example : (localPauliSelectCodes 0 Fin.elim0 Fin.elim0 0 0 0).length = 1 := rfl

/-- Nonzero Pauli instructions retain both their explicit data-wire addresses. -/
example : (localPauliSelectCodes 1 (fun _ => 1) (fun _ => 3) 0 (-2) 0).length = 3 := rfl

/-- A known nonzero source uses the same actual clean reflection, on arbitrary
coherent inputs, rather than silently switching its reference ket to zero. -/
example (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 1)) :
    Run (1 : Matrix (Reg (1 + (1 - 1))) (Reg (1 + (1 - 1))) ℂ)
      (reflectionCompile (localSourceSteps 1 (fun _ => true))) (reflectionEmbed 1 ψ) =
    reflectionEmbed 1 (ApplyGate
      (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 1 => true)))) ψ) :=
  (local_source_reflection_actual 1 (fun _ => true)).2.2.2.2.2 ψ

/-- Zero coefficients and zero numerical precision remain valid local programs;
this construction does not import a positive-mass or approximation promise. -/
example : Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
    (localPhysicalAAWord 1 (fun _ => 1) (fun _ => 3) 0 0 0 0 (fun _ => true) 2) :=
  (local_physical_word_actual 1 (fun _ => 1) (fun _ => 3) 1 0 0 0 0
    (fun _ => true) 2 (by simp)).1

end Qatlib.Tests.LCHSLocalWord
