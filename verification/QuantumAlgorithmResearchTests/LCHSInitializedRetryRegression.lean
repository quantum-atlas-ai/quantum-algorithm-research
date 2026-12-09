import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedRetry
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The complete stateful retry contract, with boundary checks for no attempts
and for a previously successful execution. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Qatlib.Tests.LCHSInitializedRetry
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator ENNReal

/-- G55: actual stateful retries feed each failure's physical density into the
next initialized trial, retaining all initialization and measurement costs. -/
def G55 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε ζ : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n),
    regPauliString n p * regPauliString n q = -(regPauliString n q * regPauliString n p) →
    0 < a → a < ω → 0 < ε → ε ≤ 1 → 0 < ζ → ζ < 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r),
      let trial := rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy
      let fuel := rationalRetryFuel ζ
      let law := localInitializedRetryRun n p q B a ω t ε i₀ s hB fuel ρ
      let M : ℕ := 2 ^ s
      let C : RationalResourceLedger := ![s+1, 0, 2*M-1, M*(38*n+83)]
      let Ecore := fun i : Fin 4 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).core i : ℝ≥0∞))
      let ν := Real.sqrt ((ω : ℝ)^2-(a : ℝ)^2)
      let D := 1+(|(ω : ℝ)|+|(a : ℝ)|)/ν
      (∀ k : ℕ,
        (localInitializedRetryRun n p q B a ω t ε i₀ s hB k ρ).map
          (fun x => (localInitializedErase x.1, x.2)) = rationalRetryRun trial k) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ u, x.1 = Sum.inr u) ≤ ENNReal.ofReal (ζ : ℝ) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ 8 ∧
      Ecore 0 = ((s+1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧
      Ecore 1 = 0 ∧ (∀ i : Fin 4, Ecore i ≤ 8*(C i : ℝ≥0∞)) ∧
      Ecore 3 ≤ ENNReal.ofReal (8*(32*D^2+2)*(38*(n : ℝ)+83)) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).initializationGates : ℝ≥0∞)) ≤
          8*((3*n+5 : ℕ) : ℝ≥0∞) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).initializationMeasurements : ℝ≥0∞)) =
          ((2*n+3 : ℕ) : ℝ≥0∞)*Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).labelMeasurements : ℝ≥0∞)) =
          Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => (localInitializedAccumQuantum (localInitializedConfigState x.1) : ℝ≥0∞)) ≤
          ENNReal.ofReal (8*((32*D^2+2)*(38*(n : ℝ)+83)+5*(n : ℝ)+9)) ∧
      (∀ x ∈ law.support,
        let u := localInitializedConfigState x.1
        x.2 ≤ fuel ∧ u.core 0 = x.2*(s+1) ∧ (∀ i : Fin 4, u.core i ≤ x.2*C i) ∧
        u.initializationGates ≤ x.2*(3*n+5) ∧
        u.initializationMeasurements = x.2*(2*n+3) ∧ u.labelMeasurements = x.2 ∧
        localInitializedAccumQuantum u ≤ x.2*(M*(38*n+83)+5*n+9) ∧
        (∀ φ v, x.1 = Sum.inl (φ,v) → Qatlib.Foundations.PureStateMath.Normalized φ ∧
          v.physical.val = outerProduct (relabelState (localPhysicalFinCode n)
            (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
          Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) a ω)) *ᵥ
                (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ)))

example : G55 := rational_local_initialized_retry_resources

-- Zero fuel preserves the actual input density and charges no initialization.
example (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n) :
    localInitializedRetryRun n p q B a ω t ε i₀ s hB 0 ρ =
      PMF.pure (Sum.inr (localInitializedInitial ρ), 0) := rfl

-- Once a success is stored, extra fuel performs no trial or reset and adds no charge.
example (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (s fuel : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (φ : Qatlib.Foundations.PureStateMath.QState (Reg n))
    (u : LocalInitializedAccumulator n) :
    Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution.runFor (localInitializedRetryNext n p q B a ω t ε i₀ s hB)
      fuel (Sum.inl (φ,u)) = PMF.pure (Sum.inl (φ,u),0) :=
  Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution.runFor_halted _ _ _

end Qatlib.Tests.LCHSInitializedRetry
