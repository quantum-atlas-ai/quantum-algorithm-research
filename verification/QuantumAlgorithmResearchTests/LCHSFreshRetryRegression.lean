import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryPhysical
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalLabelPreparation
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! Independent contracts, fresh-failure receipts, absorbing success and genuine
label-measurement boundary tests for the generated retry program. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Qatlib.Tests.LCHSFreshRetry
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped ENNReal Matrix.Norms.L2Operator

/-- G32: an actual fresh fair-bit program followed by the actual projective
Born measurement has the exact joint outcome/cost law. -/
def G32 : Prop :=
  ∀ (H : Type) [Fintype H] [DecidableEq H]
    (s : ℕ) (y : ℕ → Qatlib.Foundations.PureStateMath.QState H) (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (y r)) (S : Finset H),
    (∀ (bits : Reg (s + 1)) (o : Bool) (n : ℕ),
      rationalBornTrialLaw s y hy S ((bits, o), n) =
        fairBitsCosted (s + 1) (bits, n) *
          ENNReal.ofReal (ProjectiveBranchMass (Projector S) o
            (y (rationalWindowRound s bits).val))) ∧
    (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (rationalBornTrialLaw s y hy S)
      (fun z => z.1.2 = true) =
      ENNReal.ofReal (∑ bits : Reg (s + 1),
        (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
          Qatlib.Foundations.PureStateMath.MeasureProb (y (rationalWindowRound s bits).val) S)) ∧
    (∀ z ∈ (rationalBornTrialLaw s y hy S).support, z.2 = s + 1)

/-- G33: a rational-only fuel choice converts the actual one-attempt constant
failure bound into any prescribed rational failure tolerance. -/
def G33 : Prop :=
  ∀ ζ : ℚ, 0 < ζ → ζ < 1 →
    let b := rationalPrecisionBits (1 / ζ)
    let fuel := rationalRetryFuel ζ
    fuel = 8 * Nat.clog 2 (Nat.ceil (1 / ζ)) ∧
    0 < fuel ∧ 1 / ζ ≤ (2 : ℚ) ^ b ∧ (2 : ℚ) ^ b < 2 / ζ ∧
    fuel ≤ 8 * ζ.den.size ∧ (7 / 8 : ℝ) ^ fuel ≤ (ζ : ℝ)

/-- G34: two actual finite rational two-qubit gate tables reproduce the
numerical three-label preparation and fix the unused fourth basis state. -/
def G34 : Prop :=
  ∀ (w : Option (Fin 2) → ℚ) (k : ℕ),
    let E := finiteBasisPadding explicitThreeLabelCode
    let U := fun j : Fin 2 => gaussianSmallMatrix (rationalThreeLabelGateData w k j)
    let C := rationalThreeLabelPrepareCircuit w k
    Function.Injective explicitThreeLabelCode ∧ Eᴴ * E = 1 ∧
    (∀ j : Fin 2,
      U j = finiteBasisPadUnitary explicitThreeLabelCode (rationalWeightGate w k j) ∧
      U j ∈ Matrix.unitaryGroup (Reg 2) ℂ ∧
      U j *ᵥ Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2) = Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) ∧
    IsUnitaryCircuit C ∧ QueryCount C = 0 ∧ GateCount C = 2 ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2)),
      Run (1 : Matrix (Reg 2) (Reg 2) ℂ) C (finiteBasisPadState explicitThreeLabelCode ψ) =
        finiteBasisPadState explicitThreeLabelCode (rationalWeightPrepare w k *ᵥ ψ)) ∧
    Run (1 : Matrix (Reg 2) (Reg 2) ℂ) C (Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) =
      Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)

/-- G35: actual first-success execution preserves all trial receipts, success
correctness and timeout mass. The eventual physical consumer must supply its
one-trial hypotheses from the real bit/Born experiment. -/
def G35 : Prop :=
  ∀ (O : Type) (trial : PMF (Option O × RationalResourceLedger))
    (C : RationalResourceLedger) (B : ℕ) (P : O → Prop) (q : ℝ≥0∞) (fuel : ℕ),
    q ≤ 1 → Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event trial (fun x => x.1 = none) ≤ q →
    (∀ x ∈ trial.support,
      x.2 0 = B ∧ (∀ i, x.2 i ≤ C i) ∧ (∀ o, x.1 = some o → P o)) →
    let law := rationalRetryRun trial fuel
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ ledger, x.1 = Sum.inr ledger) ≤ q ^ fuel ∧
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ ∑ k ∈ Finset.range fuel, q ^ k ∧
    (∀ x ∈ law.support,
      x.2 ≤ fuel ∧ rationalRetryRunLedger x.1 0 = x.2 * B ∧
      (∀ i, rationalRetryRunLedger x.1 i ≤ x.2 * C i) ∧
      (∀ o ledger, x.1 = Sum.inl (o, ledger) → P o))

/-- G36: original finite input constructs a normalized actual run and a complete
trial with quantum output and receipts. No normalization or probability promise
is supplied to this consumer. -/
def G36 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω t ε : ℚ) (i₀ : I) (s : ℕ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalGeneratedRun P Q B a ω t ε i₀ r),
      let trial := rationalGeneratedTrial P Q B a ω t ε i₀ s hy
      let M : ℕ := 2 ^ s
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event trial (fun x => x.1 = none) ≤ ENNReal.ofReal (7 / 8 : ℝ) ∧
      (∀ x ∈ trial.support,
        x.2 0 = s + 1 ∧ x.2 1 ≤ 2 * M - 1 ∧ x.2 2 ≤ 2 * M - 1 ∧
        x.2 3 ≤ 10 * M - 6 ∧
        (∀ φ, x.1 = some φ → Qatlib.Foundations.PureStateMath.Normalized φ ∧
          Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix I I ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ)))

/-- G37: fresh first-success retries meet a rational failure tolerance, retain
the first successful coherent state and charge all attempted copies and words. -/
def G37 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω t ε ζ : ℚ) (i₀ : I) (s : ℕ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    0 < ζ → ζ < 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalGeneratedRun P Q B a ω t ε i₀ r),
      let trial := rationalGeneratedTrial P Q B a ω t ε i₀ s hy
      let fuel := rationalRetryFuel ζ
      let law := rationalRetryRun trial fuel
      let M : ℕ := 2 ^ s
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ ledger, x.1 = Sum.inr ledger) ≤
        ENNReal.ofReal (ζ : ℝ) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ 8 ∧
      (∀ x ∈ law.support,
        x.2 ≤ fuel ∧ rationalRetryRunLedger x.1 0 = x.2 * (s + 1) ∧
        rationalRetryRunLedger x.1 1 ≤ x.2 * (2 * M - 1) ∧
        rationalRetryRunLedger x.1 2 ≤ x.2 * (2 * M - 1) ∧
        rationalRetryRunLedger x.1 3 ≤ x.2 * (10 * M - 6) ∧
        (∀ φ ledger, x.1 = Sum.inl (φ, ledger) → Qatlib.Foundations.PureStateMath.Normalized φ ∧
          Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix I I ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ)))


example : G32 := rational_born_trial_actual_law
example : G33 := rational_retry_fuel_bounds
example : G34 := rational_three_label_prepare_local
example : G35 := rational_retry_execution_receipts
example : G36 := rational_generated_trial_output_and_receipts
example : G37 := rational_generated_fresh_retry_consumer

/-- A zero-mass success label is retained with probability zero, not normalized. -/
example (bits : Reg 3) (n : ℕ) :
    rationalBornTrialLaw 2 (fun _ => Qatlib.Foundations.PureStateMath.Ket false) (fun _ => normalized_ket false)
      (∅ : Finset Bool) ((bits, true), n) = 0 := by
  rw [(rational_born_trial_actual_law Bool 2 _ _ ∅).1]
  simp only [ProjectiveBranchMass, projectiveBranch_projector, measureProb_collapse]
  simp [Qatlib.Foundations.PureStateMath.MeasureProb]

/-- A power-of-two failure tolerance selects an actual finite integer budget. -/
example : rationalRetryFuel (1 / 1024 : ℚ) = 80 := by
  norm_num [rationalRetryFuel, rationalPrecisionBits]
  decide

/-- Both failed attempts are charged and timeout remains a pending result. -/
example : rationalRetryRun
    (PMF.pure (none, (![3, 5, 5, 24] : RationalResourceLedger)) :
      PMF (Option ℕ × RationalResourceLedger)) 2 =
    PMF.pure (Sum.inr (![6, 10, 10, 48] : RationalResourceLedger), 2) := by
  simp [rationalRetryRun, rationalRetryNext, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution.runFor,
    Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution.tick, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,
    PMF.pure_bind, PMF.pure_map]
  congr 3
  funext i
  fin_cases i <;> rfl

/-- The first successful trial halts and later fuel incurs no extra charge. -/
example : rationalRetryRun
    (PMF.pure (some 7, (![2, 1, 1, 4] : RationalResourceLedger)) :
      PMF (Option ℕ × RationalResourceLedger)) 3 =
    PMF.pure (Sum.inl (7, (![2, 1, 1, 4] : RationalResourceLedger)), 1) := by
  simp [rationalRetryRun, rationalRetryNext, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution.runFor,
    Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution.tick, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,
    PMF.pure_bind, PMF.pure_map]

/-- The unused label is fixed even at zero precision and with a zero weight table. -/
example : Run (1 : Matrix (Reg 2) (Reg 2) ℂ)
    (rationalThreeLabelPrepareCircuit (fun _ => 0) 0) (Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) =
      Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2) :=
  (rational_three_label_prepare_local (fun _ => 0) 0).2.2.2.2.2.2.2

private def automaticRetryFailure (I : Type) [Fintype I] [DecidableEq I]
    (P Q B : Matrix I I ℂ) (a ω t ε ζ : ℚ) (i₀ : I) (s : ℕ) : Prop :=
  ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalGeneratedRun P Q B a ω t ε i₀ r),
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event
      (rationalRetryRun (rationalGeneratedTrial P Q B a ω t ε i₀ s hy) (rationalRetryFuel ζ))
      (fun x => ∃ ledger, x.1 = Sum.inr ledger) ≤ ENNReal.ofReal (ζ : ℝ)

/-- The public original-input consumer receives neither a bit count nor a
normalization, success-probability or precision certificate. -/
example (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω t ε ζ : ℚ) (i₀ : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (ha : 0 < a) (haω : a < ω)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    automaticRetryFailure I P Q B a ω t ε ζ i₀
      (rationalAmplificationBits (rationalTightFamilyRadius a ω t ε)) := by
  obtain ⟨hy, hp, _, _⟩ := rational_generated_fresh_retry_consumer
    I P Q B a ω t ε ζ i₀ _ hP hQ hPP hQQ hPQ hB ha haω hε hε1 hζ hζ1 rfl
  exact ⟨hy, hp⟩

end Qatlib.Tests.LCHSFreshRetry
