import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratedTrialModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BornTrial
import QuantumAlgorithmResearch.LCHSCommutatorScaling.SampledPhysical
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedCircuitValid
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.HhlAlgorithms.UniformHHL
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The generated numerical word induces an actual trial with a quantum output
and four resource receipts. Failed label outcomes retain their full charges.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

private theorem trial_event_congr_support {A : Type} (p : PMF A) (E F : A → Prop)
    (h : ∀ a ∈ p.support, E a ↔ F a) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p E = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p F := by
  unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation
  apply tsum_congr
  intro a
  change p a * (if E a then 1 else 0) = p a * (if F a then 1 else 0)
  by_cases ha : p a = 0
  · simp [ha]
  · rw [propext (h a ((PMF.mem_support_iff p a).mpr ha))]

private theorem trial_false_bound {A : Type} (p : CostedLaw (A × Bool))
    (hsuccess : (1 / 8 : ℝ) ≤
      (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = true)).toReal) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = false) ≤ ENNReal.ofReal (7 / 8 : ℝ) := by
  have htotal := uniformHHL_bool_event_total (p.map (fun z => (z.1.2, z.2)))
  simp only [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map] at htotal
  have ht : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = true) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _)
  have hf : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = false) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _)
  have hreal :
      (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = true)).toReal +
        (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = false)).toReal = 1 := by
    rw [← ENNReal.toReal_add ht hf, htotal, ENNReal.toReal_one]
  have hbound : (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = false)).toReal ≤ 7 / 8 := by
    linarith
  calc
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = false) =
        ENNReal.ofReal (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1.2 = false)).toReal :=
      (ENNReal.ofReal_toReal hf).symm
    _ ≤ ENNReal.ofReal (7 / 8 : ℝ) := ENNReal.ofReal_le_ofReal hbound

/-- G36: from the original rational parameters, one actual trial returns only
accurate coherent data states, succeeds with probability at least `1/8`, and
records the original word's costs on both successful and failed outcomes. -/
theorem rational_generated_trial_output_and_receipts :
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
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))) := by
  intro I _ _ P Q B a ω t ε i₀ s hP hQ hPP hQQ hPQ hB ha haω hε hε1 hs
  let c := rationalGeneratedCoefficients a ω t ε
  let O := select (phaseAbsorbed (rationalRescaledCoefficients c.1 c.2.1 c.2.2)
    (rationalRescaledUnitaries P Q))
  let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
  let word := rationalGeneratedWord I a ω t ε i₀
  let y := rationalGeneratedRun P Q B a ω t ε i₀
  let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
  let M : ℕ := 2 ^ s
  let ρ := staticLchsOutputDensity
    (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix I I ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))
  obtain ⟨_, _, _, _, _, _, _, hfull, _⟩ :=
    rational_generated_physical_consumer I P Q B a ω t ε i₀
      hP hQ hPP hQQ hPQ hB ha haω hε hε1
  have hO : O ∈ Matrix.unitaryGroup (Option (Fin 2) × I) ℂ :=
    select_unitary _ (phaseAbsorbed_unitary _ _
      (rational_rescaled_unitaries_unitary I P Q hP hQ))
  have hT : T ∈ Matrix.unitaryGroup (Option (Fin 2) × I) ℂ :=
    tensorGate_unitary (Matrix.unitaryGroup (Option (Fin 2)) ℂ).one_mem hB
  have hword (r : ℕ) : PreparedCircuitValid (word r) := (hfull r).1
  have hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalGeneratedRun P Q B a ω t ε i₀ r) := by
    intro r
    exact normalized_applyGate ((hword r).evaluate_unitary hO hT)
      (normalized_ket (none, i₀))
  have hphysical := rational_sampled_physical_consumer I P Q B a ω t ε i₀ s
    hP hQ hPP hQQ hPQ hB ha haω hε hε1 hs
  have hrounds (bits : Reg (s + 1)) :
      let r := (rationalWindowRound s bits).val
      PreparedCircuitValid (word r) ∧
      preparedDataQueries (word r) ≤ 2 * M - 1 ∧
      preparedInputQueries (word r) ≤ 2 * M - 1 ∧
      preparedFixedGates (word r) ≤ 10 * M - 6 ∧
      ProjectiveConditionalState (Projector S) true (y r) =
        (ConditionalState (fun i => y r (none, i))).map
          (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2)))) ∧
      (∀ φ, ConditionalState (fun i => y r (none, i)) = some φ →
        Qatlib.Foundations.PureStateMath.Normalized φ ∧ Matrix.traceNorm (outerProduct φ - ρ) ≤ (ε : ℝ)) :=
    hphysical.2.2.1 bits
  have havg : (1 / 8 : ℝ) ≤ ∑ bits : Reg (s + 1),
      (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
        Qatlib.Foundations.PureStateMath.MeasureProb (y (rationalWindowRound s bits).val) S := hphysical.2.2.2
  let raw := rationalBornTrialLaw s y hy S
  let receipt := fun z : (Reg (s + 1) × Bool) × ℕ =>
    let r := (rationalWindowRound s z.1.1).val
    (if z.1.2 then ConditionalState (fun i => y r (none, i)) else none,
      ![z.2, preparedDataQueries (word r), preparedInputQueries (word r),
        preparedFixedGates (word r)])
  obtain ⟨hjoint, hsuccess, hbits⟩ :=
    rational_born_trial_actual_law (Option (Fin 2) × I) s y hy S
  have htrue (bits : Reg (s + 1)) (n : ℕ)
      (hz : ((bits, true), n) ∈ raw.support) :
      ConditionalState (fun i => y (rationalWindowRound s bits).val (none, i)) ≠ none := by
    have hnz := (PMF.mem_support_iff _ _).mp hz
    change rationalBornTrialLaw s y hy S ((bits, true), n) ≠ 0 at hnz
    have hbranch : ENNReal.ofReal (ProjectiveBranchMass (Projector S) true
        (y (rationalWindowRound s bits).val)) ≠ 0 := by
      intro hzero
      exact hnz (by rw [hjoint, hzero, mul_zero])
    have hp := ENNReal.ofReal_ne_zero_iff.mp hbranch
    change 0 < Qatlib.Foundations.PureStateMath.MeasureProb (Collapse (y (rationalWindowRound s bits).val) S)
      Finset.univ at hp
    rw [measureProb_collapse, Finset.inter_univ] at hp
    have hlabel := (hrounds bits).2.2.2.2.1
    intro hnone
    rw [hnone, Option.map_none] at hlabel
    rw [ProjectiveConditionalState, projectiveBranch_projector,
      conditionalState_collapse hp] at hlabel
    contradiction
  have hnone (z : (Reg (s + 1) × Bool) × ℕ) (hz : z ∈ raw.support) :
      (receipt z).1 = none ↔ z.1.2 = false := by
    rcases z with ⟨⟨bits, o⟩, n⟩
    cases o with
    | false => simp [receipt]
    | true => simp [receipt, htrue bits n hz]
  have hsuccessReal : (1 / 8 : ℝ) ≤
      (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event raw (fun z => z.1.2 = true)).toReal := by
    change (1 / 8 : ℝ) ≤
      (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (rationalBornTrialLaw s y hy S) (fun z => z.1.2 = true)).toReal
    rw [hsuccess, ENNReal.toReal_ofReal (by
      apply Finset.sum_nonneg
      intro bits _
      exact mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _))]
    exact havg
  refine ⟨hy, ?_⟩
  dsimp only
  constructor
  · change Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (raw.map receipt) (fun x => x.1 = none) ≤ _
    rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map,
      trial_event_congr_support raw (fun z => (receipt z).1 = none)
        (fun z => z.1.2 = false) hnone]
    exact trial_false_bound raw hsuccessReal
  · intro x hx
    change x ∈ (raw.map receipt).support at hx
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    rcases z with ⟨⟨bits, o⟩, n⟩
    obtain ⟨_, hd, hi, hf, _, hout⟩ := hrounds bits
    change n = s + 1 ∧
      preparedDataQueries (word (rationalWindowRound s bits).val) ≤ 2 * M - 1 ∧
      preparedInputQueries (word (rationalWindowRound s bits).val) ≤ 2 * M - 1 ∧
      preparedFixedGates (word (rationalWindowRound s bits).val) ≤ 10 * M - 6 ∧ _
    refine ⟨hbits _ hz, hd, hi, hf, ?_⟩
    intro φ hφ
    cases o with
    | false => simp [receipt] at hφ
    | true =>
      change ConditionalState (fun i => y (rationalWindowRound s bits).val (none, i)) =
        some φ at hφ
      exact hout φ hφ

end QuantumAlgorithmResearch.LCHSCommutatorScaling
