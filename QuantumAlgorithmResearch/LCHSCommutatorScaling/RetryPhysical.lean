import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratedTrial
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryBudget
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryTail
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! Fresh first-success execution of the generated physical algorithm.
Each pending transition re-runs the complete fair-bit/Born trial. The denotational
conditional-state map describes the measured quantum output; it is not a classical
amplitude reconstruction. All attempted words contribute their actual receipts. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped ENNReal Matrix.Norms.L2Operator

/-- G37: finite rational input and failure tolerance determine the complete retry
program, its tail guarantee, first successful coherent output and actual receipts. -/
theorem rational_generated_fresh_retry_consumer :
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
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))) := by
  intro I _ _ P Q B a ω t ε ζ i₀ s hP hQ hPP hQQ hPQ hB ha haω hε hε1 hζ hζ1 hs
  obtain ⟨hy, hfail, hsupport⟩ := rational_generated_trial_output_and_receipts
    I P Q B a ω t ε i₀ s hP hQ hPP hQQ hPQ hB ha haω hε hε1 hs
  let trial := rationalGeneratedTrial P Q B a ω t ε i₀ s hy
  let fuel := rationalRetryFuel ζ
  let M : ℕ := 2 ^ s
  let C : RationalResourceLedger := ![s + 1, 2 * M - 1, 2 * M - 1, 10 * M - 6]
  let ρ := staticLchsOutputDensity
    (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix I I ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))
  let good := fun φ : Qatlib.Foundations.PureStateMath.QState I => Qatlib.Foundations.PureStateMath.Normalized φ ∧
    Matrix.traceNorm (outerProduct φ - ρ) ≤ (ε : ℝ)
  have hreceipt : ∀ x ∈ trial.support,
      x.2 0 = s + 1 ∧ (∀ i, x.2 i ≤ C i) ∧ (∀ φ, x.1 = some φ → good φ) := by
    intro x hx
    obtain ⟨hb, hd, hi, hf, hout⟩ := hsupport x hx
    refine ⟨hb, ?_, hout⟩
    intro i
    fin_cases i
    · exact hb.le
    · exact hd
    · exact hi
    · exact hf
  have hq : ENNReal.ofReal (7 / 8 : ℝ) ≤ 1 := by
    calc
      ENNReal.ofReal (7 / 8 : ℝ) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  have hr := rational_retry_execution_receipts (Qatlib.Foundations.PureStateMath.QState I) trial C (s + 1) good
    (ENNReal.ofReal (7 / 8 : ℝ)) fuel hq hfail hreceipt
  have htail : (ENNReal.ofReal (7 / 8 : ℝ)) ^ fuel ≤ ENNReal.ofReal (ζ : ℝ) := by
    rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 7 / 8)]
    exact ENNReal.ofReal_le_ofReal (rational_retry_fuel_bounds ζ hζ hζ1).2.2.2.2.2
  refine ⟨hy, hr.1.trans htail, hr.2.1.trans (rational_retry_geometric_sum fuel), ?_⟩
  intro x hx
  obtain ⟨hn, hb, hc, hout⟩ := hr.2.2 x hx
  exact ⟨hn, hb, hc 1, hc 2, hc 3, hout⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
