import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalGeneratedTrial
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryBudget
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryTail
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! Fresh retries of the actual local physical Born trial.
All failed and successful attempts retain their local receipts. Attempts,
random bits, input calls and local fixed gates remain separate resource units. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

private theorem local_receipt_expectation_eq {A : Type} (p : PMF A)
    (f g : A → ℝ≥0∞) (h : ∀ x ∈ p.support, f x = g x) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p f = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p g := by
  unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation
  apply tsum_congr
  intro x
  by_cases hx : p x = 0
  · simp [hx]
  · rw [h x ((PMF.mem_support_iff p x).mpr hx)]

private theorem local_receipt_expectation_le {A : Type} (p : PMF A)
    (f g : A → ℝ≥0∞) (h : ∀ x ∈ p.support, f x ≤ g x) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p f ≤ Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p g := by
  unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_le_mul' le_rfl (h x ((PMF.mem_support_iff p x).mpr hx))

private theorem local_nat_product_le_ofReal (k m : ℕ) (r : ℝ)
    (h : (k : ℝ) * (m : ℝ) ≤ r) :
    (k : ℝ≥0∞) * (m : ℝ≥0∞) ≤ ENNReal.ofReal r := by
  calc
    (k : ℝ≥0∞) * (m : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) * (m : ℝ)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal h

/-- G45: first-success execution of the genuine local word/Born trial,
including all failed receipts and the expected local-gate bound. -/
theorem rational_local_retry_resources :
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
      (a ω t ε ζ : ℚ) (i₀ : Reg n) (s : ℕ),
      regPauliString n p * regPauliString n q = -(regPauliString n q * regPauliString n p) →
      B ∈ Matrix.unitaryGroup (Reg n) ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
      0 < ζ → ζ < 1 →
      s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
      ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r),
        let trial := rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy
        let fuel := rationalRetryFuel ζ
        let law := rationalRetryRun trial fuel
        let M : ℕ := 2 ^ s
        let C : RationalResourceLedger := ![s + 1, 0, 2 * M - 1, M * (38 * n + 83)]
        let E := fun i : Fin 4 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
          (fun x => (rationalRetryRunLedger x.1 i : ℝ≥0∞))
        let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
        let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
        Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ ledger, x.1 = Sum.inr ledger) ≤ ENNReal.ofReal (ζ : ℝ) ∧
        Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ 8 ∧
        E 0 = ((s + 1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧ E 1 = 0 ∧
        (∀ i : Fin 4, E i ≤ 8 * (C i : ℝ≥0∞)) ∧
        E 3 ≤ ENNReal.ofReal (8 * (32 * D ^ 2 + 2) * (38 * (n : ℝ) + 83)) ∧
        (∀ x ∈ law.support,
          x.2 ≤ fuel ∧ rationalRetryRunLedger x.1 0 = x.2 * (s + 1) ∧
          (∀ i : Fin 4, rationalRetryRunLedger x.1 i ≤ x.2 * C i) ∧
          (∀ φ ledger, x.1 = Sum.inl (φ, ledger) → Qatlib.Foundations.PureStateMath.Normalized φ ∧
            Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
              (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
                Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) a ω)) *ᵥ
                  (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))) := by
  intro n p q B a ω t ε ζ i₀ s hPQ hB ha haω hε hε1 hζ hζ1 hs
  obtain ⟨hy, _, hfail, htrial⟩ := rational_local_generated_trial n p q B a ω t ε i₀ s
    hPQ hB ha haω hε hε1 hs
  let trial := rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy
  let fuel := rationalRetryFuel ζ
  let law := rationalRetryRun trial fuel
  let M : ℕ := 2 ^ s
  let C : RationalResourceLedger := ![s + 1, 0, 2 * M - 1, M * (38 * n + 83)]
  let E := fun i : Fin 4 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
    (fun x => (rationalRetryRunLedger x.1 i : ℝ≥0∞))
  let P := regPauliString n p
  let Q := regPauliString n q
  let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
  let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
  let ρ := staticLchsOutputDensity
    (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))
  let good := fun φ : Qatlib.Foundations.PureStateMath.QState (Reg n) => Qatlib.Foundations.PureStateMath.Normalized φ ∧
    Matrix.traceNorm (outerProduct φ - ρ) ≤ (ε : ℝ)
  have hreceipt : ∀ x ∈ trial.support,
      x.2 0 = s + 1 ∧ (∀ i, x.2 i ≤ C i) ∧ (∀ φ, x.1 = some φ → good φ) := by
    intro x hx
    obtain ⟨hb, hz, hi, hg, hout⟩ := htrial x hx
    refine ⟨hb, ?_, hout⟩
    intro i
    fin_cases i
    · exact hb.le
    · exact hz.le
    · exact hi
    · exact hg
  have hq : ENNReal.ofReal (7 / 8 : ℝ) ≤ 1 := by
    calc
      ENNReal.ofReal (7 / 8 : ℝ) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  have hr := rational_retry_execution_receipts (Qatlib.Foundations.PureStateMath.QState (Reg n)) trial C (s + 1) good
    (ENNReal.ofReal (7 / 8 : ℝ)) fuel hq hfail hreceipt
  have htail : (ENNReal.ofReal (7 / 8 : ℝ)) ^ fuel ≤ ENNReal.ofReal (ζ : ℝ) := by
    rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 7 / 8)]
    exact ENNReal.ofReal_le_ofReal (rational_retry_fuel_bounds ζ hζ hζ1).2.2.2.2.2
  have hattempts : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ 8 :=
    hr.2.1.trans (rational_retry_geometric_sum fuel)
  have hbits : E 0 = ((s + 1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law := by
    calc
      E 0 = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
          (fun x => ((s + 1 : ℕ) : ℝ≥0∞) * (x.2 : ℝ≥0∞)) := by
        apply local_receipt_expectation_eq
        intro x hx
        change (rationalRetryRunLedger x.1 0 : ℝ≥0∞) =
          ((s + 1 : ℕ) : ℝ≥0∞) * (x.2 : ℝ≥0∞)
        rw [(hr.2.2 x hx).2.1, Nat.cast_mul, mul_comm]
      _ = ((s + 1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law :=
        Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul law _ _
  have hbounds (i : Fin 4) : E i ≤ 8 * (C i : ℝ≥0∞) := by
    calc
      E i ≤ Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
          (fun x => (C i : ℝ≥0∞) * (x.2 : ℝ≥0∞)) := by
        apply local_receipt_expectation_le
        intro x hx
        calc
          (rationalRetryRunLedger x.1 i : ℝ≥0∞) ≤
              (x.2 : ℝ≥0∞) * (C i : ℝ≥0∞) := by
            exact_mod_cast (hr.2.2 x hx).2.2.1 i
          _ = (C i : ℝ≥0∞) * (x.2 : ℝ≥0∞) := mul_comm _ _
      _ = (C i : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law :=
        Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul law _ _
      _ ≤ (C i : ℝ≥0∞) * 8 := mul_le_mul' le_rfl hattempts
      _ = 8 * (C i : ℝ≥0∞) := mul_comm _ _
  have hzero : E 1 = 0 := by
    apply le_antisymm
    · simpa [C] using hbounds 1
    · exact zero_le
  obtain ⟨hP, hQ, hPP, hQQ, _⟩ := rational_local_generated_runs n p q B a ω t ε i₀ hB
  have hphysical := rational_sampled_physical_consumer (Reg n) P Q B a ω t ε i₀ s
    hP hQ hPP hQQ hPQ hB ha haω hε hε1 hs
  have hMbound : (M : ℝ) ≤ 32 * D ^ 2 + 2 := hphysical.2.1
  have hlocalReal : (8 : ℝ) * ((M * (38 * n + 83) : ℕ) : ℝ) ≤
      8 * (32 * D ^ 2 + 2) * (38 * (n : ℝ) + 83) := by
    have hm := mul_le_mul_of_nonneg_right hMbound
      (by positivity : (0 : ℝ) ≤ 38 * (n : ℝ) + 83)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using
      mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 8)
  have hlocal : 8 * ((M * (38 * n + 83) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (8 * (32 * D ^ 2 + 2) * (38 * (n : ℝ) + 83)) :=
    local_nat_product_le_ofReal 8 (M * (38 * n + 83)) _ hlocalReal
  exact ⟨hy, hr.1.trans htail, hattempts, hbits, hzero, hbounds,
    (hbounds 3).trans hlocal, hr.2.2⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
