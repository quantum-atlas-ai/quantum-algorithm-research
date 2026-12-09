import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryPhysical
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! Expected resource receipts of the actual finite retry program.
The external cost remains the number of attempts. Each expectation below reads
the corresponding accumulated receipt, including all failed attempts.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

private theorem receipt_expectation_eq_support {A : Type} (p : PMF A)
    (f g : A → ℝ≥0∞) (h : ∀ x ∈ p.support, f x = g x) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p f = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p g := by
  unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation
  apply tsum_congr
  intro x
  by_cases hx : p x = 0
  · simp [hx]
  · rw [h x ((PMF.mem_support_iff p x).mpr hx)]

private theorem receipt_expectation_le_support {A : Type} (p : PMF A)
    (f g : A → ℝ≥0∞) (h : ∀ x ∈ p.support, f x ≤ g x) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p f ≤ Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p g := by
  unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_le_mul' le_rfl (h x ((PMF.mem_support_iff p x).mpr hx))

private theorem receipt_nat_product_le_ofReal (k n : ℕ) (r : ℝ)
    (h : (k : ℝ) * (n : ℝ) ≤ r) :
    (k : ℝ≥0∞) * (n : ℝ≥0∞) ≤ ENNReal.ofReal r := by
  calc
    (k : ℝ≥0∞) * (n : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) * (n : ℝ)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal h

/-- G38: the same finite retry law retains its physical success guarantee and
has separate expected bit, SELECT, input and fixed-gate receipts. -/
theorem rational_generated_retry_expected_resources :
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
            Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ)) := by
  intro I _ _ P Q B a ω t ε ζ i₀ s hP hQ hPP hQQ hPQ hB ha haω hε hε1 hζ hζ1 hs
  obtain ⟨hy, hfail, hattempts, hsupport⟩ :=
    rational_generated_fresh_retry_consumer I P Q B a ω t ε ζ i₀ s
      hP hQ hPP hQQ hPQ hB ha haω hε hε1 hζ hζ1 hs
  let law := rationalRetryRun (rationalGeneratedTrial P Q B a ω t ε i₀ s hy)
    (rationalRetryFuel ζ)
  let M : ℕ := 2 ^ s
  let C : RationalResourceLedger := ![s + 1, 2 * M - 1, 2 * M - 1, 10 * M - 6]
  let E := fun i : Fin 4 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
    (fun x => (rationalRetryRunLedger x.1 i : ℝ≥0∞))
  let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
  let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
  have hpaths : ∀ x ∈ law.support, ∀ i : Fin 4,
      rationalRetryRunLedger x.1 i ≤ x.2 * C i := by
    intro x hx i
    obtain ⟨_, hb, hd, hi, hf, _⟩ := hsupport x hx
    fin_cases i
    · exact hb.le
    · exact hd
    · exact hi
    · exact hf
  have hbits : E 0 = ((s + 1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law := by
    calc
      E 0 = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
          (fun x => ((s + 1 : ℕ) : ℝ≥0∞) * (x.2 : ℝ≥0∞)) := by
        apply receipt_expectation_eq_support
        intro x hx
        change (rationalRetryRunLedger x.1 0 : ℝ≥0∞) =
          ((s + 1 : ℕ) : ℝ≥0∞) * (x.2 : ℝ≥0∞)
        rw [(hsupport x hx).2.1, Nat.cast_mul, mul_comm]
      _ = ((s + 1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law :=
        Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul law _ _
  have hbounds (i : Fin 4) : E i ≤ 8 * (C i : ℝ≥0∞) := by
    calc
      E i ≤ Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
          (fun x => (C i : ℝ≥0∞) * (x.2 : ℝ≥0∞)) := by
        apply receipt_expectation_le_support
        intro x hx
        calc
          (rationalRetryRunLedger x.1 i : ℝ≥0∞) ≤
              (x.2 : ℝ≥0∞) * (C i : ℝ≥0∞) := by exact_mod_cast hpaths x hx i
          _ = (C i : ℝ≥0∞) * (x.2 : ℝ≥0∞) := mul_comm _ _
      _ = (C i : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law :=
        Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul law _ _
      _ ≤ (C i : ℝ≥0∞) * 8 := mul_le_mul' le_rfl hattempts
      _ = 8 * (C i : ℝ≥0∞) := mul_comm _ _
  have hphysical := rational_sampled_physical_consumer I P Q B a ω t ε i₀ s
    hP hQ hPP hQQ hPQ hB ha haω hε hε1 hs
  have hM : 0 < M := hphysical.1
  have hMbound : (M : ℝ) ≤ 32 * D ^ 2 + 2 := hphysical.2.1
  have hselectReal : (8 : ℝ) * ((2 * M - 1 : ℕ) : ℝ) ≤ 512 * D ^ 2 + 24 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * M)]
    push_cast
    nlinarith only [hMbound]
  have hfixedReal : (8 : ℝ) * ((10 * M - 6 : ℕ) : ℝ) ≤
      2560 * D ^ 2 + 112 := by
    rw [Nat.cast_sub (by omega : 6 ≤ 10 * M)]
    push_cast
    nlinarith only [hMbound]
  have hselect : 8 * ((2 * M - 1 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (512 * D ^ 2 + 24) :=
    receipt_nat_product_le_ofReal 8 (2 * M - 1) _ hselectReal
  have hfixed : 8 * ((10 * M - 6 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (2560 * D ^ 2 + 112) :=
    receipt_nat_product_le_ofReal 8 (10 * M - 6) _ hfixedReal
  refine ⟨hy, hfail, hbits, hbounds, (hbounds 1).trans hselect,
    (hbounds 2).trans hselect, (hbounds 3).trans hfixed, ?_⟩
  intro x hx φ ledger hreturned
  exact (hsupport x hx).2.2.2.2.2 φ ledger hreturned

end QuantumAlgorithmResearch.LCHSCommutatorScaling
