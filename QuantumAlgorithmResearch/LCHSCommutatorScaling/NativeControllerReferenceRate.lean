import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReferenceSuccess
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! Probability bounds for the existing fine-label capped reference.

The rate is identified with the actual raw failed-label event. This event is
contained in receipt output-none, but the converse is deliberately NOT used:
an accepted zero-mass branch can also have an output-none representative.
No failure-state equality or branch normalization is required. The original
producer's family window and retry cap are retained throughout. These are
reference-mass theorems; actual controller execution remains a separate proof.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ReferenceRate
open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ComplexOrder ENNReal

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps
  NativeWord.expectedOutput NativeInitialized.emittedSteps rationalLocalGeneratedRun Matrix.trace

private theorem real_fair_nonneg (s : ℕ) : 0 ≤ 1/(2:ℝ)^(s+1) :=
  div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)

private theorem fair_ofReal (s : ℕ) :
    ((2:ℝ≥0∞)^(s+1))⁻¹=ENNReal.ofReal (1/(2:ℝ)^(s+1)) := by
  symm
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- Exact failed-label event of any actual finite initialized instrument
family. Both the reset leaf and all four fine labels remain in the finite sum.
The real fair-bit law, including its cost coordinate, is marginalized here. -/
theorem raw_failed_event_sum (n s : ℕ)
    (J : ℕ → Instrument (NativeInitialized.Outcome n)
      (NativeInitialized.Dimension n) (NativeInitialized.Dimension n))
    (ρ : NativeInitialized.Density n) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (NativeInitialized.rawLaw n s J ρ)
      (fun raw => FineLabel.accept raw.1.2.2=false) =
      ∑ bits : Reg (s+1),∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
        ENNReal.ofReal (if FineLabel.accept z then 0 else
          (1/(2:ℝ)^(s+1))*
            instrumentProb (J (rationalWindowRound s bits).val) ρ.val (κ,z)) := by
  let f : Reg (s+1) → ℝ≥0∞ := fun bits =>
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (instrumentPMF (J (rationalWindowRound s bits).val) ρ.property)
      (fun out => FineLabel.accept out.2=false)
  have he : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (NativeInitialized.rawLaw n s J ρ)
      (fun raw => FineLabel.accept raw.1.2.2=false) =
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (fairBitsCosted (s+1)) (fun x => f x.1) := by
    rw [NativeInitialized.rawLaw,Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_bind_general]
    apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_congr
    intro x
    rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
  have hf (bits : Reg (s+1)) : f bits =
      ∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
        if FineLabel.accept z then 0 else
          ENNReal.ofReal (instrumentProb (J (rationalWindowRound s bits).val) ρ.val (κ,z)) := by
    simp only [f,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation,tsum_fintype,instrumentPMF_apply]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro κ _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : FineLabel.accept z <;> simp [hz]
  rw [he,←Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_map (fairBitsCosted (s+1)) Prod.fst f,
    fairBitsCosted_output]
  simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation,tsum_fintype,PMF.uniformOfFintype'_apply,
    card_reg,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bits _
  apply Finset.sum_congr rfl
  intro κ _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : FineLabel.accept z
  · simp only [if_pos hz,mul_zero,ENNReal.ofReal_zero]
  · rw [if_neg hz,if_neg hz,ENNReal.ofReal_mul (real_fair_nonneg s),fair_ofReal]

private theorem rate_finite_sum (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (J : ℕ → Instrument (NativeInitialized.Outcome n)
      (NativeInitialized.Dimension n) (NativeInitialized.Dimension n))
    (hJ : ∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome),
      (J r).branch (κ,z)=NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z) :
    ReferenceSuccess.failureRate A Ω T E Z n p q i₀ B =
      ∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z+1),
        ∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
          if FineLabel.accept z then 0 else
            (1/(2:ℝ)^(NativeInitialized.windowBits A Ω T E Z+1))*
              instrumentProb (J (rationalWindowRound
                (NativeInitialized.windowBits A Ω T E Z) bits).val)
                (ReferenceSuccess.seedDensity n) (κ,z) := by
  unfold ReferenceSuccess.failureRate ReferenceSuccess.qComplex
    ReferenceSuccess.failureFunctional
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro bits _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro κ _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : FineLabel.accept z
  · simp only [if_pos hz,Complex.zero_re]
  · rw [if_neg hz,if_neg hz]
    have hc : 1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1) =
        ((1/(2:ℝ)^(NativeInitialized.windowBits A Ω T E Z+1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_ofNat]
    rw [ReferenceMass.trialQuantum,Matrix.trace_smul,smul_eq_mul,hc]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [instrumentProb,hJ]

/-- The scalar in the exact geometric formula is precisely a failed-label
probability of the same actual instrument, tested on one mathematical density. -/
theorem raw_failed_event_eq_rate (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (J : ℕ → Instrument (NativeInitialized.Outcome n)
      (NativeInitialized.Dimension n) (NativeInitialized.Dimension n))
    (hJ : ∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome),
      (J r).branch (κ,z)=NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event
      (NativeInitialized.rawLaw n (NativeInitialized.windowBits A Ω T E Z) J
        ⟨ReferenceSuccess.seedDensity n,ReferenceSuccess.seed_density n⟩)
      (fun raw => FineLabel.accept raw.1.2.2=false) =
      ENNReal.ofReal (ReferenceSuccess.failureRate A Ω T E Z n p q i₀ B) := by
  rw [raw_failed_event_sum,rate_finite_sum A Ω T E Z n p q i₀ B J hJ]
  have hn (bits : Reg (NativeInitialized.windowBits A Ω T E Z+1))
      (κ : LocalResetLeaf n) (z : FineLabel.Outcome) :
      0 ≤ (if FineLabel.accept z then 0 else
        (1/(2:ℝ)^(NativeInitialized.windowBits A Ω T E Z+1))*
          instrumentProb (J (rationalWindowRound
            (NativeInitialized.windowBits A Ω T E Z) bits).val)
            (ReferenceSuccess.seedDensity n) (κ,z)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (real_fair_nonneg _) (instrumentProb_nonneg _
        (ReferenceSuccess.seed_density n).1 _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun bits _ => Finset.sum_nonneg
    (fun κ _ => Finset.sum_nonneg (fun z _ => hn bits κ z)))]
  apply Finset.sum_congr rfl
  intro bits _
  rw [ENNReal.ofReal_sum_of_nonneg (fun κ _ => Finset.sum_nonneg (fun z _ => hn bits κ z))]
  apply Finset.sum_congr rfl
  intro κ _
  exact (ENNReal.ofReal_sum_of_nonneg (fun z _ => hn bits κ z)).symm

private theorem event_le_of_imp {α : Type} (μ : PMF α) (E F : α → Prop)
    (h : ∀ x,E x → F x) : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event μ E ≤ Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event μ F := by
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
  intro x
  by_cases hE : E x
  · simp only [if_pos hE,if_pos (h x hE)]
    exact le_rfl
  · simp only [if_neg hE]
    exact zero_le

/-- The failed fine-label event is contained in output-none. The converse
would be false on an accepted zero-mass branch and is not asserted. -/
theorem raw_failed_le_none (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (s : ℕ) (J : ℕ → Instrument (NativeInitialized.Outcome n)
      (NativeInitialized.Dimension n) (NativeInitialized.Dimension n))
    (ρ : NativeInitialized.Density n) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (NativeInitialized.rawLaw n s J ρ)
      (fun raw => FineLabel.accept raw.1.2.2=false) ≤
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (NativeInitialized.trial A Ω T E Z n p q i₀ B s J ρ)
        (fun out => out.output=none) := by
  rw [NativeInitialized.trial,Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
  apply event_le_of_imp
  intro raw hraw
  simp only [NativeInitialized.receipt,hraw,Bool.false_eq_true,if_false]

/-- Original-input rate bound. The actual instrument and its family window
are supplied by the already proved complete initialized-trial theorem. -/
theorem failureRate_le_seven_eighths (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (he : 0<E.value) (he1 : E.value≤1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (hPQ : regPauliString n p*regPauliString n q =
      -(regPauliString n q*regPauliString n p)) :
    ReferenceSuccess.failureRate A Ω T E Z n p q i₀ B≤7/8 := by
  have ht := NativeInitialized.native_initialized_trial.2
    A Ω T E Z ha haw he he1 hZ hZ1 n p q i₀ B hB hPQ
  dsimp only at ht
  obtain ⟨_hs,_hwords,J,_hy,hJ,_hfactor,hρ⟩ := ht
  let ρ : NativeInitialized.Density n :=
    ⟨ReferenceSuccess.seedDensity n,ReferenceSuccess.seed_density n⟩
  have hf := (hρ ρ).2.2.1
  have hle := (raw_failed_le_none A Ω T E Z n p q i₀ B
    (NativeInitialized.windowBits A Ω T E Z) J ρ).trans hf
  rw [raw_failed_event_eq_rate A Ω T E Z n p q i₀ B J hJ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ)≤7/8)).mp hle

/-- The producer's actual finite cap attains its requested failure tolerance.
This is a reference probability theorem, not a paid-controller execution claim. -/
theorem original_capped_failure_le (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (he : 0<E.value) (he1 : E.value≤1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (hPQ : regPauliString n p*regPauliString n q =
      -(regPauliString n q*regPauliString n p)) (ρ : NativeInitialized.Density n) :
    (ReferenceSuccess.failureTrace A Ω T E Z n p q i₀ B
      (computedRawSchedule A Ω T E Z).value.retryFuel ρ.val).re≤(Z.value:ℝ) := by
  rw [ReferenceSuccess.density_capped_failure A Ω T E Z ha haw n p q i₀ B hB,
    Complex.ofReal_re]
  calc
    _ ≤ (7/8:ℝ)^(computedRawSchedule A Ω T E Z).value.retryFuel :=
      pow_le_pow_left₀ (ReferenceSuccess.failureRate_nonneg A Ω T E Z ha haw n p q i₀ B hB)
        (failureRate_le_seven_eighths A Ω T E Z ha haw he he1 hZ hZ1 n p q i₀ B hB hPQ) _
    _ ≤ (Z.value:ℝ) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRetry⟩ := raw_generated_schedule_semantics A Ω T E Z
      rw [hRetry]
      exact (rational_retry_fuel_bounds Z.value hZ hZ1).2.2.2.2.2

theorem original_capped_success_ge (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (he : 0<E.value) (he1 : E.value≤1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (hPQ : regPauliString n p*regPauliString n q =
      -(regPauliString n q*regPauliString n p)) (ρ : NativeInitialized.Density n) :
    1-(Z.value:ℝ)≤(ReferenceSuccess.successTrace A Ω T E Z n p q i₀ B
      (computedRawSchedule A Ω T E Z).value.retryFuel ρ.val).re := by
  have hf := original_capped_failure_le A Ω T E Z ha haw he he1 hZ hZ1 n p q i₀ B hB hPQ ρ
  rw [ReferenceSuccess.density_capped_failure A Ω T E Z ha haw n p q i₀ B hB,
    Complex.ofReal_re] at hf
  rw [ReferenceSuccess.capped_success_trace A Ω T E Z ha haw n p q i₀ B hB,
    ρ.property.2,mul_one,ReferenceSuccess.qComplex_eq_real A Ω T E Z ha haw n p q i₀ B hB,
    Complex.sub_re,Complex.one_re,←Complex.ofReal_pow,Complex.ofReal_re]
  linarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ReferenceRate
