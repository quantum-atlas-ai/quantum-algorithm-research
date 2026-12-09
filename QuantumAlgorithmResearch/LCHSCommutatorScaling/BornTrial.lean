import QuantumAlgorithmResearch.LCHSCommutatorScaling.TrialModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.HhlAlgorithms.UniformHHL
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! The joint law of the actual fresh fair-bit program and one label projection.
The recorded random-bit charge passes through measurement unchanged. Neither
outcome is conditioned away, including zero-probability branches.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped Classical BigOperators ENNReal

private theorem tagged_flag_law {A : Type} [DecidableEq A]
    (p : PMF Bool) (a b : A) (m n : ℕ) (o : Bool) :
    (p.map (fun q => ((a, q), m))) ((b, o), n) =
      if a = b ∧ m = n then p o else 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hab : a = b
  · subst a
    by_cases hmn : m = n
    · subst m
      cases o <;> simp
    · simp [Prod.mk.injEq, hmn, Ne.symm hmn]
  · simp [Prod.mk.injEq, hab, Ne.symm hab]

private theorem rational_born_trial_joint
    {H : Type} [Fintype H] [DecidableEq H]
    (s : ℕ) (y : ℕ → Qatlib.Foundations.PureStateMath.QState H) (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (y r)) (S : Finset H)
    (bits : Reg (s + 1)) (o : Bool) (n : ℕ) :
    rationalBornTrialLaw s y hy S ((bits, o), n) =
      fairBitsCosted (s + 1) (bits, n) *
        ENNReal.ofReal (ProjectiveBranchMass (Projector S) o
          (y (rationalWindowRound s bits).val)) := by
  rw [rationalBornTrialLaw, PMF.bind_apply]
  have hzero (z : Reg (s + 1) × ℕ) (hz : z ≠ (bits, n)) :
      fairBitsCosted (s + 1) z *
        ((uniformHHLFlagTrialLaw (y (rationalWindowRound s z.1).val)
          (hy (rationalWindowRound s z.1).val) S).map
          (fun q => ((z.1, q), z.2))) ((bits, o), n) = 0 := by
    rw [tagged_flag_law]
    have hne : ¬ (z.1 = bits ∧ z.2 = n) := by
      intro h
      exact hz (Prod.ext h.1 h.2)
    rw [if_neg hne, mul_zero]
  rw [tsum_eq_single (bits, n) hzero]
  simp [tagged_flag_law, uniformHHLFlagTrialLaw]

private theorem fair_bits_real_observable (k : ℕ) (f : Reg k → ℝ)
    (hf : ∀ bits, 0 ≤ f bits) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (fairBitsCosted k) (fun z => ENNReal.ofReal (f z.1)) =
      ENNReal.ofReal (∑ bits : Reg k,
        (fairBitsCosted k (bits, k)).toReal * f bits) := by
  rw [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation, tsum_prod_type']
  calc
    (∑' (bits : Reg k) (n : ℕ),
        fairBitsCosted k (bits, n) * ENNReal.ofReal (f bits)) =
        ∑' bits : Reg k, fairBitsCosted k (bits, k) * ENNReal.ofReal (f bits) := by
      apply tsum_congr
      intro bits
      apply tsum_eq_single k
      intro n hn
      rw [fair_bit_program_joint_distribution, if_neg hn, zero_mul]
    _ = ∑ bits : Reg k, fairBitsCosted k (bits, k) * ENNReal.ofReal (f bits) :=
      tsum_fintype _
    _ = ENNReal.ofReal (∑ bits : Reg k,
        (fairBitsCosted k (bits, k)).toReal * f bits) := by
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun bits _ => mul_nonneg ENNReal.toReal_nonneg (hf bits))]
      apply Finset.sum_congr rfl
      intro bits _
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((fairBitsCosted k).apply_ne_top _)]

private theorem flag_trial_success_event
    {H : Type} [Fintype H] [DecidableEq H]
    (ψ : Qatlib.Foundations.PureStateMath.QState H) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (S : Finset H) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (uniformHHLFlagTrialLaw ψ hψ S) (fun o => o = true) =
      ENNReal.ofReal (Qatlib.Foundations.PureStateMath.MeasureProb ψ S) := by
  rw [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event, uniformHHL_expectation_bool]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one, mul_zero, add_zero]
  exact uniformHHLFlagTrialLaw_true ψ hψ S

private theorem rational_born_trial_success
    {H : Type} [Fintype H] [DecidableEq H]
    (s : ℕ) (y : ℕ → Qatlib.Foundations.PureStateMath.QState H) (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (y r)) (S : Finset H) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (rationalBornTrialLaw s y hy S) (fun z => z.1.2 = true) =
      ENNReal.ofReal (∑ bits : Reg (s + 1),
        (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
          Qatlib.Foundations.PureStateMath.MeasureProb (y (rationalWindowRound s bits).val) S) := by
  rw [rationalBornTrialLaw, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_bind_general]
  simp_rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
  change Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (fairBitsCosted (s + 1))
      (fun z => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event
        (uniformHHLFlagTrialLaw (y (rationalWindowRound s z.1).val)
          (hy (rationalWindowRound s z.1).val) S) (fun o => o = true)) = _
  simp_rw [flag_trial_success_event]
  exact fair_bits_real_observable (s + 1)
    (fun bits => Qatlib.Foundations.PureStateMath.MeasureProb (y (rationalWindowRound s bits).val) S)
    (fun bits => measureProb_nonneg _ _)

private theorem rational_born_trial_bit_charge
    {H : Type} [Fintype H] [DecidableEq H]
    (s : ℕ) (y : ℕ → Qatlib.Foundations.PureStateMath.QState H) (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (y r)) (S : Finset H) :
    ∀ z ∈ (rationalBornTrialLaw s y hy S).support, z.2 = s + 1 := by
  rintro ⟨⟨bits, o⟩, n⟩ hz
  have hnz := (PMF.mem_support_iff _ _).mp hz
  change n = s + 1
  by_contra hn
  rw [rational_born_trial_joint, fair_bit_program_joint_distribution,
    if_neg hn, zero_mul] at hnz
  exact hnz rfl

/-- G32: the same fair-bit source and actual label Born law have their full
joint mass, exact finite success average, and unchanged realized bit charge. -/
theorem rational_born_trial_actual_law
    (H : Type) [Fintype H] [DecidableEq H]
    (s : ℕ) (y : ℕ → Qatlib.Foundations.PureStateMath.QState H) (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (y r)) (S : Finset H) :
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
    (∀ z ∈ (rationalBornTrialLaw s y hy S).support, z.2 = s + 1) :=
  ⟨rational_born_trial_joint s y hy S, rational_born_trial_success s y hy S,
    rational_born_trial_bit_charge s y hy S⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
