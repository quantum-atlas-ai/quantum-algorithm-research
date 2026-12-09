import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseSchedule
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.BernoulliTail
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators

private def leakSwap : Operator 3 := !![0,0,1; 0,1,0; 1,0,0]
private theorem leakSwap_unitary : leakSwap ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leakSwap, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]

-- The first signal direction leaks completely: every positive-power mean is zero.
-- The full POVM still retains a normalized law, and all shots remain charged.
example (L : ℕ) :
    23/24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      ∀ b, |fiveEmpiricalMean (omega b)| < 1/16),
      fiveScheduledMass 1 leakSwap 1 0 1 2 (by decide) L omega := by
  have h := five_scheduled_signal_success 1 leakSwap 1 (Matrix.unitaryGroup _ _).one_mem
    leakSwap_unitary (Matrix.unitaryGroup _ _).one_mem 0 1 2 (by decide) L
  simpa [leakSwap, fivePhaseQuadrature] using h

example (L : ℕ) : (∑ omega, fiveScheduledMass 1 leakSwap 1 0 1 2 (by decide) L omega) = 1 :=
  five_scheduled_mass_sum 1 leakSwap 1 (Matrix.unitaryGroup _ _).one_mem leakSwap_unitary
    (Matrix.unitaryGroup _ _).one_mem 0 1 2 (by decide) L

example {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m) (L : ℕ) :
    let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
    23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      ∀ b, |fiveEmpiricalMean (omega b) - fivePhaseQuadrature b.2 (z^(2^b.1.val))| < 1 / 16),
      fiveScheduledMass B U U0 p m zero hpm L omega :=
  five_scheduled_signal_success B U U0 hB hU hU0 p m zero hpm L

example {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1/4)
    (r : FiveFreshCoins (ramseySchedulePower (ramseyFinalLevel tau))) :
    (freshDataQueries (fiveScheduledProgram B U0 p m zero (ramseyFinalLevel tau) r) : ℝ) <
      10000 / tau := five_scheduled_query_bound B U0 p m zero tau ht0 ht1 r

example (r : FiveFreshCoins (ramseySchedulePower 0)) :
    freshDataQueries (fiveScheduledProgram 1 (1 : Operator 3) 0 1 2 0 r) =
      2 * ramseyShotCount 0 0 := by
  simpa using five_scheduled_queries 1 (1 : Operator 3) 0 1 2 0 r

#print axioms five_scheduled_mass_product
#print axioms five_scheduled_mass_sum
#print axioms five_scheduled_forward
#print axioms five_scheduled_queries
#print axioms five_scheduled_unitary
#print axioms five_scheduled_signal_success
#print axioms five_scheduled_query_bound

-- A nonconstant observed coordinate, with a proved (1,0) difference bound.
example {d : ℕ} (B : Fin 2 → Operator d) (U U0 : Operator d)
    (hB : ∀ i, B i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin 2 → ℕ) (axis : Fin 2 → Bool)
    (u : ℝ) (hu : 0 < u) :
    let law := fiveFreshLaw B U U0 hB hU hU0 p m zero hpm q axis
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin 2 → Bool =>
      u ≤ |boolIndicator (omega 0) - law.expect (fun t => boolIndicator (t 0))|),
      fiveFreshMass B U U0 p m zero hpm q axis omega) ≤ 2 * Real.exp (-2 * u^2) := by
  have hf : ∀ (i : Fin 2) (omega tau : Fin 2 → Bool),
      (∀ j, j ≠ i → omega j = tau j) →
      |boolIndicator (omega 0) - boolIndicator (tau 0)| ≤ (![1,0] : Fin 2 → ℝ) i := by
    intro i omega tau hsame
    fin_cases i
    · cases h0 : omega 0 <;> cases h1 : tau 0 <;> norm_num [boolIndicator, h0, h1]
    · have he := hsame 0 (by decide)
      simp [he]
  have ht := five_fresh_bounded_differences_tail B U U0 hB hU hU0 p m zero hpm q axis
    (fun omega => boolIndicator (omega 0)) ![1,0] u
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) hu hf
  simpa [Fin.sum_univ_two] using ht
