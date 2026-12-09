import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseCoherenceBudget
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # A complete fixed-calibration phase protocol with bounded coherent depth

One executed bit record supplies both alias resolution and fine sampling.
Only known precision/calibration parameters determine the level and shot cap.
This is a phase protocol, not yet the original Hilbert amplitude report.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem phase_shot_envelope (L j : ℕ) :
    ramseyShotCount L j ≤ 2357 + 359 * (L + 1 - j) := by
  have h2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3 < (11 / 10 : ℝ) := by linarith [Real.log_three_lt_d9]
  have h96 : Real.log 96 < (46 / 10 : ℝ) := by
    have he : Real.log 96 = Real.log 3 + 5 * Real.log 2 := by
      rw [show (96 : ℝ) = 3 * 2 ^ 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    rw [he]
    linarith
  unfold ramseyShotCount
  apply Nat.ceil_le.mpr
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have hk : 0 ≤ ((L + 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left h2.le hk
  nlinarith

/-- The existing affine shot envelope has no extra logarithm in total depth cost. -/
theorem five_schedule_depth_cost (L : ℕ) :
    ((2*(∑ j ∈ Finset.range (L+1), ramseyShotCount L j*2^j) : ℕ) : ℝ) ≤
      12300*(2 : ℝ)^L := by
  have h := dyadic_query_count_bound L 2357 359 (ramseyShotCount L)
    (fun j _ => phase_shot_envelope L j)
  have hn : 2*(∑ j ∈ Finset.range (L+1), ramseyShotCount L j*2^j) ≤ 12300*(2 : ℕ)^L := by
    unfold dyadicQueryCount at h
    nlinarith
  exact_mod_cast hn

noncomputable def fivePrecisionShots (delta tau : ℝ) : ℕ :=
  fiveFineShots (2^(fiveCoherenceLevel delta tau)) tau (1/96)
abbrev FivePrecisionRecord (delta tau : ℝ) :=
  FiveCombinedRecord (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)
noncomputable def fivePrecisionProgram {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (delta tau : ℝ)
    (r : FiveFreshCoins (fiveCombinedPower (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau))) :=
  fiveCombinedProgram B U0 p m zero (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau) r
noncomputable def fivePrecisionMass {d : ℕ} (B U U0 : Operator d) (p m zero : Fin d)
    (hpm : p ≠ m) (delta tau : ℝ) (omega : FivePrecisionRecord delta tau) : ℝ :=
  fiveCombinedMass B U U0 p m zero hpm (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau) omega
noncomputable def fivePrecisionEstimate (delta tau : ℝ) (omega : FivePrecisionRecord delta tau) : ℝ :=
  fiveCombinedEstimate (fiveCoherenceLevel delta tau) omega

private theorem log_192_le : Real.log 192 ≤ 6 := by
  have h2 : Real.log 2 < (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3 < (11/10 : ℝ) := by linarith [Real.log_three_lt_d9]
  rw [show (192 : ℝ)=3*2^6 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  linarith

private theorem phase_cost_algebra (q delta tau : ℝ) (hq : 0 < q) (ht : 0 < tau)
    (hqt : q ≤ 1/tau) (hqi : 1/q ≤ 8*delta^2+6*tau) :
    12302*q + 4096*Real.log 192/(q*tau^2) ≤
      200000*(1/tau+delta^2/tau^2) := by
  have hden : 0 < q*tau^2 := by positivity
  have hlog : 4096*Real.log 192/(q*tau^2) ≤ 24576/(q*tau^2) :=
    div_le_div_of_nonneg_right (by nlinarith [log_192_le]) hden.le
  have hinv := div_le_div_of_nonneg_right hqi (sq_nonneg tau)
  have hf : 24576/(q*tau^2) ≤ 24576*((8*delta^2+6*tau)/tau^2) := by
    convert mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 24576) using 1; ring
  have hlinear := mul_le_mul_of_nonneg_left hqt (by norm_num : (0 : ℝ) ≤ 12302)
  have he : 12302*(1/tau)+24576*((8*delta^2+6*tau)/tau^2) =
      159758*(1/tau)+196608*(delta^2/tau^2) := by
    field_simp
    ring
  have hsum := add_le_add hlinear (hlog.trans hf)
  rw [he] at hsum
  have hpos : 0 ≤ 1/tau := by positivity
  have hdpos : 0 ≤ delta^2/tau^2 := by positivity
  nlinarith

/-- All records, successful or not, satisfy the stated precision/calibration query rate. -/
theorem five_precision_query_bound {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (delta tau : ℝ) (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1/32)
    (ht0 : 0 < tau) (ht1 : tau < 1/4)
    (r : FiveFreshCoins (fiveCombinedPower (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau))) :
    (freshDataQueries (fivePrecisionProgram B U0 p m zero delta tau r) : ℝ) ≤
      200000*(1/tau+delta^2/tau^2) := by
  let L := fiveCoherenceLevel delta tau
  have h := five_combined_query_bound B U0 p m zero L tau (1/96) ht0 (by norm_num) (by norm_num) r
  norm_num only [show (2 : ℝ)/(1/96)=192 by norm_num] at h
  have hdepth := five_schedule_depth_cost L
  have hb : (freshDataQueries (fivePrecisionProgram B U0 p m zero delta tau r) : ℝ) ≤
      12302*(2 : ℝ)^L + 4096*Real.log 192/((2 : ℝ)^L*tau^2) := by
    change (freshDataQueries (fiveCombinedProgram B U0 p m zero L (fiveFineShots (2^L) tau (1/96)) r) : ℝ) ≤ _
    linarith
  have hw := five_coherence_windows delta tau hd0 hd1 ht0 ht1
  exact hb.trans (phase_cost_algebra ((2 : ℝ)^L) delta tau (by positivity) ht0 hw.2.2.1 hw.2.2.2)

/-- From a known calibrated unitary to one complete observed phase report.
There is no external previous estimate, initial-phase certificate, depth window,
visibility or sample-count premise. The explicit budget is worst-case, not expected. -/
theorem five_precision_success_and_queries {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (hd : delta ≤ 1/32)
    (hc : ∃ zeta : ℂ, ‖zeta‖=1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    (1081/1152 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FivePrecisionRecord delta tau => |fivePrecisionEstimate delta tau omega-z.arg| ≤ tau),
      fivePrecisionMass B U U0 p m zero hpm delta tau omega) ∧
    (∀ r : FiveFreshCoins (fiveCombinedPower (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)),
      (freshDataQueries (fivePrecisionProgram B U0 p m zero delta tau r) : ℝ) ≤
        200000*(1/tau+delta^2/tau^2)) := by
  have hd0 : 0 ≤ delta := by
    obtain ⟨zeta, _, hh⟩ := hc
    exact (norm_nonneg _).trans hh
  have hw := five_coherence_windows delta tau hd0 hd ht0 ht1
  refine ⟨?_, fun r => five_precision_query_bound B U0 p m zero delta tau hd0 hd ht0 ht1 r⟩
  have h := five_combined_phase_success B U U0 hB hU hU0 p m zero hpm delta hd hc
    (fiveCoherenceLevel delta tau) tau (1/96) ht0 (by norm_num) (by norm_num) hw.1 hw.2.1
  norm_num only [show (23/24 : ℝ)*(1-2*(1/96))=1081/1152 by norm_num] at h
  exact h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
