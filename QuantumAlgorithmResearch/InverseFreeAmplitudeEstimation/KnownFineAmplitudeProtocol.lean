import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownFineAmplitude
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # The same finite forward-query experiment estimates the original amplitude

Only known precisions are selected here. The observed decoder, fifth frequency
and exact target identity transport G53's same-record success event. Every
coin path keeps its previously paid fixed query cap.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

/-- Pure precision arithmetic, also reusable by a guarded program on bad calibration records. -/
theorem known_fine_query_precision_cap (alpha epsilon delta : ℝ)
    (ha : 0 < alpha) (he : 0 < epsilon) :
    1800000*(1/(alpha*epsilon/96)+delta^2/(alpha*epsilon/96)^2)+5+
      800*delta^2/(alpha*epsilon/960)^2 ≤
      18000000000*(1/(alpha*epsilon)+delta^2/(alpha^2*epsilon^2))+5 := by
  have heq : 1800000*(1/(alpha*epsilon/96)+delta^2/(alpha*epsilon/96)^2)+5+
      800*delta^2/(alpha*epsilon/960)^2 =
      172800000*(1/(alpha*epsilon))+17326080000*(delta^2/(alpha^2*epsilon^2))+5 := by
    field_simp [ha.ne',he.ne']
    ring
  rw [heq]
  have hp : 0 ≤ 1/(alpha*epsilon) := by positivity
  have hd : 0 ≤ delta^2/(alpha^2*epsilon^2) := by positivity
  nlinarith

/-- A fixed finite ordinary-forward experiment and total classical report estimate the original
Hilbert amplitude, conditional only on the stated original-data calibration promise. -/
theorem known_fine_amplitude_success_and_queries
    {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta epsilon : ℝ)
    (hd : delta ≤ 1/64) (he0 : 0 < epsilon) (he1 : epsilon < (beta-alpha)/4)
    (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let tau := alpha*epsilon/96
    let kappa := alpha*epsilon/960
    let h := alpha*epsilon/60
    let N := rareLeakageSamples delta kappa
    (239/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : KnownPhaseLeakageRecord delta tau N =>
        |knownFineAmplitudeReport Pi U0 v delta tau h omega-localBaseAmplitude Pi U v| ≤ epsilon),
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) : ℝ) ≤
        18000000000*(1/(alpha*epsilon)+delta^2/(alpha^2*epsilon^2))+5) := by
  let tau := alpha*epsilon/96
  let kappa := alpha*epsilon/960
  let h := alpha*epsilon/60
  have ht0 : 0 < tau := by dsimp [tau]; positivity
  have hk : 0 < kappa := by dsimp [kappa]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have ha1 : alpha < 1 := (hl.trans hu).trans_lt hb
  have heps : epsilon < 1/4 := by linarith
  have hprod : alpha*epsilon < epsilon := by nlinarith
  have ht1 : tau < 1/4 := by dsimp [tau]; linarith
  have hbudget : (15/2)*h+91*kappa+12*tau ≤ alpha*epsilon := by
    dsimp [h,kappa,tau]
    nlinarith [mul_pos ha he0]
  obtain ⟨h0,h1⟩ := known_target_original_guard Pi U U0 v hPi hv alpha beta delta ha hb hl hu hinterior hc
  obtain ⟨hs,hq⟩ := known_phase_root_success_and_queries Pi U U0 v hPi hU hU0 hv
    alpha beta ha hb hl hu p m zero hpm delta tau kappa hd ht0 ht1 hk hinterior hc
  dsimp only
  constructor
  · apply hs.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro omega hw
      obtain ⟨hphase,hroot,hfifth⟩ := (Finset.mem_filter.mp hw).2
      have herr := known_fine_report_accuracy Pi U U0 v zero hPi hU hU0 hv h0 h1
        alpha delta tau kappa h epsilon ha hl hd ht0.le hk.le hh he0.le hc omega
        hphase hroot hfifth hbudget
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,herr⟩
    · intro omega _ _
      exact known_phase_leakage_mass_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  · intro r
    exact (hq r).trans (known_fine_query_precision_cap alpha epsilon delta ha he0)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
