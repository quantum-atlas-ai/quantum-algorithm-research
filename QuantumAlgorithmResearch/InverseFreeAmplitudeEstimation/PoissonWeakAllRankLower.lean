import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonAllRankLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonWeakProjectorLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # All-rank dimension lower bound at success probability 5/8

The original interval-only constant is retained, divided by four. Complement
transport changes only the classical report of the same finite observed program.
The input is pure, with arbitrary finite workspace and initial entanglement;
the cost is the structural maximum-path query budget. No spectral frame or
large-data premise is supplied. Random mixed-input consumers are separate.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

private theorem weak_half_min_le (d n x : ℝ) (hd : d/2 ≤ n) (hx : 0 ≤ x) :
    min d x/2 ≤ min n x := by
  apply le_min
  · have h := min_le_left d x
    linarith
  · have h := min_le_right d x
    linarith

private theorem weak_complement_scale_min (d epsilon L : ℝ)
    (hd : 0 ≤ d) (he : 0 < epsilon) (hL : 0 < L) :
    min 1 (1/L^2)*min d (1/epsilon^2) ≤ min d (1/(L*epsilon)^2) := by
  apply le_min
  · calc
      _ ≤ 1*min d (1/epsilon^2) := mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_min hd (by positivity))
      _ ≤ d := by simpa only [one_mul] using min_le_left d (1/epsilon^2)
  · calc
      _ ≤ (1/L^2)*(1/epsilon^2) := mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min hd (by positivity)) (by positivity)
      _ = _ := by simp only [mul_pow, one_div, _root_.mul_inv_rev]; ring

/-- The full original nontrivial-projector contract at success probability 5/8,
with the original explicit all-rank constant divided by four. -/
theorem poisson_weak_allRank_uniform_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (5/8:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    (poissonAllRankLowerConstant alpha beta/4) * min (d:ℝ) (1/epsilon^2) ≤
      observedQueryBudget P := by
  let C := poissonRankOneLowerConstant alpha beta
  let x := min (d:ℝ) (1/epsilon^2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hC : 0 < C := poisson_rankOne_lower_constant_pos alpha beta ha hab hb
  have hC4 : 0 < C/4 := div_pos hC (by norm_num)
  have hbase := poisson_weak_projector_uniform_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k P hP psi hpsi decode hsuccess
  have hTpos : 0 < (observedQueryBudget P:ℝ) :=
    (mul_pos hC4 (lt_min (by positivity) (by positivity))).trans_le hbase
  have hTnat : 0 < observedQueryBudget P := Nat.cast_pos.mp hTpos
  have hT : (1:ℝ) ≤ observedQueryBudget P := by exact_mod_cast hTnat
  have hRank := poisson_projector_complement_rank Pi hPi
  by_cases hlow : 2*Matrix.rank Pi ≤ d
  · have hdim : (d:ℝ)/2 ≤ ((d-Matrix.rank Pi:ℕ):ℝ)+1 := by
      have hn : d ≤ 2*(d-Matrix.rank Pi+1) := by omega
      have hnR : (d:ℝ) ≤ 2*(((d-Matrix.rank Pi:ℕ):ℝ)+1) := by exact_mod_cast hn
      linarith
    have hh := weak_half_min_le (d:ℝ) (((d-Matrix.rank Pi:ℕ):ℝ)+1)
      (1/epsilon^2) hdim (by positivity)
    have hc0 : poissonAllRankLowerConstant alpha beta ≤ C/2 := min_le_left _ _
    have hc : poissonAllRankLowerConstant alpha beta/4 ≤ C/8 := by linarith
    calc
      _ ≤ (C/8)*x := mul_le_mul_of_nonneg_right hc hx
      _ = (C/4)*(x/2) := by ring
      _ ≤ (C/4)*min (((d-Matrix.rank Pi:ℕ):ℝ)+1) (1/epsilon^2) :=
        mul_le_mul_of_nonneg_left hh hC4.le
      _ ≤ observedQueryBudget P := hbase
  · let a := Real.sqrt (1-beta^2)
    let b := Real.sqrt (1-alpha^2)
    let L := beta/a
    let D := poissonRankOneLowerConstant a b
    let s := min 1 (1/L^2)
    let Q : Operator d := 1-Pi
    have hi := poisson_complement_interval alpha beta ha hab hb
    have hL : 0 < L := div_pos (ha.trans hab) hi.1
    have hw : 0 < b-a := sub_pos.mpr hi.2.1
    have hD : 0 < D := poisson_rankOne_lower_constant_pos a b hi.1 hi.2.1 hi.2.2
    have hD4 : 0 < D/4 := div_pos hD (by norm_num)
    have hQ : IsOrthogonalProjector Q := isOrthogonalProjector_compl hPi
    have hQ0 : Q ≠ 0 := by intro h; exact h1 (sub_eq_zero.mp h).symm
    have hQ1 : Q ≠ 1 := by
      intro h
      have he : (1:Operator d)-Pi = 1-0 := by simpa only [sub_zero] using h
      exact h0 (sub_right_inj.mp he)
    have hdim : (d:ℝ)/2 ≤ ((d-Matrix.rank Q:ℕ):ℝ)+1 := by
      have hn : d ≤ 2*(d-Matrix.rank Q+1) := by dsimp [Q]; omega
      have hnR : (d:ℝ) ≤ 2*(((d-Matrix.rank Q:ℕ):ℝ)+1) := by exact_mod_cast hn
      linarith
    by_cases hsmall : L*epsilon ≤ (b-a)/8
    · have hsuc := poisson_complement_success_transport Pi hPi v hv
        alpha beta epsilon (5/8) ha hab hb he.le k P psi decode hsuccess
      have hl := poisson_weak_projector_uniform_lower Q hQ hQ0 hQ1 a b (L*epsilon)
        hi.1 hi.2.1 hi.2.2 (mul_pos hL he) hsmall v hv k P hP psi hpsi
        (fun rec => poissonComplementReport alpha beta (decode rec)) hsuc
      have hs := weak_complement_scale_min (d:ℝ) epsilon L (Nat.cast_nonneg _) he hL
      have hh := weak_half_min_le (d:ℝ) (((d-Matrix.rank Q:ℕ):ℝ)+1)
        (1/(L*epsilon)^2) hdim (by positivity)
      have hhalf : s*x/2 ≤ min (((d-Matrix.rank Q:ℕ):ℝ)+1) (1/(L*epsilon)^2) :=
        (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans hh
      have hc0 : poissonAllRankLowerConstant alpha beta ≤ (D/2)*s :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hc : poissonAllRankLowerConstant alpha beta/4 ≤ (D/8)*s := by
        calc
          _ ≤ ((D/2)*s)/4 := div_le_div_of_nonneg_right hc0 (by norm_num)
          _ = _ := by ring
      calc
        _ ≤ ((D/8)*s)*x := mul_le_mul_of_nonneg_right hc hx
        _ = (D/4)*(s*x/2) := by ring
        _ ≤ (D/4)*min (((d-Matrix.rank Q:ℕ):ℝ)+1) (1/(L*epsilon)^2) :=
          mul_le_mul_of_nonneg_left hhalf hD4.le
        _ ≤ observedQueryBudget P := hl
    · have hc0 : poissonAllRankLowerConstant alpha beta ≤ (b-a)^2/(64*L^2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hnonneg : 0 ≤ (b-a)^2/(64*L^2) := by positivity
      have hc : poissonAllRankLowerConstant alpha beta/4 ≤ (b-a)^2/(64*L^2) := by
        linarith
      have he2 : 0 < epsilon^2 := pow_pos he 2
      have hden : 0 < 64*L^2 := by positivity
      have hgap : (b-a)^2 ≤ 64*L^2*epsilon^2 := by
        have hlt : (b-a)/8 < L*epsilon := lt_of_not_ge hsmall
        have hp := mul_nonneg (by linarith : 0 ≤ 8*L*epsilon-(b-a))
          (by positivity : 0 ≤ 8*L*epsilon+(b-a))
        nlinarith
      calc
        _ ≤ ((b-a)^2/(64*L^2))*(1/epsilon^2) :=
          mul_le_mul hc (min_le_right _ _) hx hnonneg
        _ = (b-a)^2/(64*L^2*epsilon^2) := by ring
        _ ≤ 1 := (div_le_iff₀ (mul_pos hden he2)).2 (by simpa only [one_mul] using hgap)
        _ ≤ observedQueryBudget P := hT

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
