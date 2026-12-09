import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonProjectorUniformLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonComplementProtocol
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

/-! # Uniform original-amplitude dimension lower bound for every projector rank
The larger of the accepting and rejecting spectral sectors supplies the dimension.
Complementing the original target changes only the classical report. All quantum
queries, initial entanglement and observed branches remain those of the same
finite program. Large transformed errors are filled by genuine positive cost. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

/-- An explicit interval-only constant covering both rank regimes. -/
noncomputable def poissonAllRankLowerConstant (alpha beta : ℝ) : ℝ :=
  let a := Real.sqrt (1-beta^2)
  let b := Real.sqrt (1-alpha^2)
  let L := beta/a
  min (poissonRankOneLowerConstant alpha beta/2)
    (min ((poissonRankOneLowerConstant a b/2)*min 1 (1/L^2))
      ((b-a)^2/(64*L^2)))

/-- Positivity does not depend on the data, workspace or projector rank. -/
theorem poisson_allRank_constant_pos (alpha beta : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) :
    0 < poissonAllRankLowerConstant alpha beta := by
  have hc := poisson_complement_interval alpha beta ha hab hb
  have hL : 0 < beta/Real.sqrt (1-beta^2) := div_pos (ha.trans hab) hc.1
  have hC := poisson_rankOne_lower_constant_pos alpha beta ha hab hb
  have hD := poisson_rankOne_lower_constant_pos _ _ hc.1 hc.2.1 hc.2.2
  have hw : 0 < Real.sqrt (1-alpha^2)-Real.sqrt (1-beta^2) := sub_pos.mpr hc.2.1
  dsimp only [poissonAllRankLowerConstant]
  positivity

private theorem half_min_le (d n x : ℝ) (hd : d/2 ≤ n) (hx : 0 ≤ x) :
    min d x/2 ≤ min n x := by
  apply le_min
  · have h := min_le_left d x
    linarith
  · have h := min_le_right d x
    linarith

private theorem complement_scale_min (d epsilon L : ℝ)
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

/-- All original nontrivial projector ranks, without a supplied spectral frame. -/
theorem poisson_allRank_uniform_query_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2) ≤
      observedQueryBudget P := by
  let C := poissonRankOneLowerConstant alpha beta
  let x := min (d:ℝ) (1/epsilon^2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hC : 0 < C := poisson_rankOne_lower_constant_pos alpha beta ha hab hb
  have hbase := poisson_projector_uniform_nullity_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k P hP psi hpsi decode hsuccess
  have hTpos : 0 < (observedQueryBudget P:ℝ) :=
    (mul_pos hC (lt_min (by positivity) (by positivity))).trans_le hbase
  have hTnat : 0 < observedQueryBudget P := Nat.cast_pos.mp hTpos
  have hT : (1:ℝ) ≤ observedQueryBudget P := by exact_mod_cast hTnat
  have hRank := poisson_projector_complement_rank Pi hPi
  by_cases hlow : 2*Matrix.rank Pi ≤ d
  · have hdim : (d:ℝ)/2 ≤ ((d-Matrix.rank Pi:ℕ):ℝ)+1 := by
      have hn : d ≤ 2*(d-Matrix.rank Pi+1) := by omega
      have hnR : (d:ℝ) ≤ 2*(((d-Matrix.rank Pi:ℕ):ℝ)+1) := by exact_mod_cast hn
      linarith
    have hh := half_min_le (d:ℝ) (((d-Matrix.rank Pi:ℕ):ℝ)+1)
      (1/epsilon^2) hdim (by positivity)
    calc
      _ ≤ (C/2)*x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx
      _ = C*(x/2) := by ring
      _ ≤ C*min (((d-Matrix.rank Pi:ℕ):ℝ)+1) (1/epsilon^2) :=
        mul_le_mul_of_nonneg_left hh hC.le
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
        alpha beta epsilon (2/3) ha hab hb he.le k P psi decode hsuccess
      have hl := poisson_projector_uniform_nullity_lower Q hQ hQ0 hQ1 a b (L*epsilon)
        hi.1 hi.2.1 hi.2.2 (mul_pos hL he) hsmall v hv k P hP psi hpsi
        (fun rec => poissonComplementReport alpha beta (decode rec)) hsuc
      have hs := complement_scale_min (d:ℝ) epsilon L (Nat.cast_nonneg _) he hL
      have hh := half_min_le (d:ℝ) (((d-Matrix.rank Q:ℕ):ℝ)+1)
        (1/(L*epsilon)^2) hdim (by positivity)
      have hhalf : s*x/2 ≤ min (((d-Matrix.rank Q:ℕ):ℝ)+1) (1/(L*epsilon)^2) :=
        (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans hh
      have hc : poissonAllRankLowerConstant alpha beta ≤ (D/2)*s :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc
        _ ≤ ((D/2)*s)*x := mul_le_mul_of_nonneg_right hc hx
        _ = D*(s*x/2) := by ring
        _ ≤ D*min (((d-Matrix.rank Q:ℕ):ℝ)+1) (1/(L*epsilon)^2) :=
          mul_le_mul_of_nonneg_left hhalf hD.le
        _ ≤ observedQueryBudget P := hl
    · have hc : poissonAllRankLowerConstant alpha beta ≤ (b-a)^2/(64*L^2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have he2 : 0 < epsilon^2 := pow_pos he 2
      have hden : 0 < 64*L^2 := by positivity
      have hgap : (b-a)^2 ≤ 64*L^2*epsilon^2 := by
        have hlt : (b-a)/8 < L*epsilon := lt_of_not_ge hsmall
        have hp := mul_nonneg (by linarith : 0 ≤ 8*L*epsilon-(b-a))
          (by positivity : 0 ≤ 8*L*epsilon+(b-a))
        nlinarith
      calc
        _ ≤ ((b-a)^2/(64*L^2))*(1/epsilon^2) :=
          mul_le_mul hc (min_le_right _ _) hx (by positivity)
        _ = (b-a)^2/(64*L^2*epsilon^2) := by ring
        _ ≤ 1 := (div_le_iff₀ (mul_pos hden he2)).2 (by simpa only [one_mul] using hgap)
        _ ≤ observedQueryBudget P := hT

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
