import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentMachineUniformLower
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Native infinite expected lower bound on the full original error range
The hard pair is selected at width/8 while its accuracy events retain the
algorithm's actual error. Strict error below width/4 keeps them disjoint.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator

private theorem full_range_block_amplitude_local {d : ℕ}
    (Pi U : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    poissonBlockAmplitude Pi v U = localBaseAmplitude Pi U v := by
  let x := ApplyGate Pi (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  have hx : branchMass x = ‖toEuclidean_fromVec x‖^2 :=
    (norm_toEuclidean_fromVec_sq x).symm
  rw [hx, Real.sqrt_sq (norm_nonneg _)]

private theorem native_full_range_pair {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon < (beta-alpha)/4)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e z rec => decide (|decode j e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤
        ENNReal.ofReal Q) :
    2*(1-beta)/(3*(beta-alpha)) ≤ Q := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact h0 (Subsingleton.elim _ _)
  let delta := (beta-alpha)/8
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  obtain ⟨U,V,hU,hV,hlU,huU,hlV,huV,hgap,hdist⟩ :=
    amplitude_original_hard_pair Pi v ⟨0,hd⟩ hPi h0 h1 hv alpha beta delta ha hab hb hdelta le_rfl
  have hsep : 2*epsilon < localBaseAmplitude Pi V v-localBaseAmplitude Pi U v := by
    rw [hgap]; dsimp [delta]; linarith
  have hpU : alpha ≤ poissonBlockAmplitude Pi v U ∧ poissonBlockAmplitude Pi v U ≤ beta := by
    simpa only [full_range_block_amplitude_local] using And.intro hlU huU
  have hpV : alpha ≤ poissonBlockAmplitude Pi v V ∧ poissonBlockAmplitude Pi v V ≤ beta := by
    simpa only [full_range_block_amplitude_local] using And.intro hlV huV
  have ht := instrument_machine_two_point_expected_lower k p M hM c sigma hsigma decode
    U V hU hV (localBaseAmplitude Pi U v) (localBaseAmplitude Pi V v) epsilon Q hsep hQ0
    (by intro s; cases s with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte, full_range_block_amplitude_local] using
            hsuccess U hU hpU.1 hpU.2
        | true => simpa only [↓reduceIte, full_range_block_amplitude_local] using
            hsuccess V hV hpV.1 hpV.2)
    (by intro s; cases s with
        | false => exact hQ U hU hpU.1 hpU.2
        | true => exact hQ V hV hpV.1 hpV.2)
  have hbound := ht.trans (mul_le_mul_of_nonneg_right hdist hQ0)
  have hmult : (1/3:ℝ) ≤ Q*(4*delta)/(1-beta) := by
    calc
      _ ≤ (4*delta/(1-beta))*Q := hbound
      _ = _ := by ring
  have hc := (le_div_iff₀ (by linarith : 0 < 1-beta)).mp hmult
  apply (div_le_iff₀ (by linarith : 0 < 3*(beta-alpha))).mpr
  dsimp [delta] at hc
  nlinarith

private theorem native_large_error_arithmetic (w beta epsilon C d Q : ℝ) (hw : 0 < w) (hb : beta < 1)
    (he : w/8 ≤ epsilon) (hd : 0 ≤ d)
    (hQ : 2*(1-beta)/(3*w) ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((min C ((1-beta)*w)/96)*min d (1/epsilon^2)) ≤ Q := by
  have ha : 0 ≤ 1-beta := by linarith
  have he0 : 0 < epsilon := by linarith
  apply max_le
  · calc
      (1-beta)/(12*epsilon) ≤ (1-beta)/(12*(w/8)) :=
        div_le_div_of_nonneg_left ha (by positivity) (by linarith)
      _ = 2*(1-beta)/(3*w) := by ring
      _ ≤ Q := hQ
  · have hinv : 1/epsilon^2 ≤ 64/w^2 := by
      apply (div_le_div_iff₀ (pow_pos he0 2) (pow_pos hw 2)).2
      have hprod := mul_nonneg (by linarith : 0 ≤ 8*epsilon-w)
        (by positivity : 0 ≤ 8*epsilon+w)
      nlinarith
    calc
      (min C ((1-beta)*w)/96)*min d (1/epsilon^2) ≤
          (((1-beta)*w)/96)*(64/w^2) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        · exact (min_le_right _ _).trans hinv
        · exact le_min hd (by positivity)
        · positivity
      _ = 2*(1-beta)/(3*w) := by field_simp; ring
      _ ≤ Q := hQ


/-- All nontrivial projector ranks and the full original strict error range
obey a combined lower bound in actual infinite seed-averaged query costs. -/
theorem instrument_machine_expected_full_range_lower {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon < (beta-alpha)/4)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e z rec => decide (|decode j e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤
        ENNReal.ofReal Q) :
    max ((1-beta)/(12*epsilon))
      ((min (poissonAllRankLowerConstant alpha beta) ((1-beta)*(beta-alpha))/96)*
        min (d:ℝ) (1/epsilon^2)) ≤ Q := by
  by_cases hsmall : epsilon ≤ (beta-alpha)/8
  · have hs := instrument_machine_expected_combined_lower
      Pi hPi h0 h1 alpha beta epsilon ha hab hb he hsmall v hv k p M hM c sigma hsigma
      decode Q hQ0 hsuccess hQ
    apply (max_le_max le_rfl ?_).trans hs
    apply mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    exact le_min (Nat.cast_nonneg d) (by positivity)
  · have hpair := native_full_range_pair Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ
    exact native_large_error_arithmetic (beta-alpha) beta epsilon
      (poissonAllRankLowerConstant alpha beta) (d:ℝ) Q (by linarith) hb
      (lt_of_not_ge hsmall).le (Nat.cast_nonneg d) hpair

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
