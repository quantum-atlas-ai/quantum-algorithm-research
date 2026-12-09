import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneMinLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudePureQueryPositive
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Uniform data-dimension lower bound for given rank-one targets

The small-data regime is filled by genuine zero-query impossibility. The
constant below depends only on the fixed interior interval, not data size,
auxiliary size, input, estimator or precision. The precision range is the
explicit epsilon <= (beta-alpha)/8 range of the original hard-pair theorem.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical

/-- A positive interval-only constant, including the small-data fallback. -/
noncomputable def poissonRankOneLowerConstant (alpha beta : ℝ) : ℝ :=
  (1/2) * min ((25/1296) * min ((1-(alpha+beta)/2)^2/4) (1/384))
    (1/(1+2400*(1-(alpha+beta)/2)^2/(beta-alpha)^2))

/-- The constant is strictly positive throughout every fixed interior interval. -/
theorem poisson_rankOne_lower_constant_pos (alpha beta : ℝ)
    (_ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) :
    0 < poissonRankOneLowerConstant alpha beta := by
  have hq : 0 < 1-(alpha+beta)/2 := by linarith
  have hw : 0 < beta-alpha := sub_pos.mpr hab
  unfold poissonRankOneLowerConstant
  positivity

private theorem rankOne_nontrivial {n : ℕ} (hn : 0 < n)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) :
    IsOrthogonalProjector (outerProduct u) ∧ outerProduct u ≠ 0 ∧ outerProduct u ≠ 1 := by
  have ht : Matrix.trace (outerProduct u) = 1 := (outerProduct_density hu).2
  refine ⟨isOrthogonalProjector_outerProduct hu, ?_, ?_⟩
  · intro h
    rw [h] at ht
    simp at ht
  · intro h
    rw [h] at ht
    have hr := congrArg Complex.re ht
    norm_num [Matrix.trace] at hr
    omega

private theorem rankOne_amplitude_local {n : ℕ}
    (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (U : Operator (n+1)) :
    poissonRankOneAmplitude u v U = localBaseAmplitude (outerProduct u) U v := by
  let x := ApplyGate (outerProduct u) (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  have hx : branchMass x = ‖toEuclidean_fromVec x‖^2 :=
    (norm_toEuclidean_fromVec_sq x).symm
  rw [hx, Real.sqrt_sq (norm_nonneg _)]

private theorem min_scaled_lower (a b n r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n) (hr : 0 ≤ r) :
    min a b * min n r ≤ min (a*r) (b*n) := by
  exact le_min (mul_le_mul (min_le_left a b) (min_le_right n r)
    (le_min hn hr) ha) (mul_le_mul (min_le_right a b) (min_le_left n r)
      (le_min hn hr) hb)

/-- All positive data sizes, arbitrary given rank-one target and finite workspace. -/
theorem poisson_rankOne_uniform_query_lower (n : ℕ) (hn : 0 < n)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin ((n+1)*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n+1)*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator (n+1), U ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ →
      alpha ≤ poissonRankOneAmplitude u v U → poissonRankOneAmplitude u v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonRankOneAmplitude u v U| ≤ epsilon))) :
    poissonRankOneLowerConstant alpha beta * min (n+1:ℝ) (1/epsilon^2) ≤
      observedQueryBudget P := by
  let q := 1-(alpha+beta)/2
  let w := beta-alpha
  let M := 2400*q^2/w^2
  let A := (25/1296:ℝ)*min (q^2/4) (1/384)
  let c := min A (1/(1+M))
  let r := 1/epsilon^2
  have hq : 0 < q := by dsimp [q]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hc : 0 ≤ c := by dsimp [c,A]; positivity
  have hmiddle : c*min (n:ℝ) r ≤ (observedQueryBudget P:ℝ) := by
    by_cases hlarge : M ≤ (n:ℝ)
    · have hl := poisson_rankOne_workspace_min_lower n hn alpha beta epsilon
        ha hab hb he (by dsimp [w] at hw; linarith) hlarge
        u v hu hv k P hP psi hpsi decode hsuccess
      have hs := min_scaled_lower (q^2/4) (1/384) (n:ℝ) r
        (by positivity) (by positivity) (Nat.cast_nonneg n) hr
      have heq : min (q^2/4*r) ((1/384)*(n:ℝ)) =
          min (q^2/(4*epsilon^2)) ((n:ℝ)/384) := by
        dsimp [r]
        congr 1 <;> ring
      rw [heq] at hs
      calc
        _ ≤ A*min (n:ℝ) r := mul_le_mul_of_nonneg_right (min_le_left _ _)
          (le_min (Nat.cast_nonneg n) hr)
        _ ≤ (25/1296:ℝ)*min (q^2/(4*epsilon^2)) ((n:ℝ)/384) := by
          simpa only [A, mul_assoc] using
            mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 25/1296)
        _ ≤ observedQueryBudget P := hl
    · have hPi := rankOne_nontrivial hn u hu
      have hpositive := amplitude_pure_query_positive (outerProduct u) v 0
        hPi.1 hPi.2.1 hPi.2.2 hv alpha beta epsilon ha hab hb he hew
        k P hP psi hpsi decode (by
          intro U hU hlow hhigh
          have hs := hsuccess U hU
            (by rw [rankOne_amplitude_local]; exact hlow)
            (by rw [rankOne_amplitude_local]; exact hhigh)
          simpa only [rankOne_amplitude_local] using hs)
      have hpositiveR : (1:ℝ) ≤ observedQueryBudget P := by exact_mod_cast hpositive
      calc
        _ ≤ (1/(1+M))*(n:ℝ) :=
          mul_le_mul (min_le_right A _) (min_le_left (n:ℝ) r)
            (le_min (Nat.cast_nonneg n) hr) (by positivity)
        _ ≤ 1 := by
          rw [one_div, inv_mul_eq_div]
          apply (div_le_iff₀ (by positivity : 0 < 1+M)).2
          simp only [one_mul]
          have hsmall : (n:ℝ) < M := lt_of_not_ge hlarge
          linarith
        _ ≤ observedQueryBudget P := hpositiveR
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : min (n+1:ℝ) r / 2 ≤ min (n:ℝ) r := by
    apply le_min
    · have h := min_le_left (n+1:ℝ) r
      linarith
    · have h := min_le_right (n+1:ℝ) r
      linarith
  calc
    _ = c*(min (n+1:ℝ) r/2) := by
      dsimp only [poissonRankOneLowerConstant,c,A,M,q,w,r]
      ring
    _ ≤ c*min (n:ℝ) r := mul_le_mul_of_nonneg_left hhalf hc
    _ ≤ observedQueryBudget P := hmiddle

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
