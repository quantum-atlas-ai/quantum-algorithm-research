import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonProjectorMinLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneUniformLower
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Uniform nullity lower bound for an arbitrary original projector
The original projector's spectral basis is constructed inside the proof. The
small-nullity regime uses the existing original-target zero-query impossibility,
not a concentration assertion outside its domain. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

private theorem block_amplitude_local {d : ℕ}
    (Pi U : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    poissonBlockAmplitude Pi v U = localBaseAmplitude Pi U v := by
  let x := ApplyGate Pi (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  have hx : branchMass x = ‖toEuclidean_fromVec x‖^2 :=
    (norm_toEuclidean_fromVec_sq x).symm
  rw [hx, Real.sqrt_sq (norm_nonneg _)]

private theorem block_min_scaled_lower (a b n r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n) (hr : 0 ≤ r) :
    min a b * min n r ≤ min (a*r) (b*n) := by
  exact le_min (mul_le_mul (min_le_left a b) (min_le_right n r)
    (le_min hn hr) ha) (mul_le_mul (min_le_right a b) (min_le_left n r)
      (le_min hn hr) hb)

/-- All nontrivial projectors and all data sizes, with the original identity workspace. -/
theorem poisson_projector_uniform_nullity_lower {d : ℕ} (Pi : Operator d)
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
    poissonRankOneLowerConstant alpha beta *
      min (((d-Matrix.rank Pi:ℕ):ℝ)+1) (1/epsilon^2) ≤ observedQueryBudget P := by
  let n := d-Matrix.rank Pi
  obtain ⟨nn,rr,e,W,hnn,_hW,_hPW,hd,hrank⟩ :=
    poisson_projector_block_basis Pi hPi h0 h1 0 (by norm_num) (by norm_num)
  have hn : 0 < n := by dsimp [n]; omega
  let zero : Fin d := e (.inl 0)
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
    · have hl := poisson_projector_min_lower Pi hPi h0 h1 alpha beta epsilon
        ha hab hb he (by dsimp [w] at hw; linarith) hlarge
        v hv k P hP psi hpsi decode hsuccess
      have hs := block_min_scaled_lower (q^2/4) (1/384) (n:ℝ) r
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
    · have hpositive := amplitude_pure_query_positive Pi v zero
        hPi h0 h1 hv alpha beta epsilon ha hab hb he hew
        k P hP psi hpsi decode (by
          intro U hU hlow hhigh
          have hs := hsuccess U hU
            (by rw [block_amplitude_local]; exact hlow)
            (by rw [block_amplitude_local]; exact hhigh)
          simpa only [block_amplitude_local] using hs)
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
      dsimp only [poissonRankOneLowerConstant,c,A,M,q,w,r,n]
      ring
    _ ≤ c*min (n:ℝ) r := mul_le_mul_of_nonneg_left hhalf hc
    _ ≤ observedQueryBudget P := hmiddle

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
