import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeHardPair
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeHardGeometry
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeAdaptiveLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeWorkspace
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! # Original-amplitude lower bound for finite randomized adaptive programs

The same estimator, initial density matrix and seed distribution serve every
unknown oracle. The known projector and anchor are arbitrary, and the actual
oracle acts on the data tensor an arbitrary identity auxiliary register.
This proves the inverse-precision component, not a dimension-dependent lower.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

/-- Every nontrivial original target admits two nearby full-space hard oracles. -/
theorem amplitude_original_hard_pair (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta-alpha)/8) :
    ∃ U V : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      alpha ≤ localBaseAmplitude Pi U v ∧ localBaseAmplitude Pi U v ≤ beta ∧
      alpha ≤ localBaseAmplitude Pi V v ∧ localBaseAmplitude Pi V v ≤ beta ∧
      localBaseAmplitude Pi V v-localBaseAmplitude Pi U v=4*epsilon ∧
      ‖U-V‖ ≤ 4*epsilon/(1-beta) := by
  obtain ⟨u,w,hu,hw,hpu,hpw,huw⟩ := amplitude_projector_directions Pi hPi h0 h1
  let a := amplitudeHardLow alpha beta epsilon
  let b := amplitudeHardHigh alpha beta epsilon
  have hlo : alpha ≤ a := by dsimp [a,amplitudeHardLow]; linarith
  have hhi : b ≤ beta := by dsimp [b,amplitudeHardHigh]; linarith
  have hgap : b-a=4*epsilon := by dsimp [a,b,amplitudeHardLow,amplitudeHardHigh]; ring
  have hab' : a ≤ b := by linarith
  have ha0 : 0 ≤ a := ha.le.trans hlo
  have hb0 : 0 ≤ b := ha0.trans hab'
  have ha1 : a ≤ 1 := (hab'.trans hhi).trans hb.le
  have hb1 : b ≤ 1 := hhi.trans hb.le
  let U := amplitudePlaneOracle v u w zero (amplitudeRotation a)
  let V := amplitudePlaneOracle v u w zero (amplitudeRotation b)
  have htU : localBaseAmplitude Pi U v=a := by
    have ht := amplitude_plane_oracle_target Pi v u w zero hv hu hw huw hpu hpw (amplitudeRotation a)
    simpa [U,amplitudeRotation,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha0] using ht
  have htV : localBaseAmplitude Pi V v=b := by
    have ht := amplitude_plane_oracle_target Pi v u w zero hv hu hw huw hpu hpw (amplitudeRotation b)
    simpa [V,amplitudeRotation,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb0] using ht
  refine ⟨U,V,amplitude_plane_oracle_unitary v u w zero hv hu hw huw _
    (amplitude_rotation_unitary a ha0 ha1),
    amplitude_plane_oracle_unitary v u w zero hv hu hw huw _
    (amplitude_rotation_unitary b hb0 hb1),?_,?_,?_,?_,?_,?_⟩
  · rw [htU]; exact hlo
  · rw [htU]; exact hab'.trans hhi
  · rw [htV]; exact hlo.trans hab'
  · rw [htV]; exact hhi
  · rw [htU,htV]; exact hgap
  · have hn := (amplitude_plane_oracle_distance v u w zero hv hu hw huw
        (amplitudeRotation a) (amplitudeRotation b)).trans
        (amplitude_rotation_lipschitz a b beta ha0 hab' hhi hb)
    rwa [hgap] at hn

/-- The inverse-precision lower bound, on the actual original target and the
same randomized adaptive program for every promised oracle. -/
theorem interior_amplitude_adaptive_lower {J : Type} [Fintype J] [DecidableEq J]
    (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta-alpha)/8)
    (k : ℕ) (p : FinDist J) (P : J → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (rho : Operator (d*k)) (hrho : rho.PosSemidef) (htrace : (trace rho).re=1)
    (decode : J → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j record => |decode j record-localBaseAmplitude Pi U v| ≤ epsilon)) :
    (1-beta)/(12*epsilon) ≤ (N:ℝ) := by
  obtain ⟨U,V,hU,hV,hlU,huU,hlV,huV,hgap,hdist⟩ :=
    amplitude_original_hard_pair Pi v zero hPi h0 h1 hv alpha beta epsilon ha hab hb he0 he
  have hsep : 2*epsilon < localBaseAmplitude Pi V v-localBaseAmplitude Pi U v := by
    rw [hgap]; linarith
  have hhybrid := amplitude_seed_two_point_lower p P hP N hN
    (amplitudeOracleLift k U) (amplitudeOracleLift k V)
    (amplitude_oracle_lift_unitary k U hU) (amplitude_oracle_lift_unitary k V hV)
    rho hrho htrace decode (localBaseAmplitude Pi U v) (localBaseAmplitude Pi V v)
    epsilon hsep (hsuccess U hU hlU huU) (hsuccess V hV hlV huV)
  have hbound : (1/3:ℝ) ≤ (N:ℝ)*(4*epsilon/(1-beta)) :=
    hhybrid.trans (mul_le_mul_of_nonneg_left
      ((amplitude_oracle_lift_distance k U V).trans hdist) (Nat.cast_nonneg N))
  rw [← mul_div_assoc] at hbound
  have hh := (le_div_iff₀ (by linarith : 0 < 1-beta)).mp hbound
  apply (div_le_iff₀ (by positivity : 0 < 12*epsilon)).mpr
  nlinarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
