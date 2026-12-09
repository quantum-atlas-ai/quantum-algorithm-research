import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonProjectorLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonGapParameter
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Eliminate the phase parameter for every original nontrivial projector
The actual rejected data dimension is d-rank(Pi). No spectral basis or phase
source is supplied by the estimator. This retains the sharp explicit constants
in the small-error, sufficiently-large-nullity regime. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

/-- A true nullity/precision bound for every given nontrivial orthogonal projector. -/
theorem poisson_projector_min_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/5)
    (hnlarge : 2400*(1-(alpha+beta)/2)^2/(beta-alpha)^2 ≤ ((d-Matrix.rank Pi : ℕ):ℝ))
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    (25/1296:ℝ)*min ((1-(alpha+beta)/2)^2/(4*epsilon^2))
      (((d-Matrix.rank Pi : ℕ):ℝ)/384) ≤ observedQueryBudget P := by
  let n := d-Matrix.rank Pi
  let q := 1-(alpha+beta)/2
  let w := beta-alpha
  have hq : 0 < q := by dsimp [q]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have hwq : w < 2*q := by dsimp [w,q]; linarith
  have hMpos : 0 < 2400*q^2/w^2 := by positivity
  have hnreal : 0 < (n:ℝ) := lt_of_lt_of_le hMpos hnlarge
  have hn : 0 < n := Nat.cast_pos.mp hnreal
  have hp := poisson_gap_parameter_valid n hn q w epsilon hq hw hwq he hew hnlarge
  let rho := poissonGapParameter n q epsilon
  have hl := poisson_projector_query_lower Pi hPi h0 h1 alpha beta epsilon rho
    ha hab hb he hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    v hv k P hP psi hpsi decode hsuccess
  have hi := poisson_gap_parameter_inverse n hn q epsilon hq he
  calc
    _ = (25/1296:ℝ)*(1/rho^2) := by rw [hi]
    _ = (25:ℝ)/(1296*rho^2) := by ring
    _ ≤ observedQueryBudget P := hl

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
