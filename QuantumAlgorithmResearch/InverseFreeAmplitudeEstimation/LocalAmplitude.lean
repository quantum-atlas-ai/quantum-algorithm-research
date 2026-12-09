import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalGradient
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalTaylor
import Qatlib.Concepts.CopyEvolution.Discriminate.UnitaryExponentialRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Actual projected exponential amplitude: quadratic remainder

Every norm is the Hilbert vector norm or its induced L2 operator norm.
The exponential is an analysis object, not an uncharged oracle instruction.
A known rank-two gradient decomposition and the observed relative phase give
a total clipped amplitude report. Its error includes the actual Taylor
remainder, and a unit-modulus projective gauge does not change the target.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

theorem local_amplitude_taylor
    (d : ℕ) (P U0 H : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hP : IsOrthogonalProjector P)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hH : H.IsHermitian)
    (hv : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector v‖ = 1)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : α / 2 ≤ localBaseAmplitude P U0 v)
    (hsmall : ‖H‖ ≤ localBaseAmplitude P U0 v / 2) :
    |‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector
        (P *ᵥ (U0 *ᵥ (NormedSpace.exp (Complex.I • H) *ᵥ v)))‖ -
        localBaseAmplitude P U0 v -
        (Matrix.trace (localAmplitudeGradient P U0 v * H)).re| ≤
      3 * ‖H‖ ^ 2 / α := by
  let a := localBaseAmplitude P U0 v
  have ha0 : 0 < a := lt_of_lt_of_le (half_pos hα0) ha
  have hPn : ‖P‖ ≤ 1 := IsStarProjection.norm_le P ⟨hP.1, hP.2⟩
  have hUn : ‖U0‖ ≤ 1 := l2_norm_unitary_le_one hU0
  have hPU (w : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ w))‖ ≤ ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector w‖ := by
    calc
      _ ≤ ‖P‖ * ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (U0 *ᵥ w)‖ :=
        Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le _ _
      _ ≤ ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (U0 *ᵥ w)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hPn
      _ ≤ ‖U0‖ * ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector w‖ :=
        Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le _ _
      _ ≤ ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector w‖ := mul_le_of_le_one_left (norm_nonneg _) hUn
  let E := NormedSpace.exp (Complex.I • H) - 1 - Complex.I • H
  have hE : ‖E‖ ≤ ‖H‖ ^ 2 / 2 := by
    have hh := (hamiltonian_exponential_lipschitz_and_quadratic d H (-1) hH).2
    simpa [E, HamiltonianEvolution, sub_eq_add_neg] using hh
  let x := Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ v))
  let y := Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Complex.I • (P *ᵥ (U0 *ᵥ (H *ᵥ v))))
  let r := Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ (E *ᵥ v)))
  have hx : ‖x‖ = a := rfl
  have hy : ‖y‖ ≤ ‖H‖ := by
    change ‖Complex.I • Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ (H *ᵥ v)))‖ ≤ _
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (hPU _).trans (by simpa [hv] using Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le H v)
  have hr : ‖r‖ ≤ ‖H‖ ^ 2 / 2 := by
    have hEv : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (E *ᵥ v)‖ ≤ ‖E‖ := by
      simpa [hv] using Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le E v
    exact (hPU _).trans (hEv.trans hE)
  have hsplit : Qatlib.Concepts.BlockEncoding.Postselection.stateVector
      (P *ᵥ (U0 *ᵥ (NormedSpace.exp (Complex.I • H) *ᵥ v))) = x + y + r := by
    change WithLp.toLp 2 (P *ᵥ (U0 *ᵥ (NormedSpace.exp (Complex.I • H) *ᵥ v))) =
      WithLp.toLp 2 (P *ᵥ (U0 *ᵥ v) + Complex.I • (P *ᵥ (U0 *ᵥ (H *ᵥ v))) +
        P *ᵥ (U0 *ᵥ (E *ᵥ v)))
    apply congrArg (WithLp.toLp 2)
    simp [E, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec]
  have hlin := norm_add_linearization_with_remainder x y r (by simpa [hx] using ha0)
    (by simpa [hx] using hy.trans hsmall)
  rw [← hsplit, hx] at hlin
  rw [local_gradient_trace_eq P U0 H v hP hH ha0]
  change |‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector
      (P *ᵥ (U0 *ᵥ (NormedSpace.exp (Complex.I • H) *ᵥ v)))‖ - a -
      (inner ℂ x y).re / a| ≤ _
  have hsquare : ‖y‖ ^ 2 ≤ ‖H‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hinv : 1 / a ≤ 2 / α := by
    apply (div_le_div_iff₀ ha0 hα0).mpr
    linarith
  calc
    _ ≤ ‖y‖ ^ 2 / a + ‖r‖ := hlin
    _ ≤ ‖H‖ ^ 2 / a + ‖H‖ ^ 2 / 2 :=
      add_le_add (div_le_div_of_nonneg_right hsquare ha0.le) hr
    _ ≤ 3 * ‖H‖ ^ 2 / α := by
      have hm := mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖H‖)
      have hal : (1 / 2 : ℝ) ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith)
      have hm2 := mul_le_mul_of_nonneg_right hal (sq_nonneg ‖H‖)
      calc
        _ = (1 / a) * ‖H‖ ^ 2 + (1 / 2) * ‖H‖ ^ 2 := by ring
        _ ≤ (2 / α) * ‖H‖ ^ 2 + (1 / α) * ‖H‖ ^ 2 := add_le_add hm hm2
        _ = _ := by ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

/-- Total amplitude postprocessing uses known data and the observed phase only. -/
noncomputable def localAmplitudeReport (a0 g thetaHat : ℝ) : ℝ :=
  max 0 (min 1 (a0 + g * thetaHat / 4))

/-- Every record, including failed records, produces an admissible amplitude report. -/
theorem localAmplitudeReport_mem (a0 g thetaHat : ℝ) :
    0 ≤ localAmplitudeReport a0 g thetaHat ∧ localAmplitudeReport a0 g thetaHat ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem amplitude_clip_error (x a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |max 0 (min 1 x) - a| ≤ |x - a| := by
  by_cases hx0 : x ≤ 0
  · rw [min_eq_right (hx0.trans (by norm_num)), max_eq_left hx0, zero_sub, abs_neg,
      abs_of_nonneg ha0, abs_of_nonpos (by linarith : x - a ≤ 0)]
    linarith
  · by_cases hx1 : 1 ≤ x
    · rw [min_eq_left hx1, max_eq_right (by norm_num),
        abs_of_nonneg (by linarith : 0 ≤ 1 - a),
        abs_of_nonneg (by linarith : 0 ≤ x - a)]
      linarith
    · rw [min_eq_right (le_of_not_ge hx1), max_eq_right (le_of_not_ge hx0)]

/-- Physical projected Hilbert amplitudes lie in the report interval. -/
theorem local_amplitude_mem (d : ℕ) (P U : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hP : IsOrthogonalProjector P)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    0 ≤ localBaseAmplitude P U v ∧ localBaseAmplitude P U v ≤ 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (U *ᵥ v)‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_applyGate hU hv)
  have hp : ‖P‖ ≤ 1 := IsStarProjection.norm_le P ⟨hP.1, hP.2⟩
  have he := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le P (U *ᵥ v)
  rw [hn, mul_one] at he
  exact he.trans hp

/-- A unit-modulus calibration gauge has no effect on the original Hilbert target. -/
theorem local_amplitude_projective_residual (d : ℕ)
    (P U U0 H : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (hres : U0.conjTranspose * U = z • NormedSpace.exp (Complex.I • H)) :
    localBaseAmplitude P U v =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ (NormedSpace.exp (Complex.I • H) *ᵥ v)))‖ := by
  have hu : U = z • (U0 * NormedSpace.exp (Complex.I • H)) := by
    have hh := congrArg (fun M => U0 * M) hres
    have hunit : U0 * U0.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hU0
    simpa only [← Matrix.mul_assoc, hunit, Matrix.one_mul, Matrix.mul_smul] using hh
  rw [localBaseAmplitude, hu, Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
  change ‖z • Qatlib.Concepts.BlockEncoding.Postselection.stateVector
    (P *ᵥ (U0 *ᵥ (NormedSpace.exp (Complex.I • H) *ᵥ v)))‖ = _
  rw [norm_smul, hz, one_mul]

/-- A known rank-two gradient decomposition gives the real phase coefficient exactly. -/
theorem local_gradient_frame_trace (d : ℕ) (P U0 H : Matrix (Fin d) (Fin d) ℂ)
    (v ep em : Qatlib.Foundations.PureStateMath.QState (Fin d)) (g : ℝ)
    (hgrad : localAmplitudeGradient P U0 v = (g : ℂ) • (outerProduct ep - outerProduct em)) :
    (Matrix.trace (localAmplitudeGradient P U0 v * H)).re =
      g * ((Qatlib.Foundations.PureStateMath.Inner ep (H *ᵥ ep)).re - (Qatlib.Foundations.PureStateMath.Inner em (H *ᵥ em)).re) := by
  have ht (x : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Matrix.trace (outerProduct x * H) = Qatlib.Foundations.PureStateMath.Inner x (H *ᵥ x) := by
    change Matrix.trace (Matrix.vecMulVec x (star x) * H) = _
    rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
    rfl
  rw [hgrad, smul_mul_assoc, sub_mul, Matrix.trace_smul, Matrix.trace_sub, ht, ht]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re]

/-- Frame expectations are controlled by the Hilbert operator norm without a dimension factor. -/
theorem local_frame_expectation_bound (d : ℕ) (H : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) : |(Qatlib.Foundations.PureStateMath.Inner v (H *ᵥ v)).re| ≤ ‖H‖ := by
  have hn := (normalized_iff_norm_toEuclidean_fromVec v).mp hv
  have hi := norm_inner_le_norm (𝕜 := ℂ) (toEuclidean_fromVec v) (toEuclidean_fromVec (H *ᵥ v))
  rw [inner_euclidean_fromVec, hn, one_mul] at hi
  have hm := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le H v
  change ‖toEuclidean_fromVec (H *ᵥ v)‖ ≤ ‖H‖ * ‖toEuclidean_fromVec v‖ at hm
  rw [hn, mul_one] at hm
  exact (Complex.abs_re_le_norm _).trans (hi.trans hm)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

/-- The observed phase and the proved Taylor remainder control the original amplitude. -/
theorem local_amplitude_report_error
    (d : ℕ) (P U U0 H : Matrix (Fin d) (Fin d) ℂ) (v ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hP : IsOrthogonalProjector P) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hH : H.IsHermitian) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hres : U0.conjTranspose * U = z • NormedSpace.exp (Complex.I • H))
    (g : ℝ)
    (hgrad : localAmplitudeGradient P U0 v = (g : ℂ) • (outerProduct ep - outerProduct em))
    (alpha : ℝ) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (hbase : alpha / 2 ≤ localBaseAmplitude P U0 v)
    (hsmall : ‖H‖ ≤ localBaseAmplitude P U0 v / 2) (thetaHat : ℝ) :
    |localAmplitudeReport (localBaseAmplitude P U0 v) g thetaHat - localBaseAmplitude P U v| ≤
      |g| * |thetaHat - 4 * ((Qatlib.Foundations.PureStateMath.Inner ep (H *ᵥ ep)).re - (Qatlib.Foundations.PureStateMath.Inner em (H *ᵥ em)).re)| / 4 +
        3 * ‖H‖ ^ 2 / alpha := by
  let a := localBaseAmplitude P U v
  let a0 := localBaseAmplitude P U0 v
  let delta := (Qatlib.Foundations.PureStateMath.Inner ep (H *ᵥ ep)).re - (Qatlib.Foundations.PureStateMath.Inner em (H *ᵥ em)).re
  have ht := local_amplitude_taylor d P U0 H v hP hU0 hH
    ((normalized_iff_norm_toEuclidean_fromVec v).mp hv) alpha ha0 ha1 hbase hsmall
  rw [← local_amplitude_projective_residual d P U U0 H v hU0 z hz hres,
    local_gradient_frame_trace d P U0 H v ep em g hgrad] at ht
  change |a - a0 - g * delta| ≤ 3 * ‖H‖ ^ 2 / alpha at ht
  have hc := amplitude_clip_error (a0 + g * thetaHat / 4) a
    (local_amplitude_mem d P U v hP hU hv).1 (local_amplitude_mem d P U v hP hU hv).2
  change |localAmplitudeReport a0 g thetaHat - a| ≤ _
  apply hc.trans
  have he : a0 + g * thetaHat / 4 - a =
      g * (thetaHat - 4 * delta) / 4 - (a - a0 - g * delta) := by ring
  rw [he]
  calc
    _ ≤ |g * (thetaHat - 4 * delta) / 4| + |a - a0 - g * delta| := abs_sub _ _
    _ ≤ |g * (thetaHat - 4 * delta) / 4| + 3 * ‖H‖ ^ 2 / alpha := add_le_add le_rfl ht
    _ = _ := by rw [abs_div, abs_mul]; norm_num [delta]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
