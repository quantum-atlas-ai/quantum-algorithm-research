import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyReadout
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyForwardProgram
import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Real finite Ramsey POVMs and their square-root instruments

Validity is obtained from the explicit effects, not assumed through a
correctness field. The actual ordinary forward program may be inserted into
the instrument with no eigenvector promise on its output. Its complete outcome
law is invariant under any unit-modulus global phase. Signed-mean stability
uses the Hilbert norm of full states, retaining complementary-space mass.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped ComplexOrder

noncomputable def ramseyPOVM
    {I : Type} [Fintype I] [DecidableEq I] (ep em : Qatlib.Foundations.PureStateMath.QState I)
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (axis : Bool) : POVM Bool I where
  mats b := ⟨ramseyEffect ep em axis b, (ramsey_effects_valid ep em hp hm hpm axis).1 b |>.isHermitian⟩
  nonneg b := HermitianMat.zero_le_iff.mpr ((ramsey_effects_valid ep em hp hm hpm axis).1 b)
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    exact (ramsey_effects_valid ep em hp hm hpm axis).2

/-- The full instrument output law, for arbitrary inputs including leaked mass. -/
theorem ramsey_instrument_born (d : ℕ) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (axis b : Bool) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct psi) b =
    Qatlib.Foundations.PureStateMath.MeasureProb psi Finset.univ / 2 + (if b then (1 : ℝ) else -1) *
      (if axis then (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi)).im
        else (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi)).re) := by
  rw [instrumentProb_ofPOVM]
  change (Matrix.trace (ramseyEffect ep em axis b * outerProduct psi)).re = _
  cases axis
  · exact (ramsey_effect_born_trace ep em psi b).1
  · exact (ramsey_effect_born_trace ep em psi b).2

/-- The same executed ordinary word supplies the readout state and charged queries. -/
theorem ramsey_executed_instrument_and_queries
    (d : ℕ) (U U0 G1 G2 G3 : Matrix (Fin d) (Fin d) ℂ)
    (ep em psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em)
    (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) (q : ℕ) (axis b : Bool) :
    let out := Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis)) (outerProduct out) b =
      Qatlib.Foundations.PureStateMath.MeasureProb out Finset.univ / 2 + (if b then (1 : ℝ) else -1) *
        (if axis then (Qatlib.Foundations.PureStateMath.Inner ep out * star (Qatlib.Foundations.PureStateMath.Inner em out)).im
          else (Qatlib.Foundations.PureStateMath.Inner ep out * star (Qatlib.Foundations.PureStateMath.Inner em out)).re) ∧
    QueryCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 4 * q := by
  exact ⟨ramsey_instrument_born d ep em hp hm hpm axis b _,
    (ramsey_forward_power_run_cost U U0 G1 G2 G3 q psi).2.1⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- A global phase cannot alter any full-space instrument outcome, even on a raw input. -/
theorem ramsey_instrument_phase_invariant
    (d : ℕ) (ep em psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (axis b : Bool) :
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct (ζ • psi)) b =
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct psi) b := by
  have hz : ζ * star ζ = 1 := by
    change ζ * (starRingEnd ℂ) ζ = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  have he : outerProduct (ζ • psi) = outerProduct psi := by
    ext i j
    simp only [outerProduct_apply, Pi.smul_apply, smul_eq_mul, map_mul, starRingEnd_apply]
    calc
      _ = (ζ * star ζ) * (psi i * star (psi j)) := by ring
      _ = _ := by rw [hz, one_mul]
  rw [he]

private theorem ramsey_inner_norm_le (d : ℕ) (x y : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hx : Qatlib.Foundations.PureStateMath.Normalized x) : ‖Qatlib.Foundations.PureStateMath.Inner x y‖ ≤ ‖toEuclidean_fromVec y‖ := by
  rw [← inner_euclidean_fromVec]
  simpa only [(normalized_iff_norm_toEuclidean_fromVec x).mp hx, one_mul] using
    norm_inner_le_norm (toEuclidean_fromVec x) (toEuclidean_fromVec y)

private theorem ramsey_coherence_stability (d : ℕ) (ep em psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) (hphi : Qatlib.Foundations.PureStateMath.Normalized phi) :
    ‖Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi) - Qatlib.Foundations.PureStateMath.Inner ep phi * star (Qatlib.Foundations.PureStateMath.Inner em phi)‖ ≤
      2 * ‖toEuclidean_fromVec (psi - phi)‖ := by
  have hsub (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Qatlib.Foundations.PureStateMath.Inner v psi - Qatlib.Foundations.PureStateMath.Inner v phi = Qatlib.Foundations.PureStateMath.Inner v (psi - phi) := by
    simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hp' := ramsey_inner_norm_le d ep (psi - phi) hp
  have hm' := ramsey_inner_norm_le d em (psi - phi) hm
  have he1 : ‖Qatlib.Foundations.PureStateMath.Inner em psi‖ ≤ 1 := by
    simpa only [(normalized_iff_norm_toEuclidean_fromVec psi).mp hpsi] using
      ramsey_inner_norm_le d em psi hm
  have he2 : ‖Qatlib.Foundations.PureStateMath.Inner ep phi‖ ≤ 1 := by
    simpa only [(normalized_iff_norm_toEuclidean_fromVec phi).mp hphi] using
      ramsey_inner_norm_le d ep phi hp
  rw [show Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi) - Qatlib.Foundations.PureStateMath.Inner ep phi * star (Qatlib.Foundations.PureStateMath.Inner em phi) =
    (Qatlib.Foundations.PureStateMath.Inner ep psi - Qatlib.Foundations.PureStateMath.Inner ep phi) * star (Qatlib.Foundations.PureStateMath.Inner em psi) +
      Qatlib.Foundations.PureStateMath.Inner ep phi * star (Qatlib.Foundations.PureStateMath.Inner em psi - Qatlib.Foundations.PureStateMath.Inner em phi) by rw [star_sub]; ring]
  calc
    _ ≤ ‖(Qatlib.Foundations.PureStateMath.Inner ep psi - Qatlib.Foundations.PureStateMath.Inner ep phi) * star (Qatlib.Foundations.PureStateMath.Inner em psi)‖ +
        ‖Qatlib.Foundations.PureStateMath.Inner ep phi * star (Qatlib.Foundations.PureStateMath.Inner em psi - Qatlib.Foundations.PureStateMath.Inner em phi)‖ := norm_add_le _ _
    _ = ‖Qatlib.Foundations.PureStateMath.Inner ep (psi - phi)‖ * ‖Qatlib.Foundations.PureStateMath.Inner em psi‖ +
        ‖Qatlib.Foundations.PureStateMath.Inner ep phi‖ * ‖Qatlib.Foundations.PureStateMath.Inner em (psi - phi)‖ := by simp only [norm_mul, norm_star, hsub]
    _ ≤ ‖toEuclidean_fromVec (psi - phi)‖ * 1 + 1 * ‖toEuclidean_fromVec (psi - phi)‖ :=
      add_le_add (mul_le_mul hp' he1 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul he2 hm' (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- Actual signed X/Y means are Lipschitz in the Hilbert state error; no leakage is discarded. -/
theorem ramsey_signed_mean_stability
    (d : ℕ) (ep em psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) (hphi : Qatlib.Foundations.PureStateMath.Normalized phi) (axis : Bool) :
    |(2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct psi) true - 1) -
      (2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct phi) true - 1)| ≤ 4 * ‖toEuclidean_fromVec (psi - phi)‖ := by
  rw [ramsey_instrument_born, ramsey_instrument_born,
    measureProb_univ hpsi, measureProb_univ hphi]
  have hc := ramsey_coherence_stability d ep em psi phi hp hm hpsi hphi
  have hr := (Complex.abs_re_le_norm
    (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi) - Qatlib.Foundations.PureStateMath.Inner ep phi * star (Qatlib.Foundations.PureStateMath.Inner em phi))).trans hc
  have hi := (Complex.abs_im_le_norm
    (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi) - Qatlib.Foundations.PureStateMath.Inner ep phi * star (Qatlib.Foundations.PureStateMath.Inner em phi))).trans hc
  simp only [Complex.sub_re] at hr
  simp only [Complex.sub_im] at hi
  have ha (a b : ℝ) : |(2 * (1 / 2 + a) - 1) - (2 * (1 / 2 + b) - 1)| =
      2 * |a - b| := by
    rw [show (2 * (1 / 2 + a) - 1) - (2 * (1 / 2 + b) - 1) = 2 * (a - b) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  cases axis <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul, ha]
  · linarith
  · linarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- State error modulo any global phase controls the actual trigonometric signal bias. -/
theorem ramsey_signed_signal_error (d : ℕ) (ep em psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (theta : ℝ) (q : ℕ) (axis : Bool) :
    |(2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct psi) true - 1) -
      (if axis then Real.sin ((q : ℝ) * theta) else Real.cos ((q : ℝ) * theta))| ≤
      4 * ‖toEuclidean_fromVec (psi - ζ • ramseyPhaseState ep em ((q : ℝ) * theta))‖ := by
  have hi := ramsey_ideal_xy_born ep em hp hm hpm theta q
  have hn : Qatlib.Foundations.PureStateMath.Normalized (ζ • ramseyPhaseState ep em ((q : ℝ) * theta)) := by
    rw [normalized_iff_norm_toEuclidean_fromVec]
    change ‖ζ • toEuclidean_fromVec (ramseyPhaseState ep em ((q : ℝ) * theta))‖ = 1
    rw [norm_smul, hζ, (normalized_iff_norm_toEuclidean_fromVec _).mp hi.1, mul_one]
  have hs := ramsey_signed_mean_stability d ep em psi
    (ζ • ramseyPhaseState ep em ((q : ℝ) * theta)) hp hm hpm hpsi hn axis
  rw [ramsey_instrument_phase_invariant d ep em _ hp hm hpm ζ hζ] at hs
  have he : 2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct (ramseyPhaseState ep em ((q : ℝ) * theta))) true - 1 =
      (if axis then Real.sin ((q : ℝ) * theta) else Real.cos ((q : ℝ) * theta)) := by
    rw [instrumentProb_ofPOVM]
    change 2 * (Matrix.trace (ramseyEffect ep em axis true *
      outerProduct (ramseyPhaseState ep em ((q : ℝ) * theta)))).re - 1 = _
    cases axis
    · rw [(hi.2 true).1]; simp only [if_true, Bool.false_eq_true, if_false]; ring
    · rw [(hi.2 true).2]; simp only [if_true]; ring
  rwa [he] at hs

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
