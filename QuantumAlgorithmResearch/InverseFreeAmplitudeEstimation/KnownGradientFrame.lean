import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalGradient
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyReadout
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Concepts.AmplitudeCore.InvFreePhase.Qubitization
import Mathlib.Tactic.LinearCombination
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP

/-!
# Explicit known gradient frame

The frame is computed from Pi, U0 and the known anchor v. No spectral data of
an unknown residual is supplied. Its equal superposition is exactly v, so
an explicit complex preparation of the known anchor suffices for Ramsey.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def localGradientScale {I : Type} [Fintype I]
    (Pi U0 : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) : ℝ :=
  Real.sqrt (1 - (localBaseAmplitude Pi U0 v)^2) / 2

noncomputable def localGradientDirection {I : Type} [Fintype I]
    (Pi U0 : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.QState I :=
  (Real.sqrt (1 - (localBaseAmplitude Pi U0 v)^2) : ℂ)⁻¹ •
    (localGradientVector Pi U0 v - (localBaseAmplitude Pi U0 v : ℂ) • v)

noncomputable def localGradientPlus {I : Type} [Fintype I]
    (Pi U0 : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.QState I :=
  (Real.sqrt 2 : ℂ)⁻¹ • (v - Complex.I • localGradientDirection Pi U0 v)

noncomputable def localGradientMinus {I : Type} [Fintype I]
    (Pi U0 : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.QState I :=
  (Real.sqrt 2 : ℂ)⁻¹ • (v + Complex.I • localGradientDirection Pi U0 v)

private theorem known_inner_norm_sq {I : Type} [Fintype I] [DecidableEq I]
    (x : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.Inner x x = (‖toEuclidean_fromVec x‖^2 : ℝ) := by
  rw [Qatlib.Foundations.PureStateMath.inner_self, ← Complex.ofReal_sum, norm_toEuclidean_fromVec_sq]

/-- The normalized projected pullback and its real overlap are derived from Pi/U0. -/
theorem local_gradient_vector_geometry (d : ℕ)
    (Pi U0 : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ha : 0 < localBaseAmplitude Pi U0 v) :
    Qatlib.Foundations.PureStateMath.Normalized (localGradientVector Pi U0 v) ∧
      Qatlib.Foundations.PureStateMath.Inner v (localGradientVector Pi U0 v) = (localBaseAmplitude Pi U0 v : ℂ) := by
  let a := localBaseAmplitude Pi U0 v
  let y := U0 *ᵥ v
  let x := Pi *ᵥ y
  let b := U0.conjTranspose *ᵥ x
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hxx : Qatlib.Foundations.PureStateMath.Inner x x = (a : ℂ)^2 := by
    change Qatlib.Foundations.PureStateMath.Inner x x = (‖toEuclidean_fromVec x‖ : ℂ)^2
    simpa only [Complex.ofReal_pow] using known_inner_norm_sq x
  have hPih : Pi.conjTranspose = Pi := hPi.2
  have hbb : Qatlib.Foundations.PureStateMath.Inner b b = (a : ℂ)^2 := by
    exact (inner_applyGate (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0) x x).trans hxx
  have hproj : Qatlib.Foundations.PureStateMath.Inner x x = Qatlib.Foundations.PureStateMath.Inner y x := by
    change Qatlib.Foundations.PureStateMath.Inner (Pi *ᵥ y) (Pi *ᵥ y) = Qatlib.Foundations.PureStateMath.Inner y (Pi *ᵥ y)
    rw [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_mulVec_left, hPih, Matrix.mulVec_mulVec, hPi.1]
  have hvb : Qatlib.Foundations.PureStateMath.Inner v b = (a : ℂ)^2 := by
    calc
      _ = Qatlib.Foundations.PureStateMath.Inner y x := (Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_mulVec_left U0 v x).symm
      _ = Qatlib.Foundations.PureStateMath.Inner x x := hproj.symm
      _ = _ := hxx
  constructor
  · rw [normalized_iff_inner_self]
    change Qatlib.Foundations.PureStateMath.Inner ((a : ℂ)⁻¹ • b) ((a : ℂ)⁻¹ • b) = 1
    rw [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_left, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right, hbb]
    field_simp
    rw [map_div₀, map_one, Complex.conj_ofReal, one_div, mul_inv_cancel₀ haC]
  · change Qatlib.Foundations.PureStateMath.Inner v ((a : ℂ)⁻¹ • b) = (a : ℂ)
    rw [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right, hvb]
    field_simp

/-- The explicitly normalized direction is orthogonal to the known anchor. -/
theorem local_gradient_direction_geometry (d : ℕ)
    (Pi U0 : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha0 : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) :
    Qatlib.Foundations.PureStateMath.Normalized (localGradientDirection Pi U0 v) ∧
      Qatlib.Foundations.PureStateMath.Inner v (localGradientDirection Pi U0 v) = 0 := by
  let a := localBaseAmplitude Pi U0 v
  let s := Real.sqrt (1 - a^2)
  let phi := localGradientVector Pi U0 v
  obtain ⟨hphi, hvphi⟩ := local_gradient_vector_geometry d Pi U0 v hPi hU0 ha0
  change Qatlib.Foundations.PureStateMath.Inner v phi = (a : ℂ) at hvphi
  have hvv := (normalized_iff_inner_self v).mp hv
  have hpp := (normalized_iff_inner_self phi).mp hphi
  have hpv : Qatlib.Foundations.PureStateMath.Inner phi v = (a : ℂ) := by
    rw [Qatlib.Foundations.PureStateMath.BornBridge.inner_conj_symm, hvphi]
    simp
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by dsimp [a]; nlinarith)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hs2 : (s : ℂ)^2 = 1 - (a : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (show 0 ≤ 1 - a^2 by dsimp [a]; nlinarith))
  have hres : Qatlib.Foundations.PureStateMath.Inner (phi - (a : ℂ) • v) (phi - (a : ℂ) • v) =
      1 - (a : ℂ)^2 := by
    simp only [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_sub_left, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_sub_right,
      Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_left, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right,
      hvv, hpp, hvphi, hpv, Complex.conj_ofReal]
    ring
  constructor
  · rw [normalized_iff_inner_self]
    change Qatlib.Foundations.PureStateMath.Inner ((s : ℂ)⁻¹ • (phi - (a : ℂ) • v))
      ((s : ℂ)⁻¹ • (phi - (a : ℂ) • v)) = 1
    rw [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_left, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right, hres, ← hs2]
    field_simp
    rw [map_div₀, map_one, Complex.conj_ofReal, one_div, mul_inv_cancel₀ hsC]
  · change Qatlib.Foundations.PureStateMath.Inner v ((s : ℂ)⁻¹ • (phi - (a : ℂ) • v)) = 0
    rw [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_sub_right,
      Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right, hvphi, hvv]
    ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

private theorem known_inner_add_left {I : Type} [Fintype I]
    (x y z : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.Inner (x + y) z = Qatlib.Foundations.PureStateMath.Inner x z + Qatlib.Foundations.PureStateMath.Inner y z := by
  simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct, add_mul, Finset.sum_add_distrib]

private theorem known_inner_add_right {I : Type} [Fintype I]
    (x y z : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.Inner x (y + z) = Qatlib.Foundations.PureStateMath.Inner x y + Qatlib.Foundations.PureStateMath.Inner x z := by
  simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct, mul_add, Finset.sum_add_distrib]

private theorem known_inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1 / 2 := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [inv_pow, hs]
  norm_num

private theorem known_pair_geometry (d : ℕ) (v w : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hw : Qatlib.Foundations.PureStateMath.Normalized w) (hvw : Qatlib.Foundations.PureStateMath.Inner v w = 0) :
    let ep := (Real.sqrt 2 : ℂ)⁻¹ • (v - Complex.I • w)
    let em := (Real.sqrt 2 : ℂ)⁻¹ • (v + Complex.I • w)
    Qatlib.Foundations.PureStateMath.Normalized ep ∧ Qatlib.Foundations.PureStateMath.Normalized em ∧ Qatlib.Foundations.PureStateMath.Inner ep em = 0 := by
  have hvv := (normalized_iff_inner_self v).mp hv
  have hww := (normalized_iff_inner_self w).mp hw
  have hwv : Qatlib.Foundations.PureStateMath.Inner w v = 0 := by rw [Qatlib.Foundations.PureStateMath.BornBridge.inner_conj_symm, hvw]; simp
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [normalized_iff_inner_self]
    simp only [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_left, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right,
      Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_sub_left, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_sub_right,
      hvv, hww, hvw, hwv, Complex.conj_I]
    ring_nf
    norm_num [Complex.I_sq, known_inv_sqrt_two_sq]
    linear_combination 2 * known_inv_sqrt_two_sq
  · rw [normalized_iff_inner_self]
    simp only [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_left, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right,
      known_inner_add_left, known_inner_add_right,
      hvv, hww, hvw, hwv, Complex.conj_I]
    ring_nf
    norm_num [Complex.I_sq, known_inv_sqrt_two_sq]
    linear_combination 2 * known_inv_sqrt_two_sq
  · simp only [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_left, Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right,
      Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_sub_left, known_inner_add_right,
      hvv, hww, hvw, hwv, Complex.conj_I]
    ring_nf
    norm_num [Complex.I_sq]

/-- The actual Ramsey preparation target equals the known anchor, even at degenerate a0. -/
theorem local_gradient_ramsey_state (d : ℕ)
    (Pi U0 : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    ramseyPhaseState (localGradientPlus Pi U0 v) (localGradientMinus Pi U0 v) 0 = v := by
  ext i
  simp only [ramseyPhaseState, localGradientPlus, localGradientMinus,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  ring_nf
  norm_num [known_inv_sqrt_two_sq]
  linear_combination (2 * v i) * known_inv_sqrt_two_sq

private theorem known_pair_gradient (d : ℕ) (v w : Qatlib.Foundations.PureStateMath.QState (Fin d)) (a s : ℝ) :
    (-Complex.I / 2) •
      (Matrix.vecMulVec ((a : ℂ) • v + (s : ℂ) • w) (star v) -
        Matrix.vecMulVec v (star ((a : ℂ) • v + (s : ℂ) • w))) =
      ((s / 2 : ℝ) : ℂ) •
        (outerProduct ((Real.sqrt 2 : ℂ)⁻¹ • (v - Complex.I • w)) -
          outerProduct ((Real.sqrt 2 : ℂ)⁻¹ • (v + Complex.I • w))) := by
  ext i j
  simp [Matrix.vecMulVec, outerProduct_apply, Matrix.smul_apply, Matrix.sub_apply,
    Pi.star_apply]
  ring_nf
  norm_num [known_inv_sqrt_two_sq, Complex.I_sq]
  ring_nf
  rw [known_inv_sqrt_two_sq]
  ring

/-- Explicit frame production from the known projection, unitary and anchor. -/
theorem local_gradient_frame (d : ℕ)
    (Pi U0 : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha0 : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) :
    Qatlib.Foundations.PureStateMath.Normalized (localGradientPlus Pi U0 v) ∧
    Qatlib.Foundations.PureStateMath.Normalized (localGradientMinus Pi U0 v) ∧
    Qatlib.Foundations.PureStateMath.Inner (localGradientPlus Pi U0 v) (localGradientMinus Pi U0 v) = 0 ∧
    localAmplitudeGradient Pi U0 v = (localGradientScale Pi U0 v : ℂ) •
      (outerProduct (localGradientPlus Pi U0 v) - outerProduct (localGradientMinus Pi U0 v)) ∧
    |localGradientScale Pi U0 v| ≤ 1 ∧
    ramseyPhaseState (localGradientPlus Pi U0 v) (localGradientMinus Pi U0 v) 0 = v := by
  let a := localBaseAmplitude Pi U0 v
  let s := Real.sqrt (1 - a^2)
  let w := localGradientDirection Pi U0 v
  obtain ⟨hw, hvw⟩ := local_gradient_direction_geometry d Pi U0 v hPi hU0 hv ha0 ha1
  obtain ⟨hp, hm, hpm⟩ := known_pair_geometry d v w hv hw hvw
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by dsimp [a]; nlinarith)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    exact (Real.sqrt_le_one).mpr (by nlinarith [sq_nonneg a])
  have hdecomp : localGradientVector Pi U0 v = (a : ℂ) • v + (s : ℂ) • w := by
    change localGradientVector Pi U0 v = (a : ℂ) • v +
      (s : ℂ) • ((s : ℂ)⁻¹ • (localGradientVector Pi U0 v - (a : ℂ) • v))
    rw [smul_smul, mul_inv_cancel₀ hsC, one_smul]
    abel
  refine ⟨hp, hm, hpm, ?_, ?_, local_gradient_ramsey_state d Pi U0 v⟩
  · unfold localAmplitudeGradient
    rw [hdecomp]
    exact known_pair_gradient d v w a s
  · change |s / 2| ≤ 1
    rw [abs_of_pos (half_pos hs0)]
    linarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
