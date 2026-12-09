import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosIntegral
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
The physical computational-projector integral of the actual one-site family.
The observable AND initial density are the same literal ketDensity(Ket false).
The readout is defined by the full matrix exponential and trace, rather than
by its scalar closed form. The scalar phase in evolution_shift cancels in the
whole conjugation before extracting the computational projector expectation.

For positive frequency omega the actual integral is
T/2+sin(omega*T)/(2*omega), for every real T, including reversed intervals.
At frequency zero the actual Hamiltonian is scalar and the integral is T.
No oracle comparison, frequency selection, query lower bound or gate program
is constructed here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosProjectorIntegral

open Matrix
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator

/-- The actual known computational state is also the measured projector. -/
noncomputable def P0 : Matrix Bool Bool ℂ := ketDensity (Qatlib.Foundations.PureStateMath.Ket false)

theorem P0_eq_rho0 : P0 = OneSiteHalmosIntegral.rho0 := rfl

theorem P0_trace : Matrix.trace P0 = 1 := by
  simp [P0, ketDensity, Qatlib.Foundations.PureStateMath.Ket, Matrix.trace]

noncomputable def readout (a ω t : ℝ) : ℝ :=
  (Matrix.trace (((HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a (ω/2)) t)ᴴ *
    P0 * HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a (ω/2)) t) * P0)).re

noncomputable def integral (a ω T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, readout a ω t

/-- Equality with the actual evolved-density trace, retaining the same P0. -/
theorem readout_schrodinger (a ω t : ℝ) :
    readout a ω t =
      (Matrix.trace (P0 *
        (HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a (ω/2)) t * P0 *
          (HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a (ω/2)) t)ᴴ))).re := by
  let V := HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a (ω/2)) t
  have hc := Matrix.trace_mul_cycle' P0 (V*P0) Vᴴ
  have he : Matrix.trace (P0*(V*P0*Vᴴ)) = Matrix.trace ((Vᴴ*P0*V)*P0) := by
    simpa only [Matrix.mul_assoc] using hc
  exact congrArg Complex.re he.symm

private theorem phase_unit (c t : ℝ) :
    star (Complex.exp (-Complex.I*(c : ℂ)*(t : ℂ))) *
      Complex.exp (-Complex.I*(c : ℂ)*(t : ℂ)) = 1 := by
  have hn : ‖Complex.exp (-Complex.I*(c : ℂ)*(t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
  norm_num

/-- Full matrix phase cancellation, before any state or entry is selected. -/
theorem projector_orbit_shift (a ω t : ℝ) :
    (HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a (ω/2)) t)ᴴ * P0 *
      HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a (ω/2)) t =
      (HamiltonianEvolution (tiltedCenter (ω/2) 0) t)ᴴ * P0 *
        HamiltonianEvolution (tiltedCenter (ω/2) 0) t := by
  rw [OneSiteHalmosIntegral.evolution_shift]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hp := (mul_comm
      (Complex.exp (-Complex.I*((a-ω/2 : ℝ) : ℂ)*(t : ℂ)))
      (star (Complex.exp (-Complex.I*((a-ω/2 : ℝ) : ℂ)*(t : ℂ))))).trans
    (phase_unit (a-ω/2) t)
  rw [hp, one_smul]

private theorem projector_trace (V : Matrix Bool Bool ℂ) :
    Matrix.trace ((Vᴴ*P0*V)*P0) = star (V false false)*V false false := by
  simp [P0, ketDensity, Qatlib.Foundations.PureStateMath.Ket, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem center_entry (ω t : ℝ) (hω : 0 ≤ ω) :
    HamiltonianEvolution (tiltedCenter (ω/2) 0) t false false =
      (Real.cos ((ω/2)*t) : ℂ) := by
  have hR : tiltedRadius (ω/2) 0 = ω/2 := by
    simp [tiltedRadius, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : 0 ≤ ω/2)]
  rw [tilted_center_evolution_closed, hR]
  simp [tiltedCenter, Matrix.smul_apply, Matrix.add_apply, PauliX, permMatrix]

/-- Derived from the actual whole-matrix evolution and fixed known density. -/
theorem readout_eq_cos_sq (a ω t : ℝ) (hω : 0 ≤ ω) :
    readout a ω t = (Real.cos ((ω/2)*t))^2 := by
  unfold readout
  rw [projector_orbit_shift, projector_trace, center_entry ω t hω]
  simp only [RCLike.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]

theorem readout_eq_half_cos (a ω t : ℝ) (hω : 0 ≤ ω) :
    readout a ω t = (1+Real.cos (ω*t))/2 := by
  rw [readout_eq_cos_sq a ω t hω]
  have hc := Real.cos_two_mul' ((ω/2)*t)
  have hs := Real.sin_sq_add_cos_sq ((ω/2)*t)
  rw [show 2*((ω/2)*t) = ω*t by ring] at hc
  nlinarith

/-- Actual integral; time is unrestricted and no caller integral law is used. -/
theorem integral_closed (a ω T : ℝ) (hω : 0 < ω) :
    integral a ω T = T/2+Real.sin (ω*T)/(2*ω) := by
  unfold integral
  simp_rw [readout_eq_half_cos a ω _ hω.le]
  have hc : IntervalIntegrable (fun t : ℝ => Real.cos (ω*t)) MeasureTheory.volume 0 T :=
    (show Continuous (fun t : ℝ => Real.cos (ω*t)) from by fun_prop).intervalIntegrable 0 T
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (intervalIntegrable_const) hc, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ)) (b := T)
      (c := ω) (ne_of_gt hω), integral_cos]
  simp only [mul_zero, Real.sin_zero, sub_zero, smul_eq_mul, mul_one,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem readout_zero_frequency (a t : ℝ) : readout a 0 t = 1 := by
  rw [readout_eq_cos_sq a 0 t (by norm_num)]
  simp

theorem integral_zero_frequency (a T : ℝ) : integral a 0 T = T := by
  unfold integral
  simp_rw [readout_zero_frequency]
  simp

theorem integral_zero_time (a ω : ℝ) : integral a ω 0 = 0 := by simp [integral]

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosProjectorIntegral
