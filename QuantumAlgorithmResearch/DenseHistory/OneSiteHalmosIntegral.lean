import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosOracle
import QuantumAlgorithmResearch.DenseHistory.TiltedLocalODE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
The actual one-Bool shifted Hamiltonian from `OneSiteHalmosOracle`, its full
Y orbit, and the integral in the fixed computational state `|0>`.
The scalar energy shift cancels in the physical conjugation; its phase is
retained in the exact evolution identity.  This module only supplies the
integral and scalar separation for the existing Proposition 6 mechanism.
It makes no query, Born-success, native-program, fixed-gap, or G5 claim.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosIntegral

open Matrix
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator

private theorem scalar_evolution (c t : ℝ) :
    HamiltonianEvolution ((c : ℂ) • (1 : Matrix Bool Bool ℂ)) t =
      Complex.exp (-Complex.I*(c : ℂ)*(t : ℂ)) • (1 : Matrix Bool Bool ℂ) := by
  have hd : (c : ℂ) • (1 : Matrix Bool Bool ℂ) =
      Matrix.diagonal (fun _ : Bool => (c : ℂ)) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [hd, ← diagonal_evolution_eq_hamiltonian]
  ext i j
  simp [diagonalEvolution, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]

private theorem shifted_evolution (c h t : ℝ) :
    HamiltonianEvolution ((c : ℂ) • 1 + tiltedCenter h 0) t =
      Complex.exp (-Complex.I*(c : ℂ)*(t : ℂ)) •
        HamiltonianEvolution (tiltedCenter h 0) t := by
  have hc : Commute
      ((-Complex.I*(t : ℂ)) • ((c : ℂ) • (1 : Matrix Bool Bool ℂ)))
      ((-Complex.I*(t : ℂ)) • tiltedCenter h 0) := by
    change _ * _ = _ * _
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, mul_comm]
  unfold HamiltonianEvolution
  rw [smul_add, Matrix.exp_add_of_commute _ _ hc]
  change HamiltonianEvolution ((c : ℂ) • (1 : Matrix Bool Bool ℂ)) t *
    HamiltonianEvolution (tiltedCenter h 0) t = _
  rw [scalar_evolution, Matrix.smul_mul, Matrix.one_mul]
  rfl

private theorem phase_unit (c t : ℝ) :
    star (Complex.exp (-Complex.I*(c : ℂ)*(t : ℂ))) *
      Complex.exp (-Complex.I*(c : ℂ)*(t : ℂ)) = 1 := by
  have hn : ‖Complex.exp (-Complex.I*(c : ℂ)*(t : ℂ))‖=1 := by
    rw [Complex.norm_exp]
    simp
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
  norm_num

/-- Exact single-Bool evolution, including its scalar phase. -/
theorem evolution_shift (a h t : ℝ) :
    HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t =
      Complex.exp (-Complex.I*((a-h : ℝ) : ℂ)*(t : ℂ)) •
        HamiltonianEvolution (tiltedCenter h 0) t := by
  have he : OneSiteHalmosOracle.hamiltonian a h =
      (((a-h : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)) + tiltedCenter h 0 := by
    simp [OneSiteHalmosOracle.hamiltonian, tiltedCenter]
  rw [he]
  exact shifted_evolution (a-h) h t

/-- Positive-sign Heisenberg orbit of the actual one-site matrix, with the
physical minus sign on the sine/Z component and no restriction on time. -/
theorem y_orbit (a h t : ℝ) (hh : 0≤h) :
    (HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t)ᴴ * pauliY *
      HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t =
      (Real.cos (2*h*t) : ℂ) • pauliY - (Real.sin (2*h*t) : ℂ) • PauliZ := by
  rw [evolution_shift]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hp := (mul_comm
      (Complex.exp (-Complex.I*((a-h : ℝ) : ℂ)*(t : ℂ)))
      (star (Complex.exp (-Complex.I*((a-h : ℝ) : ℂ)*(t : ℂ))))).trans
    (phase_unit (a-h) t)
  rw [hp, one_smul, tilted_center_y_orbit]
  have hR : tiltedRadius h 0=h := by
    simp [tiltedRadius, Real.sqrt_sq_eq_abs, abs_of_nonneg hh]
  by_cases hz : h=0
  · subst h
    simp [tiltedYOrbit, tiltedRadius, tiltedQuadrature]
  · have hc : ((Real.sin (2*h*t)/h : ℝ) : ℂ)*(h : ℂ) =
        (Real.sin (2*h*t) : ℂ) := by
      exact_mod_cast div_mul_cancel₀ (Real.sin (2*h*t)) hz
    simp only [Complex.ofReal_div] at hc
    simp only [tiltedYOrbit, hR, tiltedQuadrature, Complex.ofReal_zero,
      zero_smul, zero_sub, smul_neg, smul_smul]
    rw [hc]
    exact (sub_eq_add_neg _ _).symm

/-- The same physical state for both oracles: the actual computational zero ket. -/
noncomputable def rho0 : Matrix Bool Bool ℂ := ketDensity (Qatlib.Foundations.PureStateMath.Ket false)

noncomputable def readout (a h t : ℝ) : ℝ :=
  (Matrix.trace (((HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t)ᴴ *
    pauliY * HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t) * rho0)).re

noncomputable def integral (a h T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, readout a h t

/-- The readout is the real trace of Y against the actual evolved density. -/
theorem readout_schrodinger (a h t : ℝ) :
    readout a h t =
      (Matrix.trace (pauliY *
        (HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t * rho0 *
          (HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t)ᴴ))).re := by
  let V := HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t
  have hc := Matrix.trace_mul_cycle' pauliY (V*rho0) Vᴴ
  have he : Matrix.trace (pauliY*(V*rho0*Vᴴ)) =
      Matrix.trace ((Vᴴ*pauliY*V)*rho0) := by
    simpa only [Matrix.mul_assoc] using hc
  exact congrArg Complex.re he.symm

theorem readout_eq_neg_sin (a h t : ℝ) (hh : 0≤h) :
    readout a h t = -Real.sin (2*h*t) := by
  unfold readout
  rw [y_orbit a h t hh]
  simp [rho0, ketDensity, Qatlib.Foundations.PureStateMath.Ket, Matrix.trace, Matrix.mul_apply,
    pauliY, PauliX, PauliZ, permMatrix, Matrix.diagonal_apply]
  have hx : (2 : ℂ)*(h : ℂ)*(t : ℂ) = ((2*h*t : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hx, Complex.sin_ofReal_re]

theorem integral_sine (a h T : ℝ) (hh : 0≤h) :
    integral a h T = -(∫ t in (0 : ℝ)..T, Real.sin (2*h*t)) := by
  unfold integral
  simp_rw [readout_eq_neg_sin a h _ hh]
  rw [intervalIntegral.integral_neg]

theorem integral_closed (a h T : ℝ) (hh : 0<h) :
    integral a h T = (Real.cos (2*h*T)-1)/(2*h) := by
  rw [integral_sine a h T hh.le,
    intervalIntegral.integral_comp_mul_left (f := Real.sin) (a := (0 : ℝ)) (b := T)
      (c := 2*h) (by positivity), integral_sin]
  simp only [mul_zero, Real.cos_zero, smul_eq_mul, div_eq_mul_inv]
  ring

theorem integral_zero (a T : ℝ) : integral a 0 T=0 := by
  rw [integral_sine a 0 T (by norm_num)]
  simp

/-- A small closed-interval inequality sufficient for the finite pair. -/
theorem one_sub_cos_lower (x : ℝ) (hx0 : 0≤x) (hx1 : x≤1) :
    x^2/4 ≤ 1-Real.cos x := by
  by_cases hz : x=0
  · subst x
    simp
  · have hxp : 0<x := lt_of_le_of_ne hx0 (Ne.symm hz)
    have hyp : 0<x/2 := by positivity
    have hy0 : 0≤x/2 := by positivity
    have hy2 : (x/2)^2≤1 := by nlinarith
    have hy3 : (x/2)^3≤x/2 := by
      calc
        (x/2)^3 = (x/2)*(x/2)^2 := by ring
        _ ≤ (x/2)*1 := mul_le_mul_of_nonneg_left hy2 hy0
        _ = x/2 := mul_one _
    have hs : 3*(x/2)/4 ≤ Real.sin (x/2) := by
      have hl := Real.sin_gt_sub_cube hyp
      linarith
    have hs0 : 0≤Real.sin (x/2) := by linarith
    have hp : 0≤(Real.sin (x/2)-3*(x/2)/4)*
        (Real.sin (x/2)+3*(x/2)/4) :=
      mul_nonneg (sub_nonneg.mpr hs) (by linarith)
    have hc := Real.sin_sq_eq_half_sub (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    nlinarith [sq_nonneg x]

noncomputable def hardField (T eps : ℝ) : ℝ := 8*eps/T^2

theorem hardField_bounds (T eps : ℝ) (hT : 1≤T)
    (heps : 0<eps) (heps1 : eps≤1/16) :
    0<hardField T eps ∧ hardField T eps≤1/2 ∧
      0<2*hardField T eps*T ∧ 2*hardField T eps*T≤1 := by
  have hTp : 0<T := by linarith
  have hTn : T≠0 := ne_of_gt hTp
  have hT2 : 0<T^2 := sq_pos_of_ne_zero hTn
  have hhp : 0<hardField T eps := div_pos (by positivity) hT2
  have hhhalf : hardField T eps≤1/2 := by
    apply (div_le_iff₀ hT2).mpr
    nlinarith
  have he : 2*hardField T eps*T = 16*eps/T := by
    unfold hardField
    field_simp [hTn]
    ring
  refine ⟨hhp, hhhalf, by positivity, ?_⟩
  rw [he]
  exact (div_le_iff₀ hTp).mpr (by linarith)

theorem hardField_admissible (a T eps : ℝ) (ha : 1≤a) (hT : 1≤T)
    (heps : 0<eps) (heps1 : eps≤1/16) :
    0≤hardField T eps ∧ hardField T eps≤a/2 := by
  have hb := hardField_bounds T eps hT heps heps1
  exact ⟨hb.1.le, hb.2.1.trans (by linarith)⟩

/-- The negative answer is separated by at least four requested error radii. -/
theorem hard_integral_le (a T eps : ℝ) (hT : 1≤T)
    (heps : 0<eps) (heps1 : eps≤1/16) :
    integral a (hardField T eps) T ≤ -4*eps := by
  have hb := hardField_bounds T eps hT heps heps1
  have hTn : T≠0 := by linarith
  have hm : hardField T eps*T^2=8*eps := by
    unfold hardField
    exact div_mul_cancel₀ (8*eps) (pow_ne_zero 2 hTn)
  have hquad := one_sub_cos_lower (2*hardField T eps*T) hb.2.2.1.le hb.2.2.2
  have he : (2*hardField T eps*T)^2/4 = 8*eps*hardField T eps := by
    calc
      _ = hardField T eps*(hardField T eps*T^2) := by ring
      _ = _ := by rw [hm]; ring
  rw [he] at hquad
  rw [integral_closed a (hardField T eps) T hb.1]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ)<2) hb.1)).mpr
  nlinarith

theorem separation (a T eps : ℝ) (hT : 1≤T)
    (heps : 0<eps) (heps1 : eps≤1/16) :
    4*eps ≤ integral a 0 T-integral a (hardField T eps) T := by
  rw [integral_zero]
  linarith [hard_integral_le a T eps hT heps heps1]

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosIntegral
