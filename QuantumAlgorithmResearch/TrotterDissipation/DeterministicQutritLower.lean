module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritScalar
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritBasic
public import Qatlib.Concepts.MbqcFlow.FlowDecision.QuadraticTraceDistance
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
open Matrix

open scoped ComplexOrder

private def pairVector (j : Fin 2) (u v : ℂ) : Qatlib.Foundations.PureStateMath.QState (Fin 3) :=
  if j = 0 then ![u, v, 0] else ![u, 0, v]

private def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

private def quadratic (X : Operator 3) (z : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : ℝ :=
  (star z ⬝ᵥ (X *ᵥ z)).re

private theorem pair_quadratic (j : Fin 2) (u v : ℂ) (X : Operator 3) :
    quadratic X (pairVector j u v) =
      (star u * (X 0 0 * u + X 0 j.succ * v) +
        star v * (X j.succ 0 * u + X j.succ j.succ * v)).re := by
  fin_cases j <;>
    simp [quadratic, pairVector, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]

private theorem outer_pair (j : Fin 2) (u v : ℂ) :
    outerProduct (pairVector j u v) =
      (u * star u) • matrixUnit 0 0 +
      (v * star v) • matrixUnit j.succ j.succ +
      (u * star v) • matrixUnit 0 j.succ +
      (v * star u) • matrixUnit j.succ 0 := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    simp [pairVector, outerProduct_apply, matrixUnit, Matrix.single,
      Matrix.add_apply, smul_eq_mul]

private theorem phase_sum (T : Operator 3 →ₗ[ℂ] Operator 3)
    (j : Fin 2) (u v r : ℝ) :
    (∑ o : Fin 4, quadratic
      (T (outerProduct (pairVector j (u : ℂ) (phase o * (v : ℂ)))))
      (pairVector j (r : ℂ) (phase o))) =
      4 * (r^2*u^2*(T (matrixUnit 0 0) 0 0).re +
        r^2*v^2*(T (matrixUnit j.succ j.succ) 0 0).re +
        u^2*(T (matrixUnit 0 0) j.succ j.succ).re +
        v^2*(T (matrixUnit j.succ j.succ) j.succ j.succ).re +
        r*u*v*((T (matrixUnit 0 j.succ) 0 j.succ).re +
          (T (matrixUnit j.succ 0) j.succ 0).re)) := by
  simp only [pair_quadratic, outer_pair, map_add, map_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp [phase, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
  ring

private theorem psd_offdiag_re_sq_le (X : Operator 2) (hX : X.PosSemidef) :
    (X 0 1).re ^ 2 ≤ (X 0 0).re * (X 1 1).re := by
  have hr : (X 1 0).re = (X 0 1).re := by
    have hh := congrArg Complex.re (hX.isHermitian.apply 0 1)
    simpa using hh
  have hq : ∀ t : ℝ, 0 ≤ (X 0 0).re * (t*t) +
      (2*(X 0 1).re)*t + (X 1 1).re := by
    intro t
    have hh := hX.re_dotProduct_nonneg ![(t : ℂ), 1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re, hr] at hh
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

private theorem matrixUnit_diag (j : Fin 3) :
    matrixUnit j j = outerProduct (Qatlib.Foundations.PureStateMath.Ket j) := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [matrixUnit, Matrix.single, outerProduct_apply, ket_apply]

private theorem channel_diagonal_nonneg (Φ : QuantumChannel 3 3) (i j : Fin 3) :
    0 ≤ (Φ.map (matrixUnit j j) i i).re := by
  rw [matrixUnit_diag]
  have hh := Φ.preservesDensity (isDensityOperator_outerProduct (normalized_ket j))
  exact (RCLike.nonneg_iff.mp (hh.1.diag_nonneg (i := i))).1

private theorem channel_diagonal_sum (Φ : QuantumChannel 3 3) (j : Fin 3) :
    (Φ.map (matrixUnit j j) 0 0).re +
      (Φ.map (matrixUnit j j) 1 1).re +
      (Φ.map (matrixUnit j j) 2 2).re = 1 := by
  have hh := congrArg Complex.re (Φ.tracePreserving (matrixUnit j j))
  have ht : Matrix.trace (matrixUnit j j) = (1 : ℂ) := by
    fin_cases j <;> norm_num [matrixUnit, Matrix.single, Matrix.trace, Fin.sum_univ_succ]
  rw [ht] at hh
  simpa [Matrix.trace, Fin.sum_univ_succ, add_assoc] using hh

private theorem choi_cross_re (Φ : QuantumChannel 3 3) (j : Fin 2) :
    (Φ.map (matrixUnit j.succ 0) j.succ 0).re =
      (Φ.map (matrixUnit 0 j.succ) 0 j.succ).re := by
  have hh := (choi_posSemidef_of_completelyPositive Φ.completelyPositive).isHermitian
  have he := congrArg Complex.re (hh.apply (0,0) (j.succ,j.succ))
  simpa [ChoiMatrix] using he

private theorem choi_cross_bound (Φ : QuantumChannel 3 3) (j : Fin 2) :
    (Φ.map (matrixUnit 0 j.succ) 0 j.succ).re ≤
      Real.sqrt (Φ.map (matrixUnit 0 0) 0 0).re := by
  let f : Fin 2 → Fin 3 × Fin 3 := ![(0,0),(j.succ,j.succ)]
  have hp := (choi_posSemidef_of_completelyPositive Φ.completelyPositive).submatrix f
  have hs := psd_offdiag_re_sq_le _ hp
  simp only [Matrix.submatrix_apply, f, Matrix.cons_val_zero,
    Matrix.cons_val_one, ChoiMatrix] at hs
  have hA := channel_diagonal_nonneg Φ 0 0
  have hB := channel_diagonal_nonneg Φ j.succ j.succ
  have hB1 : (Φ.map (matrixUnit j.succ j.succ) j.succ j.succ).re ≤ 1 := by
    have ht := channel_diagonal_sum Φ j.succ
    have h0 := channel_diagonal_nonneg Φ 0 j.succ
    have h1 := channel_diagonal_nonneg Φ 1 j.succ
    have h2 := channel_diagonal_nonneg Φ 2 j.succ
    fin_cases j <;> norm_num at * <;> linarith
  have hm := mul_le_mul_of_nonneg_left hB1 hA
  have hq := Real.sq_sqrt hA
  have hq0 := Real.sqrt_nonneg (Φ.map (matrixUnit 0 0) 0 0).re
  nlinarith

private theorem pair_mass (j : Fin 2) (u v : ℂ) :
    (∑ i : Fin 3, ‖pairVector j u v i‖^2) = ‖u‖^2 + ‖v‖^2 := by
  fin_cases j <;> simp [pairVector, Fin.sum_univ_succ]

private theorem phase_norm (o : Fin 4) : ‖phase o‖ = 1 := by
  fin_cases o <;> norm_num [phase]

private theorem phase_input_normalized (j : Fin 2) (o : Fin 4) (u v : ℝ)
    (huv : u^2+v^2=1) :
    Qatlib.Foundations.PureStateMath.Normalized (pairVector j (u : ℂ) (phase o*(v : ℂ))) := by
  change (∑ i : Fin 3, ‖pairVector j (u : ℂ) (phase o*(v : ℂ)) i‖^2) = 1
  rw [pair_mass]
  simpa only [norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    using huv

private theorem phase_test_mass (j : Fin 2) (o : Fin 4) (r : ℝ) :
    (∑ i : Fin 3, ‖pairVector j (r : ℂ) (phase o) i‖^2) = r^2+1 := by
  rw [pair_mass, phase_norm]
  simp [Complex.norm_real, Real.norm_eq_abs]

private theorem phase_output_upper (Φ : QuantumChannel 3 3) (u v r : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑ j : Fin 2, ∑ o : Fin 4, quadratic
      (Φ.map (outerProduct (pairVector j (u : ℂ) (phase o*(v : ℂ)))))
      (pairVector j (r : ℂ) (phase o))) ≤
      8*(r^2*u^2*(Φ.map (matrixUnit 0 0) 0 0).re + v^2 +
        u^2*(1-(Φ.map (matrixUnit 0 0) 0 0).re)/2 +
        2*r*u*v*Real.sqrt (Φ.map (matrixUnit 0 0) 0 0).re) := by
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hp (j : Fin 2) :
      r^2*(Φ.map (matrixUnit j.succ j.succ) 0 0).re +
        (Φ.map (matrixUnit j.succ j.succ) j.succ j.succ).re ≤ 1 := by
    have hb := channel_diagonal_nonneg Φ 0 j.succ
    have hm := mul_le_mul_of_nonneg_right hr2 hb
    have ht := channel_diagonal_sum Φ j.succ
    have h1 := channel_diagonal_nonneg Φ 1 j.succ
    have h2 := channel_diagonal_nonneg Φ 2 j.succ
    fin_cases j <;> norm_num at * <;> linarith
  have hp0 := mul_le_mul_of_nonneg_left (hp 0) (sq_nonneg v)
  have hp1 := mul_le_mul_of_nonneg_left (hp 1) (sq_nonneg v)
  have hc0 := mul_le_mul_of_nonneg_left (choi_cross_bound Φ 0)
    (show 0 ≤ 2*r*u*v by positivity)
  have hc1 := mul_le_mul_of_nonneg_left (choi_cross_bound Φ 1)
    (show 0 ≤ 2*r*u*v by positivity)
  have ht := channel_diagonal_sum Φ 0
  rw [Fin.sum_univ_two, phase_sum, phase_sum, choi_cross_re, choi_cross_re]
  norm_num at hp0 hp1 hc0 hc1 ⊢
  nlinarith

private theorem quadratic_real_smul (s : ℝ) (X : Operator 3) (z : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    quadratic ((s : ℂ) • X) z = s*quadratic X z := by
  simp [quadratic, Matrix.smul_mulVec, dotProduct_smul, Complex.mul_re]

private theorem phase_pure_quadratic (j : Fin 2) (o : Fin 4) (u v r : ℝ) :
    quadratic (outerProduct (pairVector j (u : ℂ) (phase o*(v : ℂ))))
      (pairVector j (r : ℂ) (phase o)) = (r*u+v)^2 := by
  rw [pair_quadratic]
  fin_cases j <;> fin_cases o <;>
    simp [pairVector, phase, outerProduct_apply, Complex.mul_re, Complex.mul_im]
  all_goals ring

private theorem target_action_pair (j : Fin 2) (o : Fin 4) (u v : ℝ) :
    targetMatrix *ᵥ pairVector j (u : ℂ) (phase o*(v : ℂ)) =
      pairVector j (u : ℂ) (phase o*((Real.sqrt 2*v : ℝ) : ℂ)) := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [pairVector, targetMatrix, Matrix.mulVec_diagonal]
  all_goals ring

private theorem target_mass_pair (j : Fin 2) (o : Fin 4) (u v : ℝ) :
    targetMass (pairVector j (u : ℂ) (phase o*(v : ℂ))) = u^2+2*v^2 := by
  unfold targetMass
  rw [target_action_pair, pair_mass]
  simp only [norm_mul, phase_norm, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem target_quadratic_pair (j : Fin 2) (o : Fin 4) (u v r : ℝ) :
    quadratic (targetDensity (pairVector j (u : ℂ) (phase o*(v : ℂ))))
      (pairVector j (r : ℂ) (phase o)) = (r*u+Real.sqrt 2*v)^2/(u^2+2*v^2) := by
  unfold targetDensity
  rw [← Complex.ofReal_inv, quadratic_real_smul, target_mass_pair, target_action_pair, phase_pure_quadratic]
  ring

private theorem testRatio_sq (hc : AlgebraicCertificate) :
    testRatio^2 = testRatioSquared := Real.sq_sqrt hc.ratio_pos.le

private theorem certificate_center (hc : AlgebraicCertificate) :
    sourceMass*((1/2 : ℝ)-testRatio^2)*keepAmplitude =
      testRatio*Real.sqrt sourceMass*Real.sqrt (1-sourceMass) := by
  have hx := Real.sq_sqrt hc.source_pos.le
  have hy := Real.sq_sqrt (sub_nonneg.mpr hc.source_lt_one.le)
  have hr := testRatio_sq hc
  have hh : 0 ≤ (1/2 : ℝ)-testRatio^2 := by rw [hr]; linarith [hc.ratio_lt_half]
  have he : (keepAmplitude*((1/2 : ℝ)-testRatio^2)*Real.sqrt sourceMass)^2 =
      (testRatio*Real.sqrt (1-sourceMass))^2 := by
    simpa only [mul_pow, hx, hy, keepAmplitude_sq, hr] using hc.center_square
  have hleft : 0 ≤ keepAmplitude*((1/2 : ℝ)-testRatio^2)*Real.sqrt sourceMass :=
    mul_nonneg (mul_nonneg keepAmplitude_bounds.1 hh) (Real.sqrt_nonneg _)
  have hright : 0 ≤ testRatio*Real.sqrt (1-sourceMass) := by
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have heq := (sq_eq_sq₀ hleft hright).mp he
  calc sourceMass*((1/2 : ℝ)-testRatio^2)*keepAmplitude
      = (keepAmplitude*((1/2 : ℝ)-testRatio^2)*Real.sqrt sourceMass)*Real.sqrt sourceMass := by
          calc _ = keepAmplitude*((1/2 : ℝ)-testRatio^2)*(Real.sqrt sourceMass)^2 := by
                 rw [hx]
                 ring
               _ = _ := by ring
    _ = (testRatio*Real.sqrt (1-sourceMass))*Real.sqrt sourceMass := by rw [heq]
    _ = _ := by ring

private theorem certificate_eigen (hc : AlgebraicCertificate) :
    testRatio*(sharpError+witnessDiagonal) =
      (Real.sqrt 2/(2-sourceMass)-keepAmplitude)*
        Real.sqrt sourceMass*Real.sqrt (1-sourceMass) := by
  have hx := Real.sq_sqrt hc.source_pos.le
  have hy := Real.sq_sqrt (sub_nonneg.mpr hc.source_lt_one.le)
  have hr := testRatio_sq hc
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hd : 0 < 2-sourceMass := by linarith [hc.source_lt_one]
  have htwo : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he : (Real.sqrt 2*(2-sourceMass)*testRatio*(witnessDiagonal+sharpError))^2 =
      ((2-algebraicParameter*(2-sourceMass))*Real.sqrt sourceMass*
        Real.sqrt (1-sourceMass))^2 := by
    simpa only [mul_pow, hs, hx, hy, hr] using hc.eigen_square
  have hleft : 0 ≤ Real.sqrt 2*(2-sourceMass)*testRatio*(witnessDiagonal+sharpError) := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg htwo.le hd.le) (Real.sqrt_nonneg _)
    · linarith [hc.witness_sum_pos]
  have hright : 0 ≤ (2-algebraicParameter*(2-sourceMass))*Real.sqrt sourceMass*
      Real.sqrt (1-sourceMass) :=
    mul_nonneg (mul_nonneg hc.same_phase_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have heq := (sq_eq_sq₀ hleft hright).mp he
  have hf : (2-algebraicParameter*(2-sourceMass))/(Real.sqrt 2*(2-sourceMass)) =
      Real.sqrt 2/(2-sourceMass)-keepAmplitude := by
    rw [← sqrt_two_mul_keepAmplitude]
    field_simp
    nlinarith [hs]
  calc testRatio*(sharpError+witnessDiagonal)
      = ((2-algebraicParameter*(2-sourceMass))*Real.sqrt sourceMass*
          Real.sqrt (1-sourceMass))/(Real.sqrt 2*(2-sourceMass)) := by
        apply (eq_div_iff (mul_ne_zero htwo.ne' hd.ne')).mpr
        nlinarith only [heq]
    _ = ((2-algebraicParameter*(2-sourceMass))/(Real.sqrt 2*(2-sourceMass)))*
        Real.sqrt sourceMass*Real.sqrt (1-sourceMass) := by ring
    _ = _ := by rw [hf]

private def envelope (q : ℝ) : ℝ :=
  testRatio^2*sourceMass*q^2+(1-sourceMass)+sourceMass*(1-q^2)/2+
    2*testRatio*Real.sqrt sourceMass*Real.sqrt (1-sourceMass)*q

private def targetProjection : ℝ :=
  (testRatio*Real.sqrt sourceMass+Real.sqrt 2*Real.sqrt (1-sourceMass))^2/(2-sourceMass)

private theorem certificate_envelope (hc : AlgebraicCertificate) (q : ℝ) :
    envelope q ≤ envelope keepAmplitude := by
  have hh : 0 ≤ (1/2 : ℝ)-testRatio^2 := by
    rw [testRatio_sq hc]
    linarith [hc.ratio_lt_half]
  have hc' : 2*testRatio*Real.sqrt sourceMass*Real.sqrt (1-sourceMass) =
      2*sourceMass*((1/2 : ℝ)-testRatio^2)*keepAmplitude := by
    nlinarith only [certificate_center hc]
  have hid : envelope keepAmplitude-envelope q =
      sourceMass*((1/2 : ℝ)-testRatio^2)*(q-keepAmplitude)^2 := by
    unfold envelope
    rw [hc']
    ring
  have hn := mul_nonneg (mul_nonneg hc.source_pos.le hh) (sq_nonneg (q-keepAmplitude))
  rw [← hid] at hn
  linarith

private theorem certificate_projection (hc : AlgebraicCertificate) :
    targetProjection-envelope keepAmplitude = sharpError*(1+testRatio^2) := by
  have hx := Real.sq_sqrt hc.source_pos.le
  have hy := Real.sq_sqrt (sub_nonneg.mpr hc.source_lt_one.le)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hd : 2-sourceMass ≠ 0 := by linarith [hc.source_lt_one]
  have hid : targetProjection-envelope keepAmplitude =
      -testRatio^2*witnessDiagonal+witnessDiagonal+jumpProbability*sourceMass/2+
        2*testRatio*((Real.sqrt 2/(2-sourceMass)-keepAmplitude)*
          Real.sqrt sourceMass*Real.sqrt (1-sourceMass)) := by
    unfold targetProjection envelope witnessDiagonal jumpProbability
    rw [← keepAmplitude_sq]
    field_simp [hd]
    ring_nf
    rw [hx, hy, hs]
    ring
  have ht : testRatio^2*(sharpError+witnessDiagonal) =
      sharpError-witnessDiagonal-jumpProbability*sourceMass/2 := by
    rw [testRatio_sq hc, testRatioSquared,
      div_mul_cancel₀ _ hc.witness_sum_pos.ne']
    rw [jumpProbability, keepAmplitude_sq]
  rw [hid, ← certificate_eigen hc]
  nlinarith only [ht]

private theorem phase_error_inequality (Φ : QuantumChannel 3 3) (δ : ℝ)
    (hbound : ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError Φ ψ ≤ δ)
    (j : Fin 2) (o : Fin 4) (u v r : ℝ) (huv : u^2+v^2=1) :
    (r*u+Real.sqrt 2*v)^2/(u^2+2*v^2)-
      quadratic (Φ.map (outerProduct (pairVector j (u : ℂ) (phase o*(v : ℂ)))))
        (pairVector j (r : ℂ) (phase o)) ≤ (r^2+1)*δ := by
  let ψ := pairVector j (u : ℂ) (phase o*(v : ℂ))
  let z := pairVector j (r : ℂ) (phase o)
  have hψ := phase_input_normalized j o u v huv
  have he := abs_quadratic_re_le_mass_half_traceNorm
    (Φ.map (outerProduct ψ)-targetDensity ψ) (error_matrix_trace_zero Φ ψ hψ) z
  have hsub : quadratic (Φ.map (outerProduct ψ)-targetDensity ψ) z =
      quadratic (Φ.map (outerProduct ψ)) z-quadratic (targetDensity ψ) z := by
    simp [quadratic, Matrix.sub_mulVec, dotProduct_sub]
  change |quadratic (Φ.map (outerProduct ψ)-targetDensity ψ) z| ≤
    (∑ i : Fin 3, ‖z i‖^2)*approximationError Φ ψ at he
  rw [hsub] at he
  change |quadratic (Φ.map (outerProduct ψ)) z-quadratic (targetDensity ψ) z| ≤
    (∑ i : Fin 3, ‖pairVector j (r : ℂ) (phase o) i‖^2)*approximationError Φ ψ at he
  rw [phase_test_mass] at he
  have hb := mul_le_mul_of_nonneg_left (hbound ψ hψ) (show 0 ≤ r^2+1 by positivity)
  have hl := (abs_le.mp he).1
  have ht := target_quadratic_pair j o u v r
  change quadratic (targetDensity ψ) z = _ at ht
  dsimp only [ψ, z] at hl hb ht
  linarith

theorem deterministic_error_lower_bound_of_certificate (hc : AlgebraicCertificate) :
    LowerBoundSpecification := by
  intro Φ δ hbound
  let u := Real.sqrt sourceMass
  let v := Real.sqrt (1-sourceMass)
  let r := testRatio
  let A := (Φ.map (matrixUnit 0 0) 0 0).re
  have hx : u^2=sourceMass := Real.sq_sqrt hc.source_pos.le
  have hy : v^2=1-sourceMass := Real.sq_sqrt (sub_nonneg.mpr hc.source_lt_one.le)
  have huv : u^2+v^2=1 := by rw [hx, hy]; ring
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    have hh : r^2 < (1/2 : ℝ) := by
      change testRatio^2 < _
      rw [testRatio_sq hc]
      exact hc.ratio_lt_half
    nlinarith
  have hper := phase_error_inequality Φ δ hbound
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
    (fun j _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (fun o _ => hper j o u v r huv))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hupper := phase_output_upper Φ u v r (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hr0 hr1
  have hA : 0 ≤ A := channel_diagonal_nonneg Φ 0 0
  have hupper' : (∑ j : Fin 2, ∑ o : Fin 4, quadratic
      (Φ.map (outerProduct (pairVector j (u : ℂ) (phase o*(v : ℂ)))))
      (pairVector j (r : ℂ) (phase o))) ≤ 8*envelope (Real.sqrt A) := by
    simpa only [envelope, Real.sq_sqrt hA, hx, hy, u, v, r, A] using hupper
  have henv := certificate_envelope hc (Real.sqrt A)
  have hproj := certificate_projection hc
  have htarget : (r*u+Real.sqrt 2*v)^2/(u^2+2*v^2) = targetProjection := by
    rw [hx, hy]
    change _ = (r*u+Real.sqrt 2*v)^2/(2-sourceMass)
    congr 1
    ring
  rw [htarget] at hsum
  change targetProjection-envelope keepAmplitude = sharpError*(1+r^2) at hproj
  have hp : 0 < 1+r^2 := by positivity
  norm_num at hsum
  rw [Fin.sum_univ_two] at hupper'
  have hscaled : sharpError*(1+r^2) ≤ δ*(1+r^2) := by
    nlinarith only [hsum, hupper', henv, hproj]
  exact (mul_le_mul_iff_left₀ hp).mp (by simpa only [mul_comm] using hscaled)

theorem deterministic_error_lower_bound : LowerBoundSpecification :=
  deterministic_error_lower_bound_of_certificate algebraic_certificate


end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
