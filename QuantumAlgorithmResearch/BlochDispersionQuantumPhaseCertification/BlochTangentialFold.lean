module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochGauge
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochModalVariational
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Folding the tangential half period
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Weighted average of the two quarter-period components. -/
@[expose] public noncomputable def tangentialAverage (a b : ℝ) : ℝ :=
  (a+(4097/4096)*b)/(8193/4096)

/-- Orthogonal splitting of the two tangential quarter arcs. -/
public theorem tangential_weighted_split (a b : ℝ) :
    a^2+(4097/4096)*b^2 =
      (8193/4096)*(tangentialAverage a b)^2+(4097/8193)*(a-b)^2 := by
  unfold tangentialAverage
  ring

/-- Pulling the upper tangential quarter back by reflection gives the
weighted average and mismatch on a common interval. -/
public theorem tangential_halfMass_fold (u : ℝ → ℝ)
    (hlo : IntervalIntegrable (fun x => (u x)^2) volume 0 (1/4))
    (hhi : IntervalIntegrable (fun x => (u x)^2) volume (1/4) (1/2)) :
    (∫ x in (0 : ℝ)..1/2, tangentialProfile x*(u x)^2) =
      ∫ x in (0 : ℝ)..1/4,
        (8193/4096)*(tangentialAverage (u x) (u (1/2-x)))^2 +
          (4097/8193)*(u x-u (1/2-x))^2 := by
  have hL : EqOn (fun x => (u x)^2) (fun x => tangentialProfile x*(u x)^2) (uIoc 0 (1/4)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] at hx
    have h : x ∈ Ioc (-(1/4 : ℝ)) (1/4) := ⟨by linarith only [hx.1],hx.2⟩
    change u x^2 = tangentialProfile x*u x^2
    rw [tangentialProfile,ite_eq_left h,one_mul]
  have hR : EqOn (fun x => (4097/4096)*(u x)^2)
      (fun x => tangentialProfile x*(u x)^2) (uIoc (1/4) (1/2)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (1/4 : ℝ) ≤ 1/2)] at hx
    have h : x ∉ Ioc (-(1/4 : ℝ)) (1/4) := fun hx' => (not_le_of_gt hx.1) hx'.2
    change (4097/4096)*u x^2 = tangentialProfile x*u x^2
    rw [tangentialProfile,ite_eq_right h]
  have hi : IntervalIntegrable (fun x => (u (1/2-x))^2) volume 0 (1/4) := by
    have h₁ : IntervalIntegrable (fun x => (u (x+1/2))^2) volume (-(1/4 : ℝ)) 0 := by
      simpa only [show (1/4 : ℝ) - 1/2 = -(1/4) by norm_num, sub_self] using hhi.comp_add_right (1/2)
    have h₂ := (IntervalIntegrable.iff_comp_neg (f := fun x => (u (x+1/2))^2)
      (a := (0 : ℝ)) (b := -(1/4 : ℝ)) (by finiteness)).mp h₁.symm
    simpa only [neg_zero,neg_neg,neg_add_eq_sub] using h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (hlo.congr hL) ((hhi.const_mul _).congr hR),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hL.symm),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hR.symm)]
  have hz : (∫ x in (0 : ℝ)..1/4, (u (1/2-x))^2) =
      ∫ x in (1/4 : ℝ)..1/2, (u x)^2 := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun x => (u x)^2)]
    norm_num
  simp_rw [← tangential_weighted_split]
  rw [intervalIntegral.integral_add hlo (hi.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hz]

/-- The mismatch has a Dirichlet trace at the shared quarter endpoint.
The average remains unrestricted there. -/
public theorem tangential_mismatch_seam (u : ℝ → ℝ) :
    u (1/4) - u (1/2 - 1/4) = 0 := by norm_num

/-- Orthogonality also splits the tangential derivative energy, with
opposite signs on the reflected upper arc. -/
public theorem tangential_weighted_gradient_split (a b : ℝ) :
    a^2 + (4097/4096)*b^2 =
      (8193/4096)*(tangentialAverage a (-b))^2 + (4097/8193)*(a+b)^2 := by
  simpa only [neg_sq,sub_neg_eq_add] using tangential_weighted_split a (-b)

/-- The physical gauge source in the folded variables. The average term
contains the centered normal profile, and the mismatch term sees the two
different tangential layers. -/
public theorem tangential_source_split (q a b : ℝ) :
    (((8194/8193 : ℝ)^2*q-4097/2731)*a +
      ((8194/8193 : ℝ)^2*q/(4097/4096)-4097/2731)*b) =
    (2*(8194/8193)*(q-3/2))*tangentialAverage a b +
      ((8194/8193 : ℝ)^2*((4097/4096)-(4096/4097))*q -
        ((4097/4096)-1)*(4097/2731))/(8193/4096)*(a-b) := by
  unfold tangentialAverage
  ring

/-- The positive half-cell of an odd tangential mode. The two quarter
amplitudes enforce continuity of weighted flux at the interface. -/
@[expose] public noncomputable def oddTangentialMode (j : ℕ) (x : ℝ) : ℝ :=
  let A := 2*Real.sqrt (4097/8193)
  if x ≤ 1/4 then A*Real.cos (modeKappa j*x)
  else -(4096/4097)*A*Real.cos (modeKappa j*(1/2-x))

/-- Exact integral of a nonzero-frequency cosine on the first quarter. -/
public theorem integral_quarter_cos (κ : ℝ) (hk : κ ≠ 0) :
    (∫ x in (0 : ℝ)..1/4, Real.cos (κ*x)) = Real.sin (κ/4)/κ := by
  have hd (x : ℝ) : HasDerivAt (fun x => Real.sin (κ*x)/κ) (Real.cos (κ*x)) x := by
    convert (((hasDerivAt_id x).const_mul κ).sin).div_const κ using 1
    · rfl
    · change Real.cos (κ*x) = Real.cos (κ*x)*(κ*1)/κ
      rw [mul_one,mul_div_cancel_right₀ _ hk]
  have hi : IntervalIntegrable (fun x => Real.cos (κ*x)) volume 0 (1/4) :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (κ*x))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    mul_zero,Real.sin_zero,zero_div,sub_zero]
  congr 2
  ring

/-- The gauge-potential pairing against the odd tangential mode is exactly
the forcing used in the actual normal weak equation. -/
public theorem oddTangentialMode_source {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (hj : 0 < j) (y : ℝ) :
    2 * (∫ x in (0 : ℝ)..1/2,
      oddTangentialMode j x*(materialGaugePotential label y x-4097/2731)) =
        modeSource (modeAlpha j) (modeBeta j) (normalProfile label) y := by
  let K := modeKappa j
  let A : ℝ := 2*Real.sqrt (4097/8193)
  let q := normalProfile label y
  let z₀ := (8194/8193 : ℝ)^2*q-4097/2731
  let z₁ := (8194/8193 : ℝ)^2*(4096/4097)*q-4097/2731
  let u := fun x => oddTangentialMode j x*(materialGaugePotential label y x-4097/2731)
  let f := fun x => (A*z₀)*Real.cos (K*x)
  let g := fun x => (-(4096/4097)*A*z₁)*Real.cos (K*(1/2-x))
  have hk : K ≠ 0 := ne_of_gt ((show 0 < 6*(j : ℝ) by positivity).trans_le (kappa_lower j))
  have hL : EqOn f u (uIoc 0 (1/4)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] at hx
    have hp : x ∈ Ioc (-(1/4 : ℝ)) (1/4) := ⟨by linarith only [hx.1],hx.2⟩
    unfold f u oddTangentialMode materialGaugePotential z₀
    rw [ite_eq_left hx.2,tangentialProfile,ite_eq_left hp,inv_one,mul_one]
    dsimp [A,K,q]
    ring
  have hR : EqOn g u (uIoc (1/4) (1/2)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (1/4 : ℝ) ≤ 1/2)] at hx
    have hp : x ∉ Ioc (-(1/4 : ℝ)) (1/4) := fun h => (not_le_of_gt hx.1) h.2
    unfold g u oddTangentialMode materialGaugePotential z₁
    rw [ite_eq_right (not_le_of_gt hx.1),tangentialProfile,ite_eq_right hp]
    norm_num [A,K,q]
    ring
  have hIf : IntervalIntegrable f volume 0 (1/4) := (by unfold f; fun_prop : Continuous f).intervalIntegrable _ _
  have hIg : IntervalIntegrable g volume (1/4) (1/2) := (by unfold g; fun_prop : Continuous g).intervalIntegrable _ _
  change 2*(∫ x in (0 : ℝ)..1/2,u x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hIf.congr hL) (hIg.congr hR),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hL.symm),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hR.symm)]
  unfold f g
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (f := fun x => Real.cos (K*x))]
  norm_num only [sub_self,show (1/2 : ℝ)-1/4 = 1/4 by norm_num]
  rw [integral_quarter_cos K hk]
  unfold modeSource modeAlpha modeBeta modeFactor A z₀ z₁ q
  change _ = (8/8193 : ℝ)*(2*Real.sqrt (4097/8193)*Real.sin (K/4))/K*normalProfile label y -
    (6/8193 : ℝ)*(2*Real.sqrt (4097/8193)*Real.sin (K/4))/K
  ring

/-- The normalized constant tangential mode pairs with the centered
normal profile at the same normalization used in the zero-mode work. -/
public theorem zeroTangentialMode_source {M : ℕ} (label : Option (Fin M)) (y : ℝ) :
    (∫ x, (materialGaugePotential label y x-4097/2731)/Real.sqrt (8193/8192) ∂cellMeasure) =
      (8194/8193 : ℝ)/Real.sqrt (8193/8192)*(normalProfile label y-3/2) := by
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmass : cellMeasure.real univ = 1 := by
    rw [Measure.real,cellMeasure,Measure.restrict_apply_univ,Real.volume_Ioc]
    norm_num
  let c := (8194/8193 : ℝ)^2*normalProfile label y
  have he : (fun x => materialGaugePotential label y x) =
      fun x => c * (tangentialProfile x)⁻¹ := by
    funext x
    unfold materialGaugePotential c
    ring
  have hi : Integrable (materialGaugePotential label y) cellMeasure := by
    rw [show materialGaugePotential label y = fun x => c*(tangentialProfile x)⁻¹ from he]
    exact tangentialInverse_integrable.const_mul c
  rw [integral_div,integral_sub hi (integrable_const _),
    he,integral_const_mul,tangentialProfile_inverse_integral,integral_const,hmass,one_smul]
  unfold c
  ring

/-- Both quarter solutions vanish at the interface for an odd positive
mode, and their physical fluxes agree there. -/
public theorem oddTangentialMode_interface {j : ℕ} (hj : Odd j) :
    Real.cos (modeKappa j/4) = 0 ∧
      (4097/4096 : ℝ)*(-(4096/4097)*modeKappa j*Real.sin (modeKappa j/4)) =
        -(modeKappa j)*Real.sin (modeKappa j/4) := by
  constructor
  · obtain ⟨n,rfl⟩ := hj
    have h : modeKappa (2*n+1)/4 = Real.pi/2+(n : ℝ)*Real.pi := by
      unfold modeKappa
      push_cast
      ring
    rw [h,Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]
  · ring

/-- The actual centered gauge source is uniformly bounded over the entire
material family, independently of the number and placement of addresses. -/
public theorem materialGaugeSource_bound {M : ℕ} (label : Option (Fin M)) (y x : ℝ) :
    |materialGaugePotential label y x-4097/2731| ≤ 1 := by
  unfold materialGaugePotential tangentialProfile
  split <;> rcases normalProfile_binary label y with h | h <;> norm_num [h,abs_le]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
