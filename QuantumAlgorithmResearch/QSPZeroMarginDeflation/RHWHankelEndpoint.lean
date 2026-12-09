module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelAngle
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelRealification
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelProjection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem rhw_hankel_condition_dyadic (d u : ℕ) (c : Fin (d+1) → ℝ)
    (hc : ∀ j, |c j|≤(2:ℝ)^u) :
    rhwHankelCondition d c≤8*((d+1:ℕ):ℝ)^3*(2:ℝ)^u := by
  have hn : 1≤((d+1:ℕ):ℝ) := by exact_mod_cast (show 1≤d+1 by omega)
  have hu : 1≤(2:ℝ)^u := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hm : rhwHankelMass d c≤((d+1:ℕ):ℝ)*(2:ℝ)^u := by
    unfold rhwHankelMass
    calc
      _ ≤ ∑ _j : Fin (d+1), (2:ℝ)^u := Finset.sum_le_sum (fun j _ => hc j)
      _ = _ := by simp
  have hs := mul_le_mul_of_nonneg_left hm (by positivity : 0≤4*((d+1:ℕ):ℝ)^2)
  have hn3 : 1≤((d+1:ℕ):ℝ)^3 := one_le_pow₀ hn
  have hunit : 1≤((d+1:ℕ):ℝ)^3*(2:ℝ)^u := by nlinarith only [mul_le_mul hn3 hu zero_le_one (by positivity)]
  unfold rhwHankelCondition
  nlinarith only [hs,hunit]

theorem rhw_hankel_target_budget (d u s : ℕ) (c : Fin (d+1) → ℝ)
    (hc : ∀ j, |c j|≤(2:ℝ)^u) :
    64*((d+1:ℕ):ℝ)^2*(rhwHankelCondition d c)^4*(1/(2:ℝ)^(rhwHankelTarget d u s))≤1/(2:ℝ)^s := by
  have hK := rhw_hankel_condition_dyadic d u c hc
  have hK0 : 0≤rhwHankelCondition d c := (rhw_hankel_denominator_certificate d 0 c).1.trans' zero_le_one
  have hk4 := pow_le_pow_left₀ hK0 hK 4
  norm_num only [mul_pow,←pow_mul] at hk4
  rw [Nat.mul_comm u 4] at hk4
  have hn : ((d+1:ℕ):ℝ)≤(2:ℝ)^((d+1).size) := by exact_mod_cast (Nat.lt_size_self (d+1)).le
  have hn14 := pow_le_pow_left₀ (by positivity : 0≤((d+1:ℕ):ℝ)) hn 14
  rw [←pow_mul,Nat.mul_comm (d+1).size 14] at hn14
  have hstep := mul_le_mul_of_nonneg_left hk4 (by positivity : 0≤64*((d+1:ℕ):ℝ)^2)
  have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn14 (by norm_num : (0:ℝ)≤262144)) (by positivity : 0≤(2:ℝ)^(4*u))
  have hcoef : 64*((d+1:ℕ):ℝ)^2*(rhwHankelCondition d c)^4≤(2:ℝ)^(4*u+14*(d+1).size+20) := by
    have hz : 0≤(2:ℝ)^(14*(d+1).size)*(2:ℝ)^(4*u) := by positivity
    have hp : (2:ℝ)^(4*u+14*(d+1).size+20)=1048576*(2:ℝ)^(14*(d+1).size)*(2:ℝ)^(4*u) := by
      rw [pow_add,pow_add]
      norm_num only [show (2:ℝ)^20=1048576 by norm_num]
      ring
    rw [hp]
    nlinarith only [hstep,hstep2,hz]
  have hden : (2:ℝ)^(rhwHankelTarget d u s)=(2:ℝ)^s*(2:ℝ)^(4*u+14*(d+1).size+20) := by
    unfold rhwHankelTarget
    rw [show s+4*u+14*(d+1).size+20=s+(4*u+14*(d+1).size+20) by omega,pow_add]
  calc
    _ = (64*((d+1:ℕ):ℝ)^2*(rhwHankelCondition d c)^4)/(2:ℝ)^(rhwHankelTarget d u s) := by ring
    _ ≤ (2:ℝ)^(4*u+14*(d+1).size+20)/(2:ℝ)^(rhwHankelTarget d u s) :=
      div_le_div_of_nonneg_right hcoef (by positivity)
    _ = _ := by rw [hden]; field_simp

/-- G563: actual finite projection and the complete defined-angle consumer. -/
theorem rhw_hankel_finite_data_endpoint : ∀ (d u s : ℕ) (c : Fin (d+1) → ℝ) (input : GaussianDyadicArray d),
  (∀ j : Fin (d+1), |c j|≤(2:ℝ)^u) →
  (∀ j : Fin (d+1), ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
    Complex.I*(c j:ℂ)‖≤1/(2:ℝ)^(rhwHankelTarget d u s)) →
  let p := rhwHankelProjection d input
  let c' := rhwHankelDecoded p.output
  p.output.precision=input.precision ∧
  (∀ j : Fin (d+1), c' j=rhwHankelDecoded input j ∧
    (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
  p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
  ∀ k : ℕ, k≤d →
    rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
    0<rhwHankelA d k c' ∧ |rhwHankelAngle d k c'-rhwHankelAngle d k c|≤1/(2:ℝ)^s := by
  intro d u s c input hc herr
  let p := rhwHankelProjection d input
  let c' := rhwHankelDecoded p.output
  have heq (j : Fin (d+1)) : c' j=rhwHankelDecoded input j := by
    dsimp only [c',rhwHankelDecoded]
    rw [(rhw_hankel_projection_value d input j).2]
    rfl
  have hreal (j : Fin (d+1)) : (gaussianScalarDecode p.output.precision (p.output.coefficients[j.val]'j.isLt)).re=0 := by
    change ((p.output.coefficients[j.val]'j.isLt).1:ℝ)/(2:ℝ)^p.output.precision=0
    have hz : (p.output.coefficients[j.val]'j.isLt).1=0 := congrArg Prod.fst (rhw_hankel_projection_value d input j).2
    rw [hz]
    rw [Int.cast_zero]
    exact zero_div ((2:ℝ)^p.output.precision)
  have he (j : Fin (d+1)) : |c j-c' j|≤1/(2:ℝ)^(rhwHankelTarget d u s) := by
    have him := Complex.abs_im_le_norm (gaussianScalarDecode input.precision input.coefficients[j.val]-Complex.I*(c j:ℂ))
    have hval : (gaussianScalarDecode input.precision input.coefficients[j.val]-Complex.I*(c j:ℂ)).im=rhwHankelDecoded input j-c j := by
      simp only [gaussianScalarDecode,rhwHankelDecoded,Complex.sub_im,Complex.mul_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add]
    rw [hval,←heq j,abs_sub_comm] at him
    exact him.trans (herr j)
  refine ⟨rfl,fun j => ⟨heq j,hreal j⟩,rhw_hankel_projection_fee d input,?_⟩
  intro k _hk
  have hs := (rhw_hankel_solve_certificate d k c').2.2.2 (rhwHankelUnit d k)
  have hp := (rhw_hankel_denominator_certificate d k c').2.2.2.1
  have ha := rhw_hankel_angle_stability d k c c' (1/(2:ℝ)^(rhwHankelTarget d u s)) (by positivity) he
  have hbound := ha.trans (rhw_hankel_target_budget d u s c hc)
  refine ⟨hs.1,hp,?_⟩
  simpa only [abs_sub_comm] using hbound

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
