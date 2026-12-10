module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochTangentialFold
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The odd cosine expansion used by the physical source
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The Neumann–Dirichlet frequencies on the first quarter of the physical period. -/
@[expose] public noncomputable def quarterFrequency (n : ℕ) : ℝ := modeKappa (2*n+1)

private theorem quarter_frequency_algebra (n : ℕ) :
    quarterFrequency n/4 = Real.pi/2+(n : ℝ)*Real.pi := by
  unfold quarterFrequency modeKappa
  push_cast
  ring

public theorem quarterFrequency_pos (n : ℕ) : 0 < quarterFrequency n := by
  unfold quarterFrequency modeKappa
  positivity

public theorem quarter_sin (n : ℕ) : Real.sin (quarterFrequency n/4) = (-1 : ℝ)^n := by
  rw [quarter_frequency_algebra,Real.sin_add_nat_mul_pi,Real.sin_pi_div_two,mul_one]

/-- The constant source on the quarter has an exact odd cosine pairing. -/
public theorem quarter_cos_mean (n : ℕ) :
    (∫ x in (0 : ℝ)..1/4, Real.cos (quarterFrequency n*x)) =
      (-1 : ℝ)^n/quarterFrequency n := by
  rw [integral_quarter_cos _ (quarterFrequency_pos n).ne',quarter_sin]

/-- On the quarter period the odd cosine waves are mutually orthogonal
and their squared norms are exactly one eighth. -/
public theorem quarter_cos_ortho (n m : ℕ) :
    (∫ x in (0 : ℝ)..1/4, Real.cos (quarterFrequency n*x)*Real.cos (quarterFrequency m*x)) =
      if n = m then 1/8 else 0 := by
  let K := quarterFrequency n
  let J := quarterFrequency m
  have ha : 0 < K+J := add_pos (quarterFrequency_pos n) (quarterFrequency_pos m)
  have hs : Real.sin ((K+J)/4) = 0 := by
    have he : (K+J)/4 = ((n+m+1 : ℕ) : ℝ)*Real.pi := by
      rw [add_div,show K/4 = _ from quarter_frequency_algebra n,show J/4 = _ from quarter_frequency_algebra m]
      push_cast
      ring
    rw [he,Real.sin_nat_mul_pi]
  by_cases h : n = m
  · subst m
    rw [ite_eq_left rfl]
    have htw : 2*K = K+K := by ring
    have hK : 0 < K := quarterFrequency_pos n
    have hi : IntervalIntegrable (fun x => Real.cos ((K+K)*x)/2) volume 0 (1/4) :=
      (by fun_prop : Continuous (fun x : ℝ => Real.cos ((K+K)*x)/2)).intervalIntegrable _ _
    change (∫ x in (0 : ℝ)..1/4, Real.cos (K*x)*Real.cos (K*x)) = _
    simp_rw [← pow_two,Real.cos_sq,show ∀ x : ℝ, 2*(K*x) = (K+K)*x by intro; ring]
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
      intervalIntegral.integral_div,integral_quarter_cos _ (add_pos hK hK).ne']
    have hz : Real.sin ((K+K)/4) = 0 := by simpa [J] using hs
    norm_num [hz]
  · rw [ite_eq_right h]
    have hd : K-J ≠ 0 := by
      intro H
      have hg : quarterFrequency n = quarterFrequency m := sub_eq_zero.mp H
      unfold quarterFrequency modeKappa at hg
      have hp : (2 : ℝ)*Real.pi ≠ 0 := by positivity
      have hnat := mul_left_cancel₀ hp hg
      exact h (by exact_mod_cast (by push_cast at hnat; linarith : (n : ℝ) = (m : ℝ)))
    have hz : Real.sin ((K-J)/4) = 0 := by
      have he : (K-J)/4 = ((n : ℤ)-(m : ℤ) : ℤ)*Real.pi := by
        rw [sub_div,show K/4 = _ from quarter_frequency_algebra n,show J/4 = _ from quarter_frequency_algebra m]
        push_cast
        ring
      rw [he,Real.sin_int_mul_pi]
    have h₁ : IntervalIntegrable (fun x => Real.cos ((K-J)*x)) volume 0 (1/4) :=
      (by fun_prop : Continuous (fun x : ℝ => Real.cos ((K-J)*x))).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun x => Real.cos ((K+J)*x)) volume 0 (1/4) :=
      (by fun_prop : Continuous (fun x : ℝ => Real.cos ((K+J)*x))).intervalIntegrable _ _
    change (∫ x in (0 : ℝ)..1/4, Real.cos (K*x)*Real.cos (J*x)) = _
    have hcos (x : ℝ) : Real.cos (K*x)*Real.cos (J*x) =
        (Real.cos ((K-J)*x)+Real.cos ((K+J)*x))/2 := by
      rw [sub_mul,add_mul,← Real.two_mul_cos_mul_cos]
      ring
    simp_rw [hcos]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add h₁ h₂,
      integral_quarter_cos _ hd,integral_quarter_cos _ ha.ne',hz,hs]
    norm_num

/-- The odd reciprocal-square sum supplies the exact norm identity for
the constant quarter-cell source without a completeness claim for every field. -/
public theorem quarter_reciprocal_sum : HasSum (fun n : ℕ => (quarterFrequency n)⁻¹^2) (1/32) := by
  let f := fun n : ℕ => (1 : ℝ)/(n : ℝ)^2
  have hf : HasSum f (Real.pi^2/6) := hasSum_zeta_two
  have he : (fun n : ℕ => f (2*n)) = fun n : ℕ => (1/4 : ℝ)*f n := by
    funext n
    unfold f
    push_cast
    rw [mul_pow]
    ring
  have hs : Summable (fun n : ℕ => f (2*n+1)) :=
    hf.summable.comp_injective (by
      intro a b hab
      change 2*a+1 = 2*b+1 at hab
      omega)
  have hE : Summable (fun n : ℕ => f (2*n)) := he.symm ▸ hf.summable.mul_left (1/4)
  have hh := tsum_even_add_odd (f := f) hE hs
  rw [he,hf.summable.tsum_mul_left,hf.tsum_eq] at hh
  have hOdd : HasSum (fun n : ℕ => f (2*n+1)) (Real.pi^2/8) := by
    convert hs.hasSum using 1
    linarith only [hh]
  have hPos : Real.pi ≠ 0 := Real.pi_pos.ne'
  convert hOdd.mul_left ((2*Real.pi)^2)⁻¹ using 1
  · funext n
    unfold quarterFrequency modeKappa f
    rw [inv_pow,mul_pow, mul_inv_rev]
    simp [div_eq_mul_inv, mul_comm]
  · field_simp
    ring

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
