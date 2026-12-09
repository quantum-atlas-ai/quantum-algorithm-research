import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellFactor
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellColumn
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPositiveGuard
import Mathlib.Tactic.LinearCombination
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! original-label normalization bridge. The final consumers
use the actual physicalProbability and actual atCell target. No correct
probability, cosine gap, sine sign, or normalization identity is an input.
This is the equal-fine-axis square stage with one transverse frequency.
The third row is the positive-root gauge sqrt(s1)*(z-1); it does not supply
the signed beta required by the harmonic extension K. -/

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurNormalizedRows

set_option autoImplicit false

private theorem scalar_normalization (a b c : ℝ) (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let S := 2*a+b*c^2
    let p := 2*a/S
    0 < S ∧
      Real.sqrt p/Real.sqrt 2=Real.sqrt a/Real.sqrt S ∧
      Real.sqrt (1-p)=Real.sqrt b*c/Real.sqrt S := by
  let S := 2*a+b*c^2
  let p := 2*a/S
  have hS : 0 < S := by dsimp only [S]; positivity
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    apply (div_le_one hS).mpr
    dsimp only [S]
    nlinarith only [mul_nonneg hb (sq_nonneg c)]
  have hcomp : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have he : Real.sqrt p/Real.sqrt 2=Real.sqrt a/Real.sqrt S := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,div_pow,Real.sq_sqrt hp0,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sq_sqrt ha.le,
      Real.sq_sqrt hS.le]
    dsimp only [p]
    field_simp [hS.ne']
  have hd : Real.sqrt (1-p)=Real.sqrt b*c/Real.sqrt S := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [div_pow,mul_pow,Real.sq_sqrt hcomp,Real.sq_sqrt hb,Real.sq_sqrt hS.le]
    dsimp only [p]
    field_simp [hS.ne']
    dsimp only [S]
    ring
  exact ⟨hS,he,hd⟩

private theorem phase_difference (theta : ℝ) :
    let w := Complex.exp ((theta : ℂ)*Complex.I)
    w^2-1=((2*Real.sin theta : ℝ) : ℂ)*(Complex.I*w) := by
  have htr : (Real.cos theta : ℂ)^2+(Real.sin theta : ℂ)^2=1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq theta
  dsimp only
  simp only [Complex.exp_ofReal_mul_I]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination htr-(Real.sin theta : ℂ)^2*Complex.I_sq

/-- Positive-root probability amplitudes are exactly the original three Schur
row amplitudes divided by sqrt(sref), at the actual original legal labels.
The zero longitudinal frequency and zero beta require no exceptional branch. -/
theorem actual_normalized_rows (n : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let u := q1PeriodicCos (2^n) k
    let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
    let tau := 6*(1-v)/(2+v)
    let s0 := tau*(1+tau/12)/(1+tau/3)
    let s1 := (1-tau/6)^2/(2*(1+tau/3))
    let S := 2*s0+s1*2*(1-u)
    let p := ShiftedSchurPhysicalColumnError.physicalProbability n k l e
    let w := Complex.exp (((Real.pi/(2 : ℝ)^n*(k.val : ℝ) : ℝ) : ℂ)*Complex.I)
    0 < S ∧
      Real.sqrt p/Real.sqrt 2=Real.sqrt s0/Real.sqrt S ∧
      (Real.sqrt (1-p) : ℂ)*(Complex.I*w)=
        (Real.sqrt s1 : ℂ)*(w^2-1)/(Real.sqrt S : ℂ) := by
  let u := q1PeriodicCos (2^n) k
  let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
  let tau := 6*(1-v)/(2+v)
  let s0 := tau*(1+tau/12)/(1+tau/3)
  let s1 := (1-tau/6)^2/(2*(1+tau/3))
  let S := 2*s0+s1*2*(1-u)
  let p := ShiftedSchurPhysicalColumnError.physicalProbability n k l e
  let theta := Real.pi/(2 : ℝ)^n*(k.val : ℝ)
  let w := Complex.exp ((theta : ℂ)*Complex.I)
  change 0 < S ∧ Real.sqrt p/Real.sqrt 2=Real.sqrt s0/Real.sqrt S ∧
    (Real.sqrt (1-p) : ℂ)*(Complex.I*w)=
      (Real.sqrt s1 : ℂ)*(w^2-1)/(Real.sqrt S : ℂ)
  have hu : -1 ≤ u ∧ u ≤ 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hv : -1 ≤ v ∧ v ≤ 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hgap := q1_frequency_periodic_one_sub_cos_lower
    (2*(2^n)) (q1AliasIndex (2^n) e l) hne
  have hvlt : v < 1 := by
    have hgpos : (0 : ℝ) < 8/(((2*(2^n) : ℕ) : ℝ)^2) := by positivity
    change _ ≤ 1-v at hgap
    linarith only [hgap,hgpos]
  have htden : 0 < 2+v := by linarith only [hv.1]
  have htau : 0 < tau := by
    dsimp only [tau]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hvlt)) htden
  have h0 : 0 < s0 := by dsimp only [s0]; positivity
  have h1 : 0 ≤ s1 := by dsimp only [s1]; positivity
  have hu1 : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have hS : 0 < S := by dsimp only [S]; positivity
  let U := 3*(1-v)*(5+v)
  let V := (1+2*v)^2*(1-u)
  let den := q1ShiftedSchurCommonDen 1 v
  have hden : 0 < den := q1_shifted_schur_common_den_pos 1 v (by norm_num) hv
  have hU : 0 < U := by
    have hv5 : 0 < 5+v := by linarith only [hv.1]
    have hv1 : 0 < 1-v := sub_pos.mpr hvlt
    dsimp only [U]
    positivity
  have hV : 0 ≤ V := mul_nonneg (sq_nonneg _) hu1
  have htotal : 0 < 2*U+V := by linarith only [hU,hV]
  have he0 : s0=U/den := by
    simpa only [s0,tau,U,den,q1ShiftedSchurScaledTau,
      q1ShiftedSchurEndpointNumerator,mul_one,one_mul] using
      q1_shifted_schur_endpoint_squared_weight 1 v (by norm_num) hv
  have he1 : s1*2*(1-u)=V/den := by
    simpa only [s1,tau,V,den,q1ShiftedSchurScaledTau,
      q1ShiftedSchurDifferenceNumerator,mul_one,one_mul,div_one] using
      q1_shifted_schur_difference_squared_weight 1 u v (by norm_num) hv
  have hsum : S=(2*U+V)/den := by
    dsimp only [S]
    rw [he0,he1]
    ring
  have hp : p=2*s0/S := by
    change 2*U/(2*U+V)=2*s0/S
    rw [he0,hsum]
    field_simp [hden.ne',htotal.ne']
  have htheta0 : 0 ≤ theta := by dsimp only [theta]; positivity
  have hthetaPi : theta ≤ Real.pi := by
    have hk : (k.val : ℝ) ≤ (2 : ℝ)^n := by
      have hh : k.val ≤ 2^n := Nat.le_of_lt k.isLt
      exact_mod_cast hh
    have hp2 : (0 : ℝ) < (2 : ℝ)^n := by positivity
    dsimp only [theta]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp2).mpr
    exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le
  have hsin : 0 ≤ Real.sin theta := Real.sin_nonneg_of_nonneg_of_le_pi htheta0 hthetaPi
  have huangle : u=Real.cos (2*theta) := by
    dsimp only [u,q1PeriodicCos,q1PeriodicAngle,theta]
    congr 1
    push_cast
    ring
  have hsine : 2*(1-u)=(2*Real.sin theta)^2 := by
    rw [huangle,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq theta]
  have hSc : S=2*s0+s1*(2*Real.sin theta)^2 := by
    calc
      S=2*s0+s1*(2*(1-u)) := by dsimp only [S]; ring
      _=2*s0+s1*(2*Real.sin theta)^2 := by rw [hsine]
  have hn := scalar_normalization s0 s1 (2*Real.sin theta) h0 h1 (by positivity)
  dsimp only at hn
  rw [← hSc,← hp] at hn
  have hcomp : (Real.sqrt (1-p) : ℂ)=
      (Real.sqrt s1 : ℂ)*((2*Real.sin theta : ℝ) : ℂ)/(Real.sqrt S : ℂ) := by
    exact_mod_cast hn.2.2
  have hphase : w^2-1=((2*Real.sin theta : ℝ) : ℂ)*(Complex.I*w) :=
    phase_difference theta
  refine ⟨hS,hn.2.1,?_⟩
  rw [hcomp,hphase]
  ring

/-- Direct consumer at the physical cell/row addresses used by the actual
native-column target. This is the original Schur endpoint/edge row column
normalized by the actual unit-material reference symbol. -/
theorem atCell_original_rows (n qw b qe s : ℕ) (k cell l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let u := q1PeriodicCos (2^n) k
    let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
    let tau := 6*(1-v)/(2+v)
    let s0 := tau*(1+tau/12)/(1+tau/3)
    let s1 := (1-tau/6)^2/(2*(1+tau/3))
    let S := 2*s0+s1*2*(1-u)
    let p := ShiftedSchurPhysicalColumnError.physicalProbability n k l e
    let w := Complex.exp (((Real.pi/(2 : ℝ)^n*(k.val : ℝ) : ℝ) : ℂ)*Complex.I)
    ShiftedSchurCellColumn.atCell n qw b qe s k cell l e (Real.sqrt p) (Real.sqrt (1-p)) =
      ((Real.sqrt s0 : ℂ)/(Real.sqrt S : ℂ)) •
        Qatlib.Foundations.PureStateMath.Ket (ShiftedSchurPhaseContext.extendedInput n qw b qe s cell l e false false)+
      (((Real.sqrt s0 : ℂ)/(Real.sqrt S : ℂ))*w^2) •
        Qatlib.Foundations.PureStateMath.Ket (ShiftedSchurPhaseContext.extendedInput n qw b qe s cell l e true false)+
      ((Real.sqrt s1 : ℂ)*(w^2-1)/(Real.sqrt S : ℂ)) •
        Qatlib.Foundations.PureStateMath.Ket (ShiftedSchurPhaseContext.extendedInput n qw b qe s cell l e false true) := by
  have hn := actual_normalized_rows n k l e hne
  dsimp only at hn ⊢
  have he := congrArg (fun x : ℝ => (x : ℂ)) hn.2.1
  push_cast at he
  unfold ShiftedSchurCellColumn.atCell
  simp only [he,hn.2.2]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurNormalizedRows
