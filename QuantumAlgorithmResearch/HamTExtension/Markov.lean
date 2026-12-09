module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Polynomial
open scoped Polynomial

namespace HamTExtension

public noncomputable section

/-- The Chebyshev endpoint comparison bounds both signs of the derivative. -/
private theorem endpoint_derivative {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, |p.eval t| ≤ 1) :
    |p.derivative.eval 1| ≤ (d : ℝ)^2 := by
  have hdegree := degree_le_of_natDegree_le hd
  have h₁ := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
    le_rfl hdegree h
  have h₂ := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (P := -p)
    le_rfl (by simpa using hdegree) (fun t ht => by simpa using h t ht)
  simp only [Function.iterate_one, derivative_neg, eval_neg, Chebyshev.derivative_T_eval_one] at h₁ h₂
  push_cast at h₁ h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

/-- A polynomial in ([0,1]) obeys the centered Markov bound (2d^2) on the unit interval. -/
theorem unit_polynomial_derivative {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, p.eval t ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, |p.derivative.eval x| ≤ 2*(d : ℝ)^2 := by
  intro x hx
  let z : ℝ := if x ≤ 1/2 then 1 else 0
  let a := (x-z)/2
  let b := (x+z)/2
  let r : ℝ[X] := C a*X+C b
  let q : ℝ[X] := C (2 : ℝ) * p.comp r - 1
  have hz : z ∈ Icc (0 : ℝ) 1 := by dsimp [z]; split_ifs <;> norm_num
  have hscale : (1/4 : ℝ) ≤ |a| := by
    dsimp [a, z]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hmap (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : a*t+b ∈ Icc (0 : ℝ) 1 := by
    have hp : 0 ≤ (1+t)/2 := by linarith [ht.1]
    have hn : 0 ≤ (1-t)/2 := by linarith [ht.2]
    dsimp [a, b]
    constructor
    · nlinarith [mul_nonneg hx.1 hp, mul_nonneg hz.1 hn]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hp, mul_nonneg (sub_nonneg.mpr hz.2) hn]
  have hr : r.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le a X).trans (by simp)
    · simp
  have hq : q.natDegree ≤ d := by
    have hc : (C (2 : ℝ) * p.comp r).natDegree ≤ d :=
      (natDegree_C_mul_le 2 _).trans (natDegree_comp_le.trans
        (by simpa only [mul_one] using Nat.mul_le_mul hd hr))
    exact (natDegree_sub_le_of_le hc (natDegree_one (R := ℝ)).le).trans_eq
      (max_eq_left (Nat.zero_le _))
  have he := endpoint_derivative hq (fun t ht => by
    have h := hb (a*t+b) (hmap t ht)
    simp only [q, r, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one]
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hder : q.derivative.eval 1 = 2*a*p.derivative.eval x := by
    have hab : a+b = x := by dsimp [a,b]; ring
    simp only [q, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_one, sub_zero, derivative_comp, r, derivative_add, derivative_X, mul_one,
      add_zero, eval_mul, eval_C, eval_comp, eval_add, eval_X, hab]
    ring
  rw [hder, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at he
  have hs := mul_le_mul_of_nonneg_right hscale (abs_nonneg (p.derivative.eval x))
  linarith

/-- The centered Markov derivative bound gives a Lipschitz estimate on the whole unit interval. -/
theorem unit_polynomial_lipschitz {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, p.eval t ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |p.eval x - p.eval y| ≤ 2*(d : ℝ)^2*|x-y| := by
  intro x hx y hy
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (p.hasDerivAt t).differentiableAt)
    (fun t ht => by rw [(p.hasDerivAt t).deriv, Real.norm_eq_abs]; exact unit_polynomial_derivative hd hb t ht)
    (convex_Icc 0 1) hy hx
  simpa only [Real.norm_eq_abs] using h

end

end HamTExtension
