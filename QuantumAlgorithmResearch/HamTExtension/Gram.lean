module

public import QuantumAlgorithmResearch.HamTExtension.EndpointLeverage
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Polynomial Function
open scoped Nat BigOperators

namespace HamTExtension

@[expose] public noncomputable section

/-- The falling-binomial polynomial (x(x-1)cdots(x-n+1)/n!). -/
def fallingBinom (n : ℕ) : ℝ[X] :=
  C ((n ! : ℝ)⁻¹) * ∏ k ∈ range n, (X - C (k : ℝ))

/-- The product of the two falling-binomial polynomials separated by (J). -/
def gramSeed (J n : ℕ) : ℝ[X] :=
  fallingBinom n * (fallingBinom n).comp (X - C (J : ℝ))

/-- The half-open grid polynomial evaluated using its (n)-th forward difference. -/
def gramValue (J n : ℕ) : ℝ → ℝ := (fwdDiff (1 : ℝ))^[n] (gramSeed J n).eval

/-- The falling-binomial polynomial has the prescribed degree and leading coefficient. -/
private theorem falling_degree_coeff (n : ℕ) :
    (fallingBinom n).natDegree = n ∧ (fallingBinom n).leadingCoeff = ((n ! : ℝ)⁻¹) := by
  let p : ℝ[X] := ∏ k ∈ range n, (X - C (k : ℝ))
  have hp : p.Monic := monic_prod_X_sub_C _ _
  have hd : p.natDegree = n := by
    unfold p
    rw [natDegree_prod_of_monic (range n) (fun k : ℕ => X - C (k : ℝ))
      (fun k _ => monic_X_sub_C (k : ℝ))]
    simp only [natDegree_X_sub_C, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
  change (C ((n ! : ℝ)⁻¹) * p).natDegree = n ∧
    (C ((n ! : ℝ)⁻¹) * p).leadingCoeff = _
  constructor
  · rw [natDegree_mul (by simp; positivity) hp.ne_zero, natDegree_C, zero_add, hd]
  · rw [leadingCoeff_mul, leadingCoeff_C, hp.leadingCoeff, mul_one]

/-- The seed's degree is (2n), with leading coefficient (1/(n!)^2). -/
private theorem gram_seed_degree_coeff (J n : ℕ) :
    (gramSeed J n).natDegree = 2*n ∧
      (gramSeed J n).leadingCoeff = ((n ! : ℝ)⁻¹)^2 := by
  obtain ⟨hd, hc⟩ := falling_degree_coeff n
  have hcn : (fallingBinom n).leadingCoeff ≠ 0 := by rw [hc]; positivity
  have hn : fallingBinom n ≠ 0 := by intro h; simp [h] at hcn
  have hmono : (X - C (J : ℝ)).Monic := monic_X_sub_C _
  have hd' : (X - C (J : ℝ)).natDegree = 1 := natDegree_X_sub_C _
  have hc' : ((fallingBinom n).comp (X - C (J : ℝ))).leadingCoeff = (fallingBinom n).leadingCoeff := by
    rw [leadingCoeff_comp, hmono.leadingCoeff, one_pow, mul_one]
    rw [hd']
    decide
  have hn' : (fallingBinom n).comp (X - C (J : ℝ)) ≠ 0 := by
    intro h
    rw [h, leadingCoeff_zero] at hc'
    exact hcn hc'.symm
  unfold gramSeed
  rw [natDegree_mul hn hn', natDegree_comp, hd, hd', mul_one, leadingCoeff_mul, hc', hc, pow_two]
  exact ⟨by omega, rfl⟩

/-- Evaluation at a nonnegative integer gives the usual binomial coefficient. -/
private theorem falling_eval_nat (n y : ℕ) :
    (fallingBinom n).eval (y : ℝ) = (y.choose n : ℝ) := by
  unfold fallingBinom
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  by_cases h : n ≤ y
  · have hprod : ∏ k ∈ range n, ((y : ℝ) - (k : ℝ)) = (y.descFactorial n : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply prod_congr rfl
      intro k hk
      exact (Nat.cast_sub (le_trans (mem_range.mp hk).le h)).symm
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hn : (n ! : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [prod_eq_zero (mem_range.mpr (by omega : y < n)) (sub_self (y : ℝ)), mul_zero]

/-- The second falling factor has the reflected binomial expression to the left of (J). -/
private theorem falling_eval_left {J n y : ℕ} (hy : y < J) :
    (fallingBinom n).eval ((y : ℝ) - J) =
      (-1 : ℝ)^n * ((J+n-1-y).choose n : ℝ) := by
  let Y := J+n-1-y
  have hY : n ≤ Y := by dsimp [Y]; omega
  rw [← falling_eval_nat n Y]
  simp only [fallingBinom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hYr : (Y : ℝ) = (J : ℝ) + n - 1 - y := by
    unfold Y
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [← prod_range_reflect (fun k => (Y : ℝ) - (k : ℝ))]
  have hf (k : ℕ) (hk : k ∈ range n) :
      (y : ℝ) - J - k = (-1 : ℝ) * ((Y : ℝ) - (↑(n-1-k) : ℝ)) := by
    have hk' := mem_range.mp hk
    rw [hYr, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [prod_congr rfl hf, prod_mul_distrib, prod_const, card_range]
  ring

/-- The seed vanishes on both boundary windows of length (n). -/
private theorem seed_zero_at {J n y : ℕ} (h : y < n ∨ J ≤ y ∧ y < J+n) :
    (gramSeed J n).eval (y : ℝ) = 0 := by
  simp only [gramSeed, eval_mul, eval_comp, eval_X, eval_sub, eval_C]
  rcases h with h | ⟨hJ, hn⟩
  · rw [falling_eval_nat, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  · have hf : (fallingBinom n).eval ((y : ℝ) - J) = 0 := by
      rw [← Nat.cast_sub hJ, falling_eval_nat, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero]
    rw [hf, mul_zero]

/-- The first missing sample is the explicit out-of-grid binomial value. -/
theorem gram_at_right (J n : ℕ) : gramValue J n J = ((J+n).choose n : ℝ) := by
  unfold gramValue
  rw [fwdDiff_iter_eq_sum_shift, sum_range_succ, sum_eq_zero]
  · simp only [zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, one_zsmul, nsmul_eq_mul, mul_one, gramSeed, eval_mul,
      eval_comp, eval_sub, eval_X, eval_C, ← Nat.cast_add, falling_eval_nat]
    rw [show ((J+n : ℕ) : ℝ) - J = n by push_cast; ring, falling_eval_nat,
      Nat.choose_self, Nat.cast_one, mul_one]
  · intro k hk
    have h := seed_zero_at (J := J) (n := n) (y := J+k) (Or.inr ⟨by omega, by have := mem_range.mp hk; omega⟩)
    simp only [nsmul_eq_mul, Nat.cast_add] at h ⊢
    rw [mul_one, h, smul_zero]

/-- Finite sums shifted forward by one differ by the two endpoint values. -/
private theorem sum_shift (f : ℕ → ℝ) (J : ℕ) :
    (∑ x ∈ range J, f (x+1)) = (∑ x ∈ range J, f x) + f J - f 0 := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- Discrete integration by parts on a half-open grid with zero boundary data. -/
private theorem sum_one_diff (J : ℕ) (f u : ℝ → ℝ)
    (h0 : f 0 = 0) (hJ : f (J : ℝ) = 0) :
    (∑ x ∈ range J, fwdDiff (1 : ℝ) f (x : ℝ) * u (x : ℝ)) =
      ∑ x ∈ range J, f (x : ℝ) * fwdDiff (-1 : ℝ) u (x : ℝ) := by
  let z : ℕ → ℝ := fun x => f (x : ℝ) * u ((x : ℝ)-1)
  have hz0 : z 0 = 0 := by simp [z, h0]
  have hzJ : z J = 0 := by simp [z, hJ]
  have he := sum_shift z J
  rw [hz0, hzJ, add_zero, sub_zero] at he
  simp only [fwdDiff, sub_mul, mul_sub, sum_sub_distrib, ← sub_eq_add_neg]
  have hL : (∑ x ∈ range J, f ((x : ℝ)+1) * u (x : ℝ)) =
      ∑ x ∈ range J, z (x+1) := by simp [z]
  rw [hL, he]

/-- The iterated version moves every difference to the test function. -/
private theorem sum_many_diff (J : ℕ) (f u : ℝ → ℝ) (n : ℕ)
    (hb : ∀ k < n, (fwdDiff (1 : ℝ))^[k] f 0 = 0 ∧ (fwdDiff (1 : ℝ))^[k] f J = 0) :
    (∑ x ∈ range J, (fwdDiff (1 : ℝ))^[n] f (x : ℝ) * u (x : ℝ)) =
      ∑ x ∈ range J, f (x : ℝ) * (fwdDiff (-1 : ℝ))^[n] u (x : ℝ) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, hJ⟩ := hb n (Nat.lt_succ_self _)
    simp only [iterate_succ_apply' (fwdDiff (1 : ℝ)) n f]
    rw [sum_one_diff J _ _ h0 hJ, ih _ (fun k hk => hb k (by omega))]
    simp only [iterate_succ_apply]

/-- The seed's boundary windows also vanish after fewer than (n) forward differences. -/
private theorem seed_boundary_diff (J n : ℕ) {k : ℕ} (hk : k < n) :
    (fwdDiff (1 : ℝ))^[k] (gramSeed J n).eval 0 = 0 ∧
      (fwdDiff (1 : ℝ))^[k] (gramSeed J n).eval J = 0 := by
  constructor
  · rw [fwdDiff_iter_eq_sum_shift, sum_eq_zero]
    intro i hi
    have hh := seed_zero_at (J := J) (n := n) (y := i) (Or.inl (by have := mem_range.mp hi; omega))
    simpa using smul_eq_zero_of_right ((-1 : ℤ) ^ (k-i) * k.choose i) hh
  · rw [fwdDiff_iter_eq_sum_shift, sum_eq_zero]
    intro i hi
    have hh := seed_zero_at (J := J) (n := n) (y := J+i)
      (Or.inr ⟨by omega, by have := mem_range.mp hi; omega⟩)
    simpa using smul_eq_zero_of_right ((-1 : ℤ) ^ (k-i) * k.choose i) hh

/-- Exact summation by parts for the half-open Gram polynomial. -/
theorem gram_summation_by_parts (J n : ℕ) (u : ℝ → ℝ) :
    (∑ x ∈ range J, gramValue J n x * u x) =
      ∑ x ∈ range J, (gramSeed J n).eval (x : ℝ) * (fwdDiff (-1 : ℝ))^[n] u (x : ℝ) :=
  sum_many_diff J _ u n (fun _ => seed_boundary_diff J n)

/-- A negative step repeated (n) times is a translated positive step with the parity sign. -/
private theorem neg_diff_iter (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (fwdDiff (-1 : ℝ))^[n] f x = (-1 : ℝ)^n * (fwdDiff (1 : ℝ))^[n] f (x-n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', fwdDiff, ih, ih, Nat.cast_succ, pow_succ, iterate_succ_apply', fwdDiff]
    rw [show x + -1 - (n : ℝ) = x - (n + 1) by ring,
      show x - ((n : ℝ)+1) + 1 = x-n by ring]
    ring

/-- The square norm reduces to the product of a fixed difference and a binomial convolution. -/
private theorem gram_self_test (J n : ℕ) :
    (∑ x ∈ range J, (gramValue J n x)^2) =
      ∑ x ∈ range J, (x.choose n : ℝ) * ((J+n-1-x).choose n : ℝ) * ((2*n).choose n : ℝ) := by
  simp only [pow_two]
  rw [gram_summation_by_parts]
  have htop := (gramSeed J n).fwdDiff_iter_degree_eq_factorial
  rw [(gram_seed_degree_coeff J n).1, (gram_seed_degree_coeff J n).2] at htop
  apply sum_congr rfl
  intro x hx
  have hx' := mem_range.mp hx
  rw [neg_diff_iter, gramValue, ← iterate_add_apply, ← two_mul, htop]
  simp only [gramSeed, eval_mul, eval_comp, eval_sub, eval_X, eval_C, falling_eval_nat, falling_eval_left hx',
    Pi.smul_apply, Pi.natCast_apply, smul_eq_mul]
  have hchoose : ((2*n).choose n : ℝ) = ((2*n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ)) := by
    rw [Nat.cast_choose ℝ (show n ≤ 2*n by omega), show 2*n-n = n by omega]
  rw [hchoose]
  have hsign : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  have hfac : (n ! : ℝ) ≠ 0 := by positivity
  calc
    _ = (-1 : ℝ)^n * (-1 : ℝ)^n *
      ((x.choose n : ℝ) * ((J+n-1-x).choose n : ℝ) * (((n ! : ℝ)⁻¹)^2 * ((2*n)! : ℝ))) := by ring
    _ = _ := by rw [hsign, one_mul]; field_simp

/-- Classifying subsets by their middle element gives the shifted Vandermonde convolution. -/
private theorem median_convolution (J a b : ℕ) :
    ∑ x ∈ range J, x.choose a * (J-1-x).choose b = J.choose (a+b+1) := by
  induction J generalizing a b with
  | zero => simp
  | succ J ih =>
    cases b with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      have hi := ih a 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at hi
      rw [sum_range_succ, hi, Nat.choose_succ_succ, add_comm]
    | succ b =>
      rw [sum_range_succ, Nat.succ_sub_one, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have he : (∑ x ∈ range J, x.choose a * (J-x).choose (b+1)) =
          ∑ x ∈ range J, (x.choose a * (J-1-x).choose b +
            x.choose a * (J-1-x).choose (b+1)) := by
        apply sum_congr rfl
        intro x hx
        rw [show J-x = (J-1-x)+1 by have := mem_range.mp hx; omega,
          Nat.choose_succ_succ', mul_add]
      rw [he, sum_add_distrib, ih, ih]
      rw [show a+b.succ+1 = (a+b+1)+1 by omega, Nat.choose_succ_succ']

/-- Exact square norm of the Gram polynomial on the half-open uniform grid. -/
theorem gram_normSq (J n : ℕ) :
    ∑ x ∈ range J, (gramValue J n x)^2 =
      ((2*n).choose n : ℝ) * ((J+n).choose (2*n+1) : ℝ) := by
  rw [gram_self_test, ← sum_mul]
  have he : (∑ x ∈ range J, (x.choose n : ℝ) * ((J+n-1-x).choose n : ℝ)) =
      ((J+n).choose (2*n+1) : ℝ) := by
    have hf : (∑ x ∈ range J, (x.choose n : ℝ) * ((J+n-1-x).choose n : ℝ)) =
        ∑ x ∈ range (J+n), (x.choose n : ℝ) * ((J+n-1-x).choose n : ℝ) := by
      apply sum_subset (range_mono (by omega))
      intro x hx hx'
      have hx'₀ : J ≤ x := Nat.le_of_not_lt fun h => hx' (mem_range.mpr h)
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hx; omega :
        J+n-1-x < n), Nat.cast_zero, mul_zero]
    rw [hf]
    have h := median_convolution (J+n) n n
    rw [show n+n+1 = 2*n+1 by omega] at h
    exact_mod_cast h
  rw [he, mul_comm]

/-- A forward difference as a polynomial map. -/
def polynomialStep (p : ℝ[X]) : ℝ[X] := p.comp (X+1) - p

/-- One forward difference cancels the leading term of a nonconstant polynomial. -/
private theorem polynomial_step_degree (p : ℝ[X]) :
    (polynomialStep p).natDegree ≤ p.natDegree - 1 := by
  by_cases h : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h]
    simp [polynomialStep]
  · have hp : p ≠ 0 := fun hp => h (hp ▸ natDegree_zero)
    have hdeg : (X+1 : ℝ[X]).natDegree = 1 := natDegree_X_add_C (1 : ℝ)
    have hl : (polynomialStep p).degree < p.degree := by
      apply degree_sub_lt_right ?_ hp ?_
      · have he := natDegree_comp (p := p) (q := (X+1 : ℝ[X]))
        rw [hdeg, mul_one] at he
        have hz : p.comp (X+1) ≠ 0 := by
          intro hz
          rw [hz, natDegree_zero] at he
          exact h he.symm
        rw [degree_eq_natDegree hz, degree_eq_natDegree hp, he]
      · rw [leadingCoeff_comp (by simpa only [hdeg] using Nat.one_ne_zero)]
        have hm : (X+1 : ℝ[X]).leadingCoeff = 1 := (monic_X_add_C (1 : ℝ)).leadingCoeff
        rw [hm, one_pow, mul_one]
    by_cases hz : polynomialStep p = 0
    · simp [hz]
    · have he := (natDegree_lt_iff_degree_lt hz).mpr (by rwa [degree_eq_natDegree hp] at hl)
      omega

/-- The half-open Gram polynomial underlying the difference evaluator. -/
def gramPolynomial (J n : ℕ) : ℝ[X] := polynomialStep^[n] (gramSeed J n)

/-- Taking the (n)-th difference of the seed leaves degree at most (n). -/
theorem gram_polynomial_degree (J n : ℕ) : (gramPolynomial J n).natDegree ≤ n := by
  have h (k : ℕ) : (polynomialStep^[k] (gramSeed J n)).natDegree ≤ 2*n-k := by
    induction k with
    | zero => simpa using (gram_seed_degree_coeff J n).1.le
    | succ k ih =>
      rw [iterate_succ_apply']
      have he := polynomial_step_degree (polynomialStep^[k] (gramSeed J n))
      omega
  have hn := h n
  unfold gramPolynomial
  omega

/-- The constructed polynomial evaluates to the discrete Gram formula. -/
theorem gram_polynomial_eval (J n : ℕ) (x : ℝ) : (gramPolynomial J n).eval x = gramValue J n x := by
  have h (k : ℕ) (x : ℝ) :
      (polynomialStep^[k] (gramSeed J n)).eval x =
        (fwdDiff (1 : ℝ))^[k] (gramSeed J n).eval x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      simp only [polynomialStep, eval_sub, eval_comp, eval_add, eval_X, eval_one, fwdDiff, ih]
  exact h n x

/-- The sample-normalized Gram polynomial on the physical unit interval. -/
def coarseProfile (J n : ℕ) (s : ℝ) : ℝ :=
  gramValue J n (J*s) / √(∑ x ∈ range J, (gramValue J n x)^2)

/-- The normalized profile is small at every queried address and large at the omitted one. -/
theorem coarse_profile_witness {J n : ℕ} (hn : n < J) :
    (∀ x < J, (coarseProfile J n ((x : ℝ)/J))^2 ≤ 1) ∧
      (coarseProfile J n 1)^2 = gridLeverage J n := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf : (0 : ℝ) < ∑ x ∈ range J, (gramValue J n x)^2 := by
    rw [gram_normSq]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  constructor
  · intro x hx
    unfold coarseProfile
    rw [show (J : ℝ)*((x : ℝ)/J) = x by field_simp, div_pow,
      Real.sq_sqrt hf.le, div_le_one hf]
    exact single_le_sum (f := fun i : ℕ => (gramValue J n i)^2)
      (fun i _ => sq_nonneg (gramValue J n i)) (mem_range.mpr hx)
  · unfold coarseProfile
    rw [mul_one, div_pow, Real.sq_sqrt hf.le, gram_at_right, gram_normSq,
      gridLeverage_eq_binomial hn]

end

end HamTExtension
