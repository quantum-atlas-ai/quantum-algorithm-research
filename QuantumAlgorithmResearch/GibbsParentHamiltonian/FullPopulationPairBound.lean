module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationDirichlet
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # The physical two-state population rate is bounded by `4 C`

These inequalities concern the actual CKG source weight. They are the local
pair estimate for the population gap upper bound; this module alone does not
claim that the full population minimum obeys the same bound.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

private theorem fullPopulation_exp_neg_sq_mul_cosh_le_one_nonneg
    {t : ℝ} (ht : 0 ≤ t) : Real.exp (-(t ^ 2)) * Real.cosh t ≤ 1 := by
  have hder (x : ℝ) : HasDerivAt
      (fun s => Real.exp (-(s ^ 2)) * Real.cosh s)
      (Real.exp (-(x ^ 2)) * -(2 * x) * Real.cosh x +
        Real.exp (-(x ^ 2)) * Real.sinh x) x := by
    have he : HasDerivAt (fun s => Real.exp (-(s ^ 2)))
        (Real.exp (-(x ^ 2)) * -(2 * x)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-(x ^ 2))).comp x (hasDerivAt_pow 2 x).neg
    exact he.mul (Real.hasDerivAt_cosh x)
  have hmono : MonotoneOn
      (fun s => -(Real.exp (-(s ^ 2)) * Real.cosh s)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x _
      exact ((hder x).differentiableAt.neg.continuousAt).continuousWithinAt
    · intro x _
      exact (hder x).differentiableAt.neg.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have htan := tanh_le_self hx0
      rw [Real.tanh_eq_sinh_div_cosh] at htan
      have hs : Real.sinh x ≤ x * Real.cosh x :=
        (div_le_iff₀ (Real.cosh_pos x)).mp htan
      have hneg : HasDerivAt
          (fun s => -(Real.exp (-(s ^ 2)) * Real.cosh s))
          (-(Real.exp (-(x ^ 2)) * -(2 * x) * Real.cosh x +
            Real.exp (-(x ^ 2)) * Real.sinh x)) x := (hder x).neg
      rw [hneg.deriv]
      have he := Real.exp_pos (-(x ^ 2))
      have hc := Real.cosh_pos x
      have hrest : 0 ≤ x * Real.cosh x := mul_nonneg hx0 hc.le
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr hs), mul_nonneg he.le hrest]
  have h := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.mpr ht) ht
  have hzero : Real.exp (-((0 : ℝ) ^ 2)) * Real.cosh 0 = 1 := by simp
  change -(Real.exp (-((0 : ℝ) ^ 2)) * Real.cosh 0) ≤
    -(Real.exp (-(t ^ 2)) * Real.cosh t) at h
  rw [hzero] at h
  linarith

/-- Gaussian damping bounds the even hyperbolic factor on all of `ℝ`. -/
theorem fullPopulation_exp_neg_sq_mul_cosh_le_one (t : ℝ) :
    Real.exp (-(t ^ 2)) * Real.cosh t ≤ 1 := by
  by_cases ht : 0 ≤ t
  · exact fullPopulation_exp_neg_sq_mul_cosh_le_one_nonneg ht
  · have h := fullPopulation_exp_neg_sq_mul_cosh_le_one_nonneg (neg_nonneg.mpr
      (le_of_lt (lt_of_not_ge ht)))
    simpa only [neg_sq, Real.cosh_neg] using h

/-- The sum of the two physical flip rates is bounded independently of the
energy difference and inverse temperature. -/
theorem fullPopulation_pairRate_le_fourC (β d : ℝ) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d *
      (Real.exp (β * d / 2) + Real.exp (-(β * d / 2))) ≤ 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC := by
  have h := fullPopulation_exp_neg_sq_mul_cosh_le_one (β * d / 2)
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self]
  have he : -(β ^ 2 / 4) * d ^ 2 = -((β * d / 2) ^ 2) := by ring
  rw [he]
  have hc : Real.exp (β * d / 2) + Real.exp (-(β * d / 2)) =
      2 * Real.cosh (β * d / 2) := by rw [Real.cosh_eq]; ring
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC from mul_nonneg (by norm_num) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)]

private theorem fullPopulation_real_pair_cauchy (a b : ℝ) (x y : ℂ) :
    Complex.normSq ((a : ℂ) * x - (b : ℂ) * y) ≤
      (a ^ 2 + b ^ 2) * (Complex.normSq x + Complex.normSq y) := by
  have h := Complex.normSq_nonneg ((b : ℂ) * x + (a : ℂ) * y)
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h ⊢
  nlinarith

/-- A complete undirected population edge has operator norm at most `4 C`,
proved as a quadratic bound on arbitrary complex endpoint amplitudes. -/
theorem fullPopulation_edge_energy_le_fourC (β d : ℝ) (x y : ℂ) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d * Complex.normSq
      ((Real.exp (-(β * d) / 4) : ℂ) * x -
        (Real.exp (β * d / 4) : ℂ) * y) ≤
      4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (Complex.normSq x + Complex.normSq y) := by
  have h := fullPopulation_real_pair_cauchy
    (Real.exp (-(β * d) / 4)) (Real.exp (β * d / 4)) x y
  have he (a : ℝ) : Real.exp a ^ 2 = Real.exp (2 * a) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, he] at h
  have hn : 2 * (-(β * d) / 4) = -(β * d / 2) := by ring
  have hp : 2 * (β * d / 4) = β * d / 2 := by ring
  rw [hn, hp] at h
  have hw : 0 ≤ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d :=
    mul_nonneg (by norm_num) (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β d d).le
  calc
    _ ≤ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d *
        ((Real.exp (-(β * d / 2)) + Real.exp (β * d / 2)) *
          (Complex.normSq x + Complex.normSq y)) := mul_le_mul_of_nonneg_left h hw
    _ = (2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d *
        (Real.exp (β * d / 2) + Real.exp (-(β * d / 2)))) *
          (Complex.normSq x + Complex.normSq y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (fullPopulation_pairRate_le_fourC β d)
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
