import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaExactDoubling
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaRealTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
The actual normalized exponential average versus its finite factorial average
polynomial. The N-term integration identity includes N=0. The analytic error
for N=p+2 comes from the public actual exponential Taylor remainder uniformly
on [0,1], followed by the real-matrix L2 action bound and a true Euclidean
Bochner integral norm bound, with no dimension factor.

Default finite Pi spaces are used only for exact integration identities.
The actual finite-dimensional continuous linear map to EuclideanSpace moves
that integral into the Hilbert space before any error norm is estimated.
Signed time is allowed through A=t*L, without inverse L or inverse t.
This is an analytic middle layer: no original-chain array adapter, rounding,
bootstrap, automatic precision or CPU theorem is asserted. Zero dimension
and zero source are total.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorAverage

open Matrix MeasureTheory
open BoundaryMajoranaExactDoubling BoundaryMajoranaRealTaylor
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {d : ℕ}

noncomputable def averagePolynomial (A : Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) (u : Fin d → ℝ) : Fin d → ℝ :=
  ∑ r ∈ Finset.range N, (((r+1).factorial : ℝ)⁻¹) • (A^r*ᵥu)

@[simp] theorem averagePolynomial_zero (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    averagePolynomial A 0 u=0 := by simp [averagePolynomial]

theorem taylor_action (A : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (u : Fin d → ℝ) (s : ℝ) :
    taylorSum (s • A) N*ᵥu=
      ∑ r ∈ Finset.range N, ((r.factorial : ℝ)⁻¹*s^r) • (A^r*ᵥu) := by
  simp only [taylorSum,Matrix.sum_mulVec,smul_pow,Matrix.smul_mulVec,smul_smul]

private theorem factorial_average_coefficient (r : ℕ) :
    (r.factorial : ℝ)⁻¹*((r+1 : ℕ) : ℝ)⁻¹=((r+1).factorial : ℝ)⁻¹ := by
  rw [Nat.factorial_succ,Nat.cast_mul,_root_.mul_inv_rev]

private theorem term_continuous (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (r : ℕ) :
    Continuous (fun s : ℝ => ((r.factorial : ℝ)⁻¹*s^r) • (A^r*ᵥu)) :=
  (continuous_const.mul (continuous_id.pow r)).smul continuous_const

theorem polynomial_action_continuous (A : Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) (u : Fin d → ℝ) :
    Continuous (fun s : ℝ => taylorSum (s • A) N*ᵥu) := by
  simp_rw [taylor_action]
  exact continuous_finsetSum (Finset.range N) (fun r _ => term_continuous A u r)

private theorem integral_term (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (r : ℕ) :
    (∫ s in (0 : ℝ)..1, ((r.factorial : ℝ)⁻¹*s^r) • (A^r*ᵥu))=
      (((r+1).factorial : ℝ)⁻¹) • (A^r*ᵥu) := by
  have hp : (∫ s in (0 : ℝ)..1, s^r)=((r+1 : ℕ) : ℝ)⁻¹ := by
    rw [_root_.integral_pow]
    simp [one_div]
  rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_const_mul,
    hp,factorial_average_coefficient]

/-- Exact finite Taylor integration, including the empty polynomial N=0. -/
theorem integral_taylorSum (A : Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) (u : Fin d → ℝ) :
    (∫ s in (0 : ℝ)..1, taylorSum (s • A) N*ᵥu)=averagePolynomial A N u := by
  simp_rw [taylor_action]
  rw [intervalIntegral.integral_finsetSum (fun r _ =>
    (term_continuous A u r).intervalIntegrable
      (μ := volume) (0 : ℝ) 1)]
  unfold averagePolynomial
  exact Finset.sum_congr rfl (fun r _ => integral_term A u r)

/-- Actual finite-dimensional vector-to-Hilbert-space map. Its continuity
is proved by finite dimensionality, not assumed as a norm comparison. -/
noncomputable def toEuclidean : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap

@[simp] theorem toEuclidean_apply (u : Fin d → ℝ) :
    toEuclidean u=WithLp.toLp 2 u := rfl

theorem toEuclidean_integral (f : ℝ → Fin d → ℝ) (a b : ℝ)
    (hf : IntervalIntegrable f volume a b) :
    (WithLp.toLp 2 (∫ s in a..b, f s) : EuclideanSpace ℝ (Fin d))=
      ∫ s in a..b, (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin d)) :=
  (toEuclidean.intervalIntegral_comp_comm hf).symm

private theorem average_residual_integral (A : Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) (u : Fin d → ℝ) :
    (∫ s in (0 : ℝ)..1, (NormedSpace.exp (s • A)-taylorSum (s • A) N)*ᵥu)=
      BoundaryMajoranaExactDoubling.average A 1 u-averagePolynomial A N u := by
  have he : IntervalIntegrable (fun s : ℝ => NormedSpace.exp (s • A)*ᵥu) volume 0 1 := by
    have hh := BoundaryMajoranaExactDoubling.orbit_intervalIntegrable A 1 u 0 1
    change IntervalIntegrable (fun s : ℝ => NormedSpace.exp ((s*1) • A)*ᵥu) volume 0 1 at hh
    simpa only [mul_one] using hh
  have hp := (polynomial_action_continuous A N u).intervalIntegrable
    (μ := volume) (0 : ℝ) 1
  calc
    _ = ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • A)*ᵥu-taylorSum (s • A) N*ᵥu := by
      apply intervalIntegral.integral_congr
      intro s _
      exact Matrix.sub_mulVec _ _ u
    _ = (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • A)*ᵥu)-
        (∫ s in (0 : ℝ)..1, taylorSum (s • A) N*ᵥu) :=
      intervalIntegral.integral_sub he hp
    _ = BoundaryMajoranaExactDoubling.average A 1 u-averagePolynomial A N u := by
      rw [integral_taylorSum]
      change (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • A)*ᵥu)-averagePolynomial A N u=
        (∫ s in (0 : ℝ)..1, NormedSpace.exp ((s*1) • A)*ᵥu)-averagePolynomial A N u
      simp only [mul_one]

/-- True full Euclidean average error, with the actual uniform exp-series
tail and no caller-supplied matrix or vector remainder. -/
theorem average_taylor_error (A : Matrix (Fin d) (Fin d) ℝ) (p : ℕ)
    (u : Fin d → ℝ) (hA : ‖A‖ ≤ 1/2) :
    ‖(WithLp.toLp 2 (BoundaryMajoranaExactDoubling.average A 1 u-averagePolynomial A (p+2) u) :
      EuclideanSpace ℝ (Fin d))‖ ≤
      (1/(2*(2 : ℝ)^p))*‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
  let f : ℝ → Fin d → ℝ := fun s =>
    (NormedSpace.exp (s • A)-taylorSum (s • A) (p+2))*ᵥu
  have he : IntervalIntegrable (fun s : ℝ => NormedSpace.exp (s • A)*ᵥu) volume 0 1 := by
    have hh := BoundaryMajoranaExactDoubling.orbit_intervalIntegrable A 1 u 0 1
    change IntervalIntegrable (fun s : ℝ => NormedSpace.exp ((s*1) • A)*ᵥu) volume 0 1 at hh
    simpa only [mul_one] using hh
  have hp := (polynomial_action_continuous A (p+2) u).intervalIntegrable
    (μ := volume) (0 : ℝ) 1
  have hf : IntervalIntegrable f volume 0 1 := by
    simpa only [f,Matrix.sub_mulVec] using he.sub hp
  rw [← average_residual_integral A (p+2) u,toEuclidean_integral f 0 1 hf]
  have hpoint : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖(WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin d))‖ ≤
        (1/(2*(2 : ℝ)^p))*‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
    intro s hs
    have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by
      simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
    have ht := exp_taylor_half_uniform A p hA s hs'.1.le hs'.2
    have hm := Matrix.l2_opNorm_mulVec
      (NormedSpace.exp (s • A)-taylorSum (s • A) (p+2))
      (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
    exact hm.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa only [sub_zero,abs_one,mul_one] using hb

/-- Rescaling the actual true average, valid for negative and zero t. -/
theorem average_rescale (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (u : Fin d → ℝ) :
    BoundaryMajoranaExactDoubling.average L t u=
      BoundaryMajoranaExactDoubling.average (t • L) 1 u := by
  change (∫ s in (0 : ℝ)..1, NormedSpace.exp ((s*t) • L)*ᵥu)=
    ∫ s in (0 : ℝ)..1, NormedSpace.exp ((s*1) • (t • L))*ᵥu
  apply intervalIntegral.integral_congr
  intro s _
  simp only [mul_one,smul_smul]

/-- A signed-time consumer of exactly the same averaged Taylor polynomial. -/
theorem signed_time_average_error (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (p : ℕ) (u : Fin d → ℝ) (hL : ‖t • L‖ ≤ 1/2) :
    ‖(WithLp.toLp 2 (BoundaryMajoranaExactDoubling.average L t u-
      averagePolynomial (t • L) (p+2) u) :
      EuclideanSpace ℝ (Fin d))‖ ≤
      (1/(2*(2 : ℝ)^p))*‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
  rw [average_rescale]
  exact average_taylor_error (t • L) p u hL

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorAverage
