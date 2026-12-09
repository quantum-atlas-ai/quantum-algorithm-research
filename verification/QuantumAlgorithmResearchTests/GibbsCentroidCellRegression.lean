import QuantumAlgorithmResearch.GibbsParentHamiltonian.CentroidCellRemainder
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set
open QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Consumer in mass-weighted units, with no nonempty-cell, positive-mass,
or pre-certified Taylor-remainder premise. -/
example {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} {l r z L : ℝ}
    (hf : ContDiff ℝ 2 f) (hz : z ∈ Icc l r) (hs : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (hL : 0 ≤ L) (hc : ∀ x ∈ Icc l r, |iteratedDeriv 2 f x| ≤ L)
    (hm : ∫ x, x-z ∂μ = 0) :
    |(∫ x, f x ∂μ) - μ.real univ * f z| ≤ μ.real univ * L * (r-l)^2/8 :=
  centroidCell_integral_exact hf hz hs hL hc hm

/-- The sharp coefficient is attained by a nonzero unnormalized measure.
For f(x)=x², the curvature is 2, the width is 2, and the mass is 2. -/
example :
    |(∫ x : ℝ, x^2 ∂(Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))) -
      (2:ℝ) * (0:ℝ)^2| = 2 * 2 * ((1:ℝ)-(-1))^2/8 := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  norm_num

/-- A linear observable with one unit of node bias has a nonzero error
despite zero curvature; dropping the slope correction would be false. -/
example :
    |(∫ x : ℝ, 3*x ∂Measure.dirac (1:ℝ)) - 3*0| = 3 := by
  norm_num

/-- The biased consumer takes an actual moment bound, not an integral-error
or eigenvalue comparison premise. -/
example {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} {l r z L e : ℝ}
    (hf : ContDiff ℝ 2 f) (hz : z ∈ Icc l r) (hs : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (hL : 0 ≤ L) (hc : ∀ x ∈ Icc l r, |iteratedDeriv 2 f x| ≤ L)
    (he : |∫ x, x-z ∂μ| ≤ e) :
    |(∫ x, f x ∂μ) - μ.real univ * f z| ≤ μ.real univ * L * (r-l)^2/8 +
      (|deriv f z| + (L/2) * |l+r-2*z|) * e :=
  centroidCell_integral_residual hf hz hs hL hc he

#print axioms centroidCell_taylor_pointwise
#print axioms centroidCell_integral_signed
#print axioms centroidCell_integral_exact
#print axioms centroidCell_integral_residual
