module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CentroidCellRemainder
public import Mathlib.MeasureTheory.Measure.MeasureSpace

@[expose] public section

/-!
# Assembling a finite centroid rule and its residual-mass node

The positive finite input measure decomposes as one tail measure and finitely
many cell measures. The zero node receives the total mass less the sum of the
chosen cell weights. Centering at zero makes the mass-rounding and tail errors
vanish on constants, including for a non-probability input measure.
-/

open MeasureTheory Set
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {ι : Type*} [Fintype ι]

/-- The residual zero weight is nonnegative and completes the total mass.
The total mass need not be one. -/
theorem centroidRule_positive_mass {m : ℝ} {q : ι → ℝ}
    (hq : ∀ j, 0 ≤ q j) (hm : (∑ j, q j) ≤ m) :
    (0 ≤ m - ∑ j, q j) ∧ (∀ j, 0 ≤ q j) ∧ ((m-∑ j, q j) + ∑ j, q j = m) :=
  ⟨sub_nonneg.mpr hm, hq, sub_add_cancel _ _⟩

/-- Sum local absolute integral errors, signed mass-rounding corrections and
the true tail error about the residual zero node. The specified total mass
may differ from one. -/
theorem centroidRule_error_of_local_integral_bounds
    (μ τ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (ν : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)]
    (hsplit : μ = τ + ∑ j, ν j) (f : ℝ → ℝ) (ht : Integrable f τ)
    (hfν : ∀ j, Integrable f (ν j)) (z q B : ι → ℝ)
    (hc : ∀ j, |(∫ x, f x ∂ν j) - (ν j).real univ * f (z j)| ≤ B j) :
    |((μ.real univ - ∑ j, q j) * f 0 + ∑ j, q j * f (z j)) - ∫ x, f x ∂μ| ≤
      (∑ j, (B j + |(ν j).real univ-q j| * |f (z j)-f 0|)) +
        ∫ x, |f x-f 0| ∂τ := by
  classical
  let g := fun x : ℝ => f x - f 0
  let d := fun j : ι => (∫ x, g x ∂ν j) - q j * g (z j)
  have hsum : Integrable f (∑ j, ν j) :=
    integrable_finsetSum_measure.mpr fun j _ => hfν j
  have hfμ : Integrable f μ := by rw [hsplit]; exact ht.add_measure hsum
  have hgν (j : ι) : Integrable g (ν j) := (hfν j).sub (integrable_const _)
  have hgτ : Integrable g τ := ht.sub (integrable_const _)
  have hsumg : Integrable g (∑ j, ν j) :=
    integrable_finsetSum_measure.mpr fun j _ => hgν j
  have hde : (∫ x, g x ∂μ) = (∫ x, g x ∂τ) + ∑ j, ∫ x, g x ∂ν j := by
    rw [hsplit, integral_add_measure hgτ hsumg, integral_finsetSum_measure (fun j _ => hgν j)]
  have hgm : (∫ x, g x ∂μ) = (∫ x, f x ∂μ) - μ.real univ * f 0 := by
    dsimp [g]; rw [integral_sub hfμ (integrable_const _), integral_const, smul_eq_mul]
  have hqsum : (∑ j, q j * g (z j)) = (∑ j, q j * f (z j)) - (∑ j, q j) * f 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hsumd : ∑ j, d j = (∑ j, ∫ x, g x ∂ν j) - ∑ j, q j * g (z j) := by
    simp only [d, Finset.sum_sub_distrib]
  have heq : (∫ x, f x ∂μ) - ((μ.real univ - ∑ j, q j)*f 0 + ∑ j, q j*f (z j)) =
      (∫ x, g x ∂τ) + ∑ j, d j := by
    rw [hsumd, hqsum]
    linarith only [hgm, hde]
  have hcell (j : ι) : |d j| ≤ B j + |(ν j).real univ-q j| * |f (z j)-f 0| := by
    have hj : d j = ((∫ x, f x ∂ν j) - (ν j).real univ * f (z j)) +
        ((ν j).real univ-q j) * (f (z j)-f 0) := by
      dsimp [d, g]
      rw [integral_sub (hfν j) (integrable_const _), integral_const, smul_eq_mul]
      ring
    rw [hj]
    exact (abs_add_le _ _).trans (add_le_add (hc j) (abs_mul _ _).le)
  have htail : |∫ x, g x ∂τ| ≤ ∫ x, |f x - f 0| ∂τ := by
    simpa only [Real.norm_eq_abs, g] using norm_integral_le_integral_norm (μ := τ) g
  rw [abs_sub_comm, heq]
  calc
    _ ≤ |∫ x, g x ∂τ| + |∑ j, d j| := abs_add_le _ _
    _ ≤ (∫ x, |f x-f 0| ∂τ) +
        ∑ j, (B j + |(ν j).real univ-q j| * |f (z j)-f 0|) :=
      add_le_add htail ((Finset.abs_sum_le_sum_abs d Finset.univ).trans
        (Finset.sum_le_sum fun j _ => hcell j))
    _ = _ := add_comm _ _

/-- Actual approximation error of the finite rule. The estimate itself also
holds for signed rounded weights; `centroidRule_positive_mass` checks when
the resulting rule is positive. Curvature and first moments are measured on
the actual cells and no precertified total quadrature error is assumed. -/
theorem centroidRule_integral_error
    (μ τ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (ν : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)]
    (hsplit : μ = τ + ∑ j, ν j) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (ht : Integrable f τ) (l r z q L e : ι → ℝ)
    (hz : ∀ j, z j ∈ Icc (l j) (r j))
    (hs : ∀ j, ∀ᵐ x ∂ν j, x ∈ Icc (l j) (r j))
    (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j, ∀ x ∈ Icc (l j) (r j), |iteratedDeriv 2 f x| ≤ L j)
    (he : ∀ j, |∫ x, x-z j ∂ν j| ≤ e j) :
    |((μ.real univ - ∑ j, q j) * f 0 + ∑ j, q j * f (z j)) - ∫ x, f x ∂μ| ≤
      (∑ j, ((ν j).real univ * L j * (r j-l j)^2/8 +
        (|deriv f (z j)| + (L j/2) * |l j+r j-2*z j|) * e j +
        |(ν j).real univ-q j| * |f (z j)-f 0|)) +
      ∫ x, |f x-f 0| ∂τ := by
  apply centroidRule_error_of_local_integral_bounds μ τ ν hsplit f ht _ z q
  · intro j
    exact centroidCell_integral_residual hf (hz j) (hs j) (hL0 j) (hL j) (he j)
  · intro j
    rw [← Measure.restrict_eq_self_of_ae_mem (hs j)]
    exact hf.continuous.continuousOn.integrableOn_compact isCompact_Icc

/-- With exact cell masses and exact first moments only curvature and the
true tail integral remain. The midpoint need not equal the centroid. -/
theorem centroidRule_exact_mass_and_centroids
    (μ τ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (ν : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)]
    (hsplit : μ = τ + ∑ j, ν j) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (ht : Integrable f τ) (l r z L : ι → ℝ)
    (hz : ∀ j, z j ∈ Icc (l j) (r j))
    (hs : ∀ j, ∀ᵐ x ∂ν j, x ∈ Icc (l j) (r j))
    (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j, ∀ x ∈ Icc (l j) (r j), |iteratedDeriv 2 f x| ≤ L j)
    (he : ∀ j, ∫ x, x-z j ∂ν j = 0) :
    |((μ.real univ - ∑ j, (ν j).real univ) * f 0 +
      ∑ j, (ν j).real univ * f (z j)) - ∫ x, f x ∂μ| ≤
      (∑ j, (ν j).real univ * L j * (r j-l j)^2/8) + ∫ x, |f x-f 0| ∂τ := by
  have h := centroidRule_integral_error μ τ ν hsplit f hf ht l r z
    (fun j => (ν j).real univ) L (fun _ => 0) hz hs hL0 hL
    (fun j => by rw [he j, abs_zero])
  simpa only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] using h

end QuantumAlgorithmResearch.GibbsParentHamiltonian
