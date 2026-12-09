import QuantumAlgorithmResearch.GibbsParentHamiltonian.CentroidRuleAssembly
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set
open scoped BigOperators
open QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Nonunit total mass (2), a rounded cell weight (1/2), a genuine tail, and
an arbitrary constant shift. Both rounding and tail errors contribute one. -/
example (c : ℝ) :
    |((2 - 1 / 2 : ℝ) * c + (1 / 2 : ℝ) * (2 + c)) -
      ∫ x : ℝ, x+c ∂(Measure.dirac (1:ℝ) + Measure.dirac (2:ℝ))| =
      |(1 : ℝ) - 1/2| * |(2+c)-c| + ∫ x : ℝ, |(x+c)-c| ∂Measure.dirac (1:ℝ) := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp only [integral_dirac, add_sub_cancel_right]
  have h : ((2 - 1/2 : ℝ) * c + (1/2 : ℝ) * (2+c)) - ((1+c)+(2+c)) = -2 := by ring
  rw [h]
  norm_num

/-- A direct consumer of the exact-mass assembly with zero tail. No complete
quadrature comparison, derivative estimate outside the cells, or unit-mass
hypothesis occurs in its inputs. -/
example {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ν : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)]
    (hsplit : μ = ∑ j, ν j) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (l r z L : ι → ℝ) (hz : ∀ j, z j ∈ Icc (l j) (r j))
    (hs : ∀ j, ∀ᵐ x ∂ν j, x ∈ Icc (l j) (r j)) (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j, ∀ x ∈ Icc (l j) (r j), |iteratedDeriv 2 f x| ≤ L j)
    (he : ∀ j, ∫ x, x-z j ∂ν j = 0) :
    |((μ.real univ - ∑ j, (ν j).real univ) * f 0 + ∑ j, (ν j).real univ * f (z j)) -
      ∫ x, f x ∂μ| ≤ ∑ j, (ν j).real univ * L j * (r j-l j)^2/8 := by
  have h := centroidRule_exact_mass_and_centroids μ 0 ν (by simpa only [zero_add] using hsplit)
    f hf integrable_zero_measure l r z L hz hs hL0 hL he
  simpa only [integral_zero_measure, add_zero] using h

#print axioms centroidRule_positive_mass
#print axioms centroidRule_integral_error
#print axioms centroidRule_exact_mass_and_centroids
