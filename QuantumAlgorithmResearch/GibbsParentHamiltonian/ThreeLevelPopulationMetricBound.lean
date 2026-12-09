import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalRayleighGap
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound

/-!
# Explicit Hilbert--Schmidt population metric and gap floors

The two actual population seeds have a uniformly bounded Gram trace because
the original projectors have ranks 2,1,1 and the upper spacing is nonnegative.
Orthogonal centering is a contraction for the actual Hilbert--Schmidt form.
The intrinsic population Rayleigh minimum therefore has an explicit positive
amplitude floor. An actual lower stack certificate transfers that floor to the
full complex plain and probability-clock Rayleigh infima, with the original
physical normalization of one twelfth.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPopulationMetricBound
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open ThreeLevelPhysicalRayleighGap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
theorem physicalPlainGap_lower_explicit (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hβ : β ≠ 0) (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ β S s := by
  rw [physicalPlainGap_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.plainGap_lower_explicit σ S s B hs hcert

theorem physicalClockGap_lower_explicit (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hβ : β ≠ 0) (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalClockGap σ β S s μ := by
  rw [physicalClockGap_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.clockGap_lower_explicit σ β S s B hs hcert μ

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.hsSquare_center_le
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.hsSquare_seedCombination_le_five
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.population_hsSquare_le_five
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_pos
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.populationMinimum_lower_explicit
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.invariantMass_lower_explicit
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.plainGap_lower_explicit
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.clockGap_lower_explicit
#print axioms physicalPlainGap_lower_explicit
#print axioms physicalClockGap_lower_explicit

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPopulationMetricBound
