import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPopulationMetricBound
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrderCoordinates
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling


/-!
# The sharper order201 Hilbert--Schmidt population metric

The actual ordered seed ranks are 2 and 1. A weighted complex Young inequality
bounds their whole Gram by 7/2, and actual Gibbs-orthogonal centering contracts
the Hilbert--Schmidt form. This improves the explicit normalized Rayleigh floor
to gapScale/42 whenever the actual full-source lower certificate is supplied.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201MetricBound
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open ThreeLevelPhysicalRayleighGap ThreeLevelPopulationMetricBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section

theorem physicalPlainGap_lower_explicit (β S s B : ℝ)
    (hβ : β ≠ 0) (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s 1 B) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 42 ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S s := by
  rw [physicalPlainGap_eq Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.plainGap_lower_explicit S s B hs hcert

theorem physicalClockGap_lower_explicit (β S s B : ℝ)
    (hβ : β ≠ 0) (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s 1 B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 42 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S s μ := by
  rw [physicalClockGap_eq Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.clockGap_lower_explicit β S s B hs hcert μ

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.hsSquare_seedCombination_order201
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.hsSquare_seedCombination_le_seven_halves
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.population_hsSquare_le_seven_halves
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.populationMinimum_lower_explicit
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.invariantMass_lower_explicit
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.plainGap_lower_explicit
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.clockGap_lower_explicit
#print axioms physicalPlainGap_lower_explicit
#print axioms physicalClockGap_lower_explicit

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201MetricBound
