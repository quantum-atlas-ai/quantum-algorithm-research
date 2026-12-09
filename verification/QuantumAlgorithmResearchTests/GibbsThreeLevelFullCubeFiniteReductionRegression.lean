import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFiniteReduction
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound


/-!
Strict consumers whose only remaining matrix assumptions are the explicitly
defined finite coefficient positivity families. Source reconstruction,
coordinate mass, degree elevation and Bernstein identities are not hypotheses.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeFiniteReductionRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein
open ThreeLevelFullCubeGram ThreeLevelFullCubeBernstein ThreeLevelFullCubeCertificate
open ThreeLevelFullCubeFiniteReduction ThreeLevelPhysicalRayleighGap ThreeLevelPhysicalBridge
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner ThreeLevelCollisionRelabeling Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201 Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem six_order_degree_schedule :
    lowerDegree (Equiv.refl (Fin 3)) = ![4,4,3,2,2] ∧
    lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 = ![4,4,3,2,2] ∧
    lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 = ![4,4,2,2,2] ∧
    lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 = ![4,6,2,3,2] ∧
    lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 = ![4,4,2,2,2] ∧
    lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 = ![4,9,2,3,3] := by
  simp only [lowerDegree, lowerPattern_order012, lowerPattern_order021,
    lowerPattern_order102, lowerPattern_order120, lowerPattern_order201,
    lowerPattern_order210, degreePattern]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem complete_order_and_occurrence_accounting :
    (∀ σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm, ∃ i : Fin 6, orderedPermutations i = σ) ∧
      (∑ i : Fin 6,
        (Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree (orderedPermutations i))) +
          Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree))) = 10860 :=
  ⟨orderedPermutations_complete, total_coefficient_occurrences⟩

theorem finite_psd_controls_actual_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (c d : ℂ) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s c d Y ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s c d Y ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y := by
  simpa only [one_mul] using
    scaledStackBounds_of_finite_PSD σ 1 34 S s hS hs hL hU c d Y hY

theorem physical_one_twelfth (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef) (X : Operator 4) :
    (1/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ (34/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  (certificateOfFinitePSD σ 1 34 hL hU).plainEnergy_bounds σ 1 34 S s hS hs X

theorem beta_zero_probability_clocks (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 0 S s ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 0 S s μ X :=
  clockEnergy_comparison_of_finite_PSD σ 0 S s hS hs hL hU μ ν X

theorem original_physical_gibbs_kernel (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β S s μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
          (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β) :=
  physical_kernel_of_finite_PSD σ β S s hβ hS hs hL hU μ X

theorem actual_physical_infimum_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (34 * physicalPlainGap σ β S s) (16/15) :=
  physicalGap_interval_of_finite_PSD σ β S s hβ hS hs hL hU μ

/-- The canonical residual corner is computed without any positivity premise. -/
theorem actual_scalar_corner_coefficients (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ) :
    lowerCoefficient σ m (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree σ)) =
        cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric ∧
    upperCoefficient σ B (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree) =
        B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) := by
  have hz := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_mem_Icc (s := 0) (t := 0) (by norm_num) (by norm_num)
  have hL := lower_reconstruction σ m (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) hz
  have hU := upper_reconstruction σ B (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) hz
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_zero_spacings] at hL hU
  exact ⟨hL, hU⟩

#print axioms six_order_degree_schedule
#print axioms complete_order_and_occurrence_accounting
#print axioms finite_psd_controls_actual_source
#print axioms physical_one_twelfth
#print axioms beta_zero_probability_clocks
#print axioms original_physical_gibbs_kernel
#print axioms actual_physical_infimum_interval
#print axioms actual_scalar_corner_coefficients

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeFiniteReductionRegression
