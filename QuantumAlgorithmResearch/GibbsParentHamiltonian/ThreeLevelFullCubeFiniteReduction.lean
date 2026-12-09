import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeBernstein
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeElevation
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCertificate
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionCoverage
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound


/-!
# The explicit remaining finite obligations for the full cube

The nine actual source pieces define all base Bernstein coefficients internally.
Exact tensor elevation gives the four selective lower degree patterns used for
the six energy orders. The matrix reconstruction obligations are discharged;
only positivity of these explicitly defined complex matrices remains an input.
The 10860 occurrences are not asserted positive, deduplicated, or identical to
external integer witnesses by this module.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFiniteReduction

open ThreeLevelInvariant ThreeLevelFullCubeGram
open ThreeLevelFullCubeBernstein ThreeLevelFullCubeElevation
open ThreeLevelFullCubeCertificate ThreeLevelPhysicalRayleighGap
open ThreeLevelCollisionRelabeling

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
noncomputable section

/-- Base, first adjacent gain elevation, order120, and order210 patterns. -/
def degreePattern (t : Fin 4) : Fin 5 → ℕ :=
  ![![4,4,2,2,2], ![4,4,3,2,2], ![4,6,2,3,2], ![4,9,2,3,3]] t

def patternElevation (t : Fin 4) (k : Fin 5) :
    AxisElevation (gramDegree k) (degreePattern t k) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) t
  all_goals
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (fun i => Fin.elim0 i))))) k
  all_goals
    first | exact AxisElevation.identity _ | exact raiseTwoToThree |
      exact raiseFourToSix | exact raiseFourToNine

/-- The classification reads the actual ordered projector labels. -/
def lowerPattern (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) : Fin 4 :=
  if σ 0 = 0 then 1
  else if σ 0 = 1 ∧ σ 1 = 2 then 2
  else if σ 0 = 2 ∧ σ 1 = 1 then 3
  else 0

def lowerDegree (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) : Fin 5 → ℕ := degreePattern (lowerPattern σ)

theorem lowerPattern_order012 : lowerPattern (Equiv.refl (Fin 3)) = 1 := by
  simp [lowerPattern]

theorem lowerPattern_order021 : lowerPattern Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 = 1 := by
  simp [lowerPattern, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021_apply]

theorem lowerPattern_order102 : lowerPattern Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 = 0 := by
  simp [lowerPattern, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102_apply]

theorem lowerPattern_order120 : lowerPattern Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 = 2 := by
  simp [lowerPattern, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_apply]

theorem lowerPattern_order201 : lowerPattern Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 = 0 := by
  simp [lowerPattern, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201_apply]

theorem lowerPattern_order210 : lowerPattern Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 = 3 := by
  simp [lowerPattern, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210_apply]

/-- The elevated lower coefficients keep the actual full15-dimensional metric. -/
def lowerCoefficient (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ) → Matrix (Fin 15) (Fin 15) ℂ :=
  elevate gramDegree (lowerDegree σ) (patternElevation (lowerPattern σ))
    (fun i => cubeCoefficient σ i - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric)

def upperCoefficient (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (B : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree → Matrix (Fin 15) (Fin 15) ℂ :=
  fun i => B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeCoefficient σ i

theorem lowerCoefficient_eq_elevatedGram (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m : ℝ)
    (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ)) :
    lowerCoefficient σ m i =
      elevate gramDegree (lowerDegree σ) (patternElevation (lowerPattern σ))
        (cubeCoefficient σ) i - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric :=
  elevate_lower_residual gramDegree (lowerDegree σ) (patternElevation (lowerPattern σ))
    (cubeCoefficient σ) Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric m i

theorem lower_reconstruction (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m : ℝ) (z : Fin 5 → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue (lowerDegree σ) (lowerCoefficient σ m) z =
      cubeGram σ z - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric := by
  have h := matrixValue_elevate gramDegree (degreePattern (lowerPattern σ))
    (patternElevation (lowerPattern σ))
    (fun i => cubeCoefficient σ i - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric) z
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_sub, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_const gramDegree (m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric) hz,
    matrixValue_cubeCoefficient] at h
  simpa only [lowerCoefficient, lowerDegree] using! h

theorem upper_reconstruction (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (B : ℝ) (z : Fin 5 → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue gramDegree (upperCoefficient σ B) z =
      B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram σ z := by
  change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue gramDegree (fun i => B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeCoefficient σ i) z = _
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_sub, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_const gramDegree (B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric) hz,
    matrixValue_cubeCoefficient]

/-- All analytic, source, chart, metric and reconstruction obligations are internal.
Only the two explicit finite positivity families are supplied by the caller. -/
def certificateOfFinitePSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (hL : ∀ i, (lowerCoefficient σ m i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ B i).PosSemidef) :
    ResidualCertificate σ m B where
  lowerDegree := lowerDegree σ
  upperDegree := gramDegree
  lowerCoeff := lowerCoefficient σ m
  upperCoeff := upperCoefficient σ B
  lower_positive := hL
  upper_positive := hU
  lower_reconstruction := lower_reconstruction σ m
  upper_reconstruction := upper_reconstruction σ B

theorem scaledStackBounds_of_finite_PSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ m i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ B i).PosSemidef) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B :=
  (certificateOfFinitePSD σ m B hL hU).scaledStackBounds σ m B S s hS hs

/-- Probability clocks are arbitrary measures; the spectral beta may be zero. -/
theorem clockEnergy_comparison_of_finite_PSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X := by
  simpa only [div_one] using
    (certificateOfFinitePSD σ 1 34 hL hU).clockEnergy_comparison
      σ 1 34 β S s (by norm_num) (by norm_num) hS hs μ ν X

/-- The conditional physical interval uses the actual normalized Gibbs complement. -/
theorem physicalGap_interval_of_finite_PSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (34 * physicalPlainGap σ β S s) (16/15) :=
  (certificateOfFinitePSD σ 1 34 hL hU).physicalGap_interval
    σ 34 β S s hβ (by norm_num) hS hs μ

theorem physical_kernel_of_finite_PSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β S s μ X = 0 ↔
      ∃ c : ℂ, X = c • physicalGibbsRoot σ β S s :=
  (certificateOfFinitePSD σ 1 34 hL hU).physicalClockEnergy_eq_zero_iff
    σ 1 34 β S s hβ (by norm_num) hS hs μ X

/-- Occurrence counts concern complete15 by15 matrices, before deduplication. -/
theorem coefficient_count (t : Fin 4) :
    Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (degreePattern t)) = ![675,900,1260,2400] t := by
  fin_cases t <;>
    norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex, degreePattern, Fintype.card_pi, Fin.prod_univ_succ]

theorem upper_coefficient_count :
    Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) = 675 := by
  norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex, gramDegree, Fintype.card_pi, Fin.prod_univ_succ]

def orderedPermutations : Fin 6 → Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm :=
  ![Equiv.refl (Fin 3), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210]

theorem orderedPermutations_complete (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) :
    ∃ i : Fin 6, orderedPermutations i = σ := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with h | h | h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨4, h.symm⟩
  · exact ⟨3, h.symm⟩
  · exact ⟨5, h.symm⟩

/-- The six lower grids and six upper grids account for10860 occurrences.
This count alone certifies no coefficient positive. -/
theorem total_coefficient_occurrences :
    (∑ i : Fin 6,
      (Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree (orderedPermutations i))) +
        Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree))) = 10860 := by
  have hc (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) : Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ)) =
      ![675,900,1260,2400] (lowerPattern σ) := coefficient_count (lowerPattern σ)
  simp only [hc, upper_coefficient_count]
  norm_num [orderedPermutations, Fin.sum_univ_succ, lowerPattern_order012,
    lowerPattern_order021, lowerPattern_order102, lowerPattern_order120,
    lowerPattern_order201, lowerPattern_order210]

#print axioms patternElevation
#print axioms lower_reconstruction
#print axioms upper_reconstruction
#print axioms certificateOfFinitePSD
#print axioms scaledStackBounds_of_finite_PSD
#print axioms clockEnergy_comparison_of_finite_PSD
#print axioms physicalGap_interval_of_finite_PSD
#print axioms physical_kernel_of_finite_PSD
#print axioms total_coefficient_occurrences

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFiniteReduction
