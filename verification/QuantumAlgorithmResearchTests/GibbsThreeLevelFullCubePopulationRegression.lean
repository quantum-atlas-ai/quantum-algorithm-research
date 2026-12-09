import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePopulation
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFaces
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionPopulationBounds
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation


/-!
Strict consumers retain both physical population columns, all six orderings,
all complex coordinates, and the original one-twelfth source normalization.
The relaxed-cube counterexample checks the essential physical restriction.
-/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubePopulationRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
open ThreeLevelFullCubePopulation ThreeLevelFullCubeGram ThreeLevelFullCubeFaces
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem actual_edge_gram (i j : Fin 3) :
    (∑ k : Fin 6, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (![Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1,
         Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 1 2,
         Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2] i)
      (![Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1,
         Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 1 2,
         Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2] j)) =
      if i = j then ((![52/9,20/9,532/81] i : ℝ) : ℂ) else 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.baseEdge_gram i j

theorem complete_physical_population_formula (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (c d : ℂ) :
    (∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.columnOne σ S s k + d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.columnTwo σ S s k)) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.orderedWeight σ 0 * Complex.normSq c + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.orderedWeight σ 1 * Complex.normSq d +
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.orderedWeight σ 2 * Complex.normSq
        (((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.mixedWeight S s : ℝ) : ℂ)*c +
         ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain S * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.mixedWeight S s : ℝ) : ℂ)*d) := by
  simpa [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.firstCross,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.secondCross] using Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.population_stack_formula σ S s hS hs c d

theorem arbitrary_complex_population_bound (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s c d 0 ≤ 20 * (Complex.normSq c + Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.population_stack_le_twenty σ S s hS hs c d

theorem original_normalized_six_source_bound (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (X : Operator 4) (hf : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0) :
    (1/12 : ℝ) * (∑ k : Fin 6,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k X)) ≤
      (5/3 : ℝ) *
        (Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.firstCoordinate σ S X) +
         Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.secondCoordinate σ s X) +
         Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X)) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.population_energy_le_five_thirds σ S s hS hs X hf

theorem no_external_population_premise (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (X : Operator 4) (hf : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ (5/3 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.population_energy_le_five_thirds σ S s hS hs X hf

theorem nonreal_coordinates (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s (2+3*Complex.I) (-5+7*Complex.I) 0 ≤
      20 * (Complex.normSq (2+3*Complex.I) + Complex.normSq (-5+7*Complex.I)) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.population_stack_le_twenty σ S s hS hs _ _

theorem scalar_intersection (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ 0 0 c d 0 ≤ 20 * (Complex.normSq c + Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.population_stack_le_twenty σ 0 0 (by norm_num) (by norm_num) c d

theorem relaxed_cube_requires_physical_gain_restriction :
    40 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic
      (cubeGram (Equiv.refl (Fin 3)) (highFacePoint 0 1)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates 1 1 0) := by
  rw [cubeGram_high012]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionPopulationBounds.relaxed_high_population_counterexample

#print axioms actual_edge_gram
#print axioms complete_physical_population_formula
#print axioms arbitrary_complex_population_bound
#print axioms original_normalized_six_source_bound
#print axioms no_external_population_premise
#print axioms nonreal_coordinates
#print axioms scalar_intersection
#print axioms relaxed_cube_requires_physical_gain_restriction
end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubePopulationRegression
