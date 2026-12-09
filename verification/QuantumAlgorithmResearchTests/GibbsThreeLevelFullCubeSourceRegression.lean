import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm


/-!
Strict consumers of the full complex polynomial source. These statements keep
the original Gaussian source, its two thermal conjugations, both rescaled
population seeds, and the physical one-twelfth energy normalization literal.
No consumer assumes that an arbitrary operator is in the fast space.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeSourceRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian

open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- The original six complex Pauli sources enter both physical thermal legs. -/
theorem original_two_thermal_legs (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpWeights (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i)) *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k *
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i))⁻¹) ∧
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatWeights (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i))⁻¹) *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k *
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i)) :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpFilter_cubePoint σ S s hS hs _, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatFilter_cubePoint σ S s hS hs _⟩

/-- Row and column thermal directions are checked as coefficients, not merely
through a shared definition of the resulting operator. -/
theorem opposite_thermal_directions (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (i j : Fin 3) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpWeights (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) i j =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i) *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s j) *
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s j))⁻¹ ∧
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatWeights (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i))⁻¹ *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s j) *
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s j) := by
  constructor
  · exact congrFun (congrFun (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpWeights_cubePoint S s hS hs) i) j
  · exact congrFun (congrFun (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatWeights_cubePoint S s hS hs) i) j

theorem every_complex_operator (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (k : Fin 6) (Y : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) k Y =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient σ (fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s i))
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource_cubePoint σ S s hS hs k Y

/-- Both columns are connected to their original scaled actual source seeds. -/
theorem actual_population_columns (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstColumn σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) k =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S)⁻¹ • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 1 + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.halfAmplitude s • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 2) ∧
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondColumn σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) k =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s)⁻¹ • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 2) :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstColumn_cubePoint σ S s hs k, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondColumn_cubePoint σ S s hS k⟩

/-- The target is the literal original scaled source, with no reconstruction
hypothesis and no externally supplied source or energy function. -/
theorem complete_actual_scaled_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (c d : ℂ) (Y : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) c d Y k =
      c • ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S)⁻¹ •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne σ s)) +
      d • ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s)⁻¹ •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo σ)) +
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource_cubePoint σ S s hS hs c d Y k

theorem nonreal_population_inputs (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (X Y : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) Complex.I (1+Complex.I)
      (X+Complex.I • Y) k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s Complex.I (1+Complex.I) (X+Complex.I • Y) k :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource_cubePoint σ S s hS hs _ _ _ k

/-- Actual decomposition coordinates reconstruct the unscaled physical source. -/
theorem complete_actual_unscaled_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (X : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.firstCoordinate σ S X)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.secondCoordinate σ s X) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X) k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k X := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource_cubePoint σ S s hS hs]
  exact (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_eq_scaledSource σ S s k X).symm

/-- The polynomial source preserves the original physical factor `1/12`. -/
theorem actual_one_twelfth_mass (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X = (1/12 : ℝ) * ∑ k : Fin 6,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.firstCoordinate σ S X)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.secondCoordinate σ s X) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X) k) := by
  simp_rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource_cubePoint σ S s hS hs]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy_eq_scaled σ S s X

theorem full_complex_finite_linearity {ι : Type*} [Fintype ι]
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (k : Fin 6) (v : ι → ℂ) (X : ι → Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ z k (∑ j, v j • X j) = ∑ j, v j • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ z k (X j) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource_sum σ z k v X

#print axioms original_two_thermal_legs
#print axioms opposite_thermal_directions
#print axioms every_complex_operator
#print axioms actual_population_columns
#print axioms complete_actual_scaled_source
#print axioms nonreal_population_inputs
#print axioms complete_actual_unscaled_source
#print axioms actual_one_twelfth_mass
#print axioms full_complex_finite_linearity

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeSourceRegression
