import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionGap
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-!
# Physical collision relabeling of unit inputs and attained clock minima

Coincident-level permutations preserve the actual Hamiltonian. The normalized
Gibbs root, the full complex orthogonal unit sphere, and the original clock
energy are therefore identical. These equalities transport attained minima
without assuming equality of any raw population coordinate metric.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalCollisionTransport
open ThreeLevelInvariant ThreeLevelPhysicalRayleighGap
open ThreeLevelCollisionRelabeling

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem physicalGibbsRoot_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) :
    physicalGibbsRoot (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s = physicalGibbsRoot σ β 0 s :=
  physicalGibbsRoot_eq_of_spectralHamiltonian_eq _ _ β 0 s 0 s
    (spectralHamiltonian_lowSwap σ β s)

theorem physicalUnitInputs_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) :
    physicalUnitInputs (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s = physicalUnitInputs σ β 0 s := by
  simp only [physicalUnitInputs, physicalGibbsRoot_lowSwap]

theorem physicalClockEnergy_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ)
    (μ : Measure ℝ) (X : Operator 4) :
    physicalClockEnergy (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s μ X = physicalClockEnergy σ β 0 s μ X := by
  simp only [physicalClockEnergy, spectralHamiltonian_lowSwap]

theorem physicalGibbsRoot_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) :
    physicalGibbsRoot (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 = physicalGibbsRoot σ β S 0 :=
  physicalGibbsRoot_eq_of_spectralHamiltonian_eq _ _ β S 0 S 0
    (spectralHamiltonian_highSwap σ β S)

theorem physicalUnitInputs_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) :
    physicalUnitInputs (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 = physicalUnitInputs σ β S 0 := by
  simp only [physicalUnitInputs, physicalGibbsRoot_highSwap]

theorem physicalClockEnergy_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ)
    (μ : Measure ℝ) (X : Operator 4) :
    physicalClockEnergy (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 μ X = physicalClockEnergy σ β S 0 μ X := by
  simp only [physicalClockEnergy, spectralHamiltonian_highSwap]

def PhysicalClockMinimumAttained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (μ : Measure ℝ) : Prop :=
  ∃ X ∈ physicalUnitInputs σ β S s,
    physicalClockGap σ β S s μ = physicalClockEnergy σ β S s μ X ∧
      ∀ Y ∈ physicalUnitInputs σ β S s,
        physicalClockEnergy σ β S s μ X ≤ physicalClockEnergy σ β S s μ Y

theorem physicalClockMinimumAttained_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (μ : Measure ℝ) :
    PhysicalClockMinimumAttained (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s μ ↔
      PhysicalClockMinimumAttained σ β 0 s μ := by
  simp only [PhysicalClockMinimumAttained, physicalUnitInputs_lowSwap,
    physicalClockEnergy_lowSwap, ThreeLevelCollisionGap.physicalClockGap_lowSwap]

theorem physicalClockMinimumAttained_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (μ : Measure ℝ) :
    PhysicalClockMinimumAttained (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 μ ↔
      PhysicalClockMinimumAttained σ β S 0 μ := by
  simp only [PhysicalClockMinimumAttained, physicalUnitInputs_highSwap,
    physicalClockEnergy_highSwap, ThreeLevelCollisionGap.physicalClockGap_highSwap]

#print axioms physicalGibbsRoot_lowSwap
#print axioms physicalClockEnergy_lowSwap
#print axioms physicalClockMinimumAttained_lowSwap
#print axioms physicalGibbsRoot_highSwap
#print axioms physicalClockEnergy_highSwap
#print axioms physicalClockMinimumAttained_highSwap

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalCollisionTransport
