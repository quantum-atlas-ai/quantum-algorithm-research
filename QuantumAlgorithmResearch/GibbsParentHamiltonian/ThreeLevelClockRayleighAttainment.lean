import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalRayleighGap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


/-!
# Attainment of the actual probability-clock Rayleigh infimum

The actual energy is continuous in the complete complex operator input.
A locally constant integrable dominator follows from the time-invariant
mass upper bound, so no clock support or moment bound is required.
Compactness then gives an attained clock Rayleigh infimum. No averaged
parent matrix or spectral identification is introduced.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory Filter
open scoped BigOperators ComplexOrder MatrixOrder Topology

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockRayleighAttainment
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open ThreeLevelPhysicalRayleighGap

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

noncomputable section

theorem physicalClockEnergy_continuous (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (physicalClockEnergy σ β S s μ) := by
  have he : physicalClockEnergy σ β S s μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ :=
    funext (physicalClockEnergy_eq σ β S s hβ μ)
  rw [he]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockEnergy_continuous σ β S s m B hcert μ

/-- Attainment for the original normalized sources, normalized physical Gibbs
square root, and the physical time argument minus t. -/
theorem physicalClockGap_attained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs σ β S s,
      physicalClockGap σ β S s μ = physicalClockEnergy σ β S s μ X ∧
        ∀ Y ∈ physicalUnitInputs σ β S s,
          physicalClockEnergy σ β S s μ X ≤ physicalClockEnergy σ β S s μ Y := by
  simpa only [physicalUnitInputs_eq σ β S s hβ, physicalClockGap_eq σ β S s hβ,
    physicalClockEnergy_eq σ β S s hβ] using
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockGap_attained σ β S s m B hcert μ

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.timeConjugation_input_continuous
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockEnergy_continuous
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockGap_attained
#print axioms physicalClockEnergy_continuous
#print axioms physicalClockGap_attained

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockRayleighAttainment
