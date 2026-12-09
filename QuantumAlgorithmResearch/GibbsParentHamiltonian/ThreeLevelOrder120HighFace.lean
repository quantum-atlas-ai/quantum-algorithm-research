import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighSourceTables
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighCoefficientTables
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling


/-!
# The actual order120 high collision face

The complete three-term source and both residual Bernstein reconstructions
are checked in the original full complex coordinate metric. All source
columns are attached directly to the actual Pauli operators; no
identity-order population coordinate conversion is assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120HighFace
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
open ThreeLevelPhysicalBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section

theorem collision_clockEnergy_kernel_actual (β S : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ S)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs
          (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
          (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0)) β) :=
  clockEnergy_eq_zero_iff_actualGibbs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 1 34 hβ
    (by norm_num) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_scaledStackBounds S hs) μ X


theorem collision_physicalTimeAverage_comparison (β S : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ S)
    (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
        (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
    34 * (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
        (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simpa using physicalTimeAverage_comparison Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 1 34
    hβ (by norm_num) (by norm_num) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_scaledStackBounds S hs) μ ν X

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.lower_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.upper_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceStack_actual
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_scaledStackBounds
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_clockEnergy_bounds
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_clockEnergy_comparison
#print axioms collision_clockEnergy_kernel_actual
#print axioms collision_physicalTimeAverage_comparison

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120HighFace
