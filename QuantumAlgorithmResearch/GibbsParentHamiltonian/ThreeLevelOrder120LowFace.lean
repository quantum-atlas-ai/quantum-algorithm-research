import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowCoefficientTables
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling


/-!
# The actual order120 low collision face

The complete three-term source and both residual Bernstein reconstructions
are checked in the original full complex coordinate metric. All source
columns are attached directly to the actual Pauli operators; no
identity-order population coordinate conversion is assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120LowFace
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace
open ThreeLevelPhysicalBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section

theorem collision_clockEnergy_kernel_actual (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs
          (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
          (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s)) β) :=
  clockEnergy_eq_zero_iff_actualGibbs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s 1 34 hβ
    (by norm_num) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_scaledStackBounds s hs) μ X


theorem collision_physicalTimeAverage_comparison (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
        (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
    34 * (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
        (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simpa using physicalTimeAverage_comparison Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s 1 34
    hβ (by norm_num) (by norm_num) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_scaledStackBounds s hs) μ ν X

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.lower_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.upper_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceStack_actual
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_scaledStackBounds
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_clockEnergy_bounds
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_clockEnergy_comparison
#print axioms collision_clockEnergy_kernel_actual
#print axioms collision_physicalTimeAverage_comparison

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120LowFace
