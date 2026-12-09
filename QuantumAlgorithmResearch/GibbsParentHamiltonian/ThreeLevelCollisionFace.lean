import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionSourceTables
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace


/-!
# The actual order012 collision face

The S=0 source reduction retains both Gaussian thermal legs, all six original
sources and the full15complex coordinate chart. A degree(4,2) tensor Bernstein
identity connects every residual occurrence to a concrete kernel-checked
positive coefficient. The actual source and metric bridges discharge the
scaled-stack certificate and yield the original normalized physical clock
bounds. Source formulas are permutation-uniform; this finite PSD certificate
is for order012 and makes no claim for the full five-variable cube.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace
open ThreeLevelInvariant

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

noncomputable section

variable {n : Type*}

variable {m : Type*} [Fintype m]

open ThreeLevelPhysicalBridge

theorem collision_clockEnergy_kernel_actual (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β 0 s μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs
          (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
          (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s)) β) :=
  clockEnergy_eq_zero_iff_actualGibbs (Equiv.refl (Fin 3)) β 0 s 1 34 hβ
    (by norm_num) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ X


theorem collision_physicalTimeAverage_comparison (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
        (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
    34 * (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
        (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simpa using physicalTimeAverage_comparison (Equiv.refl (Fin 3)) β 0 s 1 34
    hβ (by norm_num) (by norm_num) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ ν X

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.actualGradient_collision_face
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.coefficientWeight_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.lower_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.upper_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceStack_actual
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_clockEnergy_bounds
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_clockEnergy_comparison
#print axioms collision_clockEnergy_kernel_actual
#print axioms collision_physicalTimeAverage_comparison

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace
