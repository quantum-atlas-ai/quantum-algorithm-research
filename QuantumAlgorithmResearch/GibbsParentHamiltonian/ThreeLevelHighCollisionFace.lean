import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionSourceTables
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionCoefficientTables
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace


/-!
# The actual order012 high-cluster collision face

The s=0 source reduction retains both Gaussian thermal legs, all six original
sources and the full 15-complex-coordinate chart. The lower degree-(4,3) and
upper degree-(4,2) tensor Bernstein identities connect all 35 residual
occurrences to concrete kernel-checked positive coefficients. Actual source
and metric reconstruction discharge the scaled-stack premise and give the
original normalized physical clock bounds. The source formulas hold for all
permutations; the finite positivity result here is only for order012.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
open ThreeLevelInvariant

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

noncomputable section

open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
  (polynomialStack gramPieces coefficientWeight coefficientForm faceMatrixValue
   faceMatrixValue_sub faceMatrixValue_const faceMatrixValue_gram faceMatrixValue_posSemidef)

open ThreeLevelPhysicalBridge

theorem collision_clockEnergy_kernel_actual (β S : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ S)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β S 0 μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs
          (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
          (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0)) β) :=
  clockEnergy_eq_zero_iff_actualGibbs (Equiv.refl (Fin 3)) β S 0 1 34 hβ
    (by norm_num) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hs) μ X


theorem collision_physicalTimeAverage_comparison (β S : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ S)
    (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
        (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
    34 * (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
        (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simpa using physicalTimeAverage_comparison (Equiv.refl (Fin 3)) β S 0 1 34
    hβ (by norm_num) (by norm_num) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hs) μ ν X

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.actualGradient_collision_face
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.lowerCoefficientWeight_eq_rational
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.lower_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.upper_reconstruction
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceStack_actual
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_clockEnergy_bounds
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_clockEnergy_comparison
#print axioms collision_clockEnergy_kernel_actual
#print axioms collision_physicalTimeAverage_comparison

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
