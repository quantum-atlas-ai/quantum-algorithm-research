import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGram
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-!
Strict consumers for the complete source matrix. The input operator and all
fifteen coordinates are complex, the ordering is arbitrary, and the physical
conclusion uses the original scaledSource and stackSquare definitions.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeGramRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
open ThreeLevelScaledRealGauge Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource ThreeLevelFullCubeGram

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- This type pins the complete matrix size and complex scalar field. -/
example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) : Matrix (Fin 96) (Fin 15) ℂ := cubeStack σ z

/-- The polynomial action is valid even away from the compact physical cube. -/
example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (c d : ℂ) (Y : Operator 4)
    (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (k : Fin 6) (i j : Fin 4) :
    (cubeStack σ z *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z c d Y k i j := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceIndex_stackIndex, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.rowIndex_stackIndex, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.columnIndex_stackIndex] using
    cubeStack_fullCoordinates σ z c d Y hY (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j)

/-- No physical source-reconstruction premise is supplied by the consumer. -/
example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (c d : ℂ) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y)
    (k : Fin 6) (i j : Fin 4) :
    (cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s c d Y k i j := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceIndex_stackIndex, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.rowIndex_stackIndex, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.columnIndex_stackIndex] using
    cubeStack_actual σ S s hS hs c d Y hY (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j)

/-- Equality of matrices retains all complex off-diagonal Gram entries. -/
example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s) :
    (cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s))ᴴ * cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) =
      (scaledGradientStack σ S s)ᴴ * scaledGradientStack σ S s :=
  cubeGram_cubePoint σ S s hS hs

/-- This is the original physical energy, on the actual complex fast space. -/
example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (c d : ℂ) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic
      ((cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s))ᴴ * cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s))
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s c d Y :=
  cubeGram_fullCoordinates σ S s hS hs c d Y hY

/-- The unchanged mass is the full nonorthonormal metric, not an identity matrix. -/
example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c d : ℂ) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) =
      Complex.normSq c + Complex.normSq d + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_fullCoordinates_quadratic σ c d Y hY

#print axioms cubeStack_fullCoordinates
#print axioms cubeGram_fullCoordinates_source
#print axioms cubeStack_actual
#print axioms cubeGram_cubePoint
#print axioms cubeGram_fullCoordinates

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeGramRegression
