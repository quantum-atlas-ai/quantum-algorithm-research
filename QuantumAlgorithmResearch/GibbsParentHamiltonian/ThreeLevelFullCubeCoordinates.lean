import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGram
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-!
# Every complex coordinate vector has an actual fast-input representative

The first two entries are the population coefficients; the remaining thirteen
entries reconstruct a true fast operator for every spectral ordering. This
makes the fullCoordinates chart onto the entire complex fifteen-coordinate
space, and transports the complete cube source, Gram, and reference metric to
arbitrary complex vectors. It also gives matrix extensionality from action on
actual fullCoordinates inputs, retaining every complex matrix entry.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoordinates
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant

open ThreeLevelScaledRealGauge ThreeLevelRealStructure
open ThreeLevelFullCubeGram

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
noncomputable section

/-- Keep the thirteen fast coefficients and zero the two population entries. -/
def fastVector (u : Fin 15 → ℂ) : Fin 15 → ℂ :=
  fun j => if j = 0 then 0 else if j = 1 then 0 else u j

theorem fastVector_zero (u : Fin 15 → ℂ) : fastVector u 0 = 0 := by
  simp [fastVector]

theorem fastVector_one (u : Fin 15 → ℂ) : fastVector u 1 = 0 := by
  simp [fastVector]

theorem fastVector_apply_of_ne (u : Fin 15 → ℂ) (j : Fin 15)
    (h0 : j ≠ 0) (h1 : j ≠ 1) : fastVector u j = u j := by
  simp [fastVector, h0, h1]

/-- The original literal fast chart supplies an actual complex operator. -/
def coordinateInput (u : Fin 15 → ℂ) : Operator 4 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (fastVector u)

def splitCoordinates (u : Fin 15 → ℂ) : ℂ × ℂ × Operator 4 :=
  (u 0, u 1, coordinateInput u)

theorem coordinateInput_isFast (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ (coordinateInput u) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.literalCombination_isFast σ (fastVector u) (fastVector_zero u) (fastVector_one u)

theorem fastCoordinates_coordinateInput (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates (coordinateInput u) = fastVector u :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_literalCombination (fastVector u) (fastVector_zero u) (fastVector_one u)

/-- Exact surjectivity of the full complex chart, with a concrete inverse. -/
theorem fullCoordinates_coordinateInput (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates (u 0) (u 1) (coordinateInput u) = u := by
  unfold Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates
  rw [fastCoordinates_coordinateInput]
  funext j
  by_cases h0 : j = 0
  · subst j
    simp [fastVector]
  · by_cases h1 : j = 1
    · subst j
      simp [fastVector]
    · simp [fastVector, h0, h1]

theorem splitCoordinates_reconstruction (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates (splitCoordinates u).1 (splitCoordinates u).2.1
      (splitCoordinates u).2.2 = u :=
  fullCoordinates_coordinateInput u

theorem fullCoordinates_surjective (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (u : Fin 15 → ℂ) :
    ∃ (c d : ℂ) (Y : Operator 4), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y = u :=
  ⟨u 0, u 1, coordinateInput u, coordinateInput_isFast σ u,
    fullCoordinates_coordinateInput u⟩

/-- The complete polynomial stack acts on every complex fifteen-vector. -/
theorem cubeStack_allCoordinates (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ)
    (u : Fin 15 → ℂ) (a : Fin 96) :
    (cubeStack σ z *ᵥ u) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z (u 0) (u 1) (coordinateInput u)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) := by
  simpa only [fullCoordinates_coordinateInput] using
    cubeStack_fullCoordinates σ z (u 0) (u 1) (coordinateInput u)
      (coordinateInput_isFast σ u) a

theorem cubeGram_allCoordinates_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ)
    (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram σ z) u =
      ∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z (u 0) (u 1) (coordinateInput u) k) := by
  simpa only [fullCoordinates_coordinateInput] using
    cubeGram_fullCoordinates_source σ z (u 0) (u 1) (coordinateInput u)
      (coordinateInput_isFast σ u)

theorem cubeStack_allCoordinates_cubePoint (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (u : Fin 15 → ℂ) (a : Fin 96) :
    (cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) *ᵥ u) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s (u 0) (u 1) (coordinateInput u)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) := by
  rw [cubeStack_allCoordinates, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource_cubePoint σ S s hS hs]

theorem cubeGram_allCoordinates_cubePoint (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) u =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s (u 0) (u 1) (coordinateInput u) := by
  simpa only [fullCoordinates_coordinateInput] using
    cubeGram_fullCoordinates σ S s hS hs (u 0) (u 1) (coordinateInput u)
      (coordinateInput_isFast σ u)

/-- The full complex nonorthonormal metric is unchanged for arbitrary vectors. -/
theorem cornerMetric_allCoordinates (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u =
      Complex.normSq (u 0) + Complex.normSq (u 1) + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (coordinateInput u) := by
  simpa only [fullCoordinates_coordinateInput, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass] using
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_fullCoordinates_quadratic σ (u 0) (u 1) (coordinateInput u)
      (coordinateInput_isFast σ u)

/-- Agreement on actual fullCoordinates inputs determines every complex entry
of a rectangular matrix. No restriction on the row index is required. -/
theorem matrix_eq_of_fullCoordinates {ι : Type*} (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (M N : Matrix ι (Fin 15) ℂ)
    (h : ∀ (c d : ℂ) (Y : Operator 4), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y →
      M *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y = N *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) : M = N := by
  apply Matrix.mulVec_injective
  funext u
  simpa only [fullCoordinates_coordinateInput] using
    h (u 0) (u 1) (coordinateInput u) (coordinateInput_isFast σ u)

theorem matrix_eq_of_fullCoordinates_apply {ι : Type*} (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (M N : Matrix ι (Fin 15) ℂ)
    (h : ∀ (c d : ℂ) (Y : Operator 4), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y → ∀ a,
      (M *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a = (N *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a) : M = N := by
  apply matrix_eq_of_fullCoordinates σ M N
  intro c d Y hY
  exact funext (h c d Y hY)

/-- All physical Gram entries, including imaginary off-diagonal parts, equal
original actual-source inner products. -/
theorem cubeGram_entry_actualSource (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (i j : Fin 15) :
    cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) i j =
      ∑ k : Fin 6, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (scaledInput σ S s i))
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (scaledInput σ S s j)) := by
  rw [cubeGram_cubePoint σ S s hS hs]
  exact operatorStack_gram_entry
    (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (scaledInput σ S s j)) i j

/-- Arbitrary coordinates act on the literal original scaled physical inputs. -/
theorem cubeStack_allCoordinates_actualGradient (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (u : Fin 15 → ℂ) (k : Fin 6) (i j : Fin 4) :
    (cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) *ᵥ u) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k
        (∑ q, u q • scaledInput σ S s q) i j := by
  rw [actualGradient_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [cubeStack, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceIndex_stackIndex, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.rowIndex_stackIndex,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.columnIndex_stackIndex, cubeColumn_cubePoint σ S s hS hs]
  exact mul_comm _ _

theorem cubeGram_allCoordinates_actualGradient (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) u =
      ∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k
        (∑ q, u q • scaledInput σ S s q)) := by
  rw [cubeGram, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.quadratic_gram_eq_sum_normSq]
  have hrow (a : Fin 96) :
      (cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) *ᵥ u) a =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a)
          (∑ q, u q • scaledInput σ S s q) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) := by
    simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex_source_row_column] using
      cubeStack_allCoordinates_actualGradient σ S s hS hs u
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a)
  simp_rw [hrow]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sum_normSq_flat_source
    (fun k => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (∑ q, u q • scaledInput σ S s q))

#print axioms coordinateInput_isFast
#print axioms fullCoordinates_coordinateInput
#print axioms fullCoordinates_surjective
#print axioms cubeStack_allCoordinates
#print axioms cubeGram_allCoordinates_source
#print axioms cubeStack_allCoordinates_cubePoint
#print axioms cubeGram_allCoordinates_cubePoint
#print axioms cornerMetric_allCoordinates
#print axioms matrix_eq_of_fullCoordinates
#print axioms cubeGram_entry_actualSource
#print axioms cubeStack_allCoordinates_actualGradient
#print axioms cubeGram_allCoordinates_actualGradient

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoordinates
