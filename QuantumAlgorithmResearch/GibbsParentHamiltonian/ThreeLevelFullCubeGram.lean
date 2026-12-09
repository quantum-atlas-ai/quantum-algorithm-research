import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelScaledRealGauge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-!
# Complete five-variable source matrix and its actual Gram pullback

The two polynomial population columns and all thirteen literal fast columns
form a complex 96-by-15 matrix. Its action reconstructs the full polynomial
source on every real five-coordinate input. At every nonnegative physical
spacing it is exactly the original Gaussian source stack, including both
thermal legs. The Gram quadratic is the existing six-source stackSquare.
The fixed reference metric remains the actual nonorthogonal fast-input Gram.
No full-cube coefficient positivity or quantitative source bound is asserted.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGram
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant

open ThreeLevelScaledRealGauge ThreeLevelRealStructure

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
noncomputable section

/-- The two population columns followed by the original thirteen fast columns. -/
def cubeColumn (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (k : Fin 6) (j : Fin 15) : Operator 4 :=
  if j = 0 then Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstColumn σ z k
  else if j = 1 then Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondColumn σ z k
  else Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ z k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j)

theorem cubeColumn_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (k : Fin 6) :
    cubeColumn σ z k 0 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstColumn σ z k := by
  simp [cubeColumn]

theorem cubeColumn_one (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (k : Fin 6) :
    cubeColumn σ z k 1 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondColumn σ z k := by
  simp [cubeColumn]

/-- All six sources and all sixteen complex matrix entries are retained. -/
def cubeStack (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) : Matrix (Fin 96) (Fin 15) ℂ :=
  fun a j => cubeColumn σ z (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a)

def cubeGram (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) : Matrix (Fin 15) (Fin 15) ℂ :=
  (cubeStack σ z)ᴴ * cubeStack σ z

theorem cubeColumn_fastCombination (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (k : Fin 6)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    (∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates Y j • cubeColumn σ z k j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ z k Y := by
  calc
    _ = ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates Y j • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ z k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h0 : j = 0
      · subst j
        simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_first_zero, zero_smul]
      · by_cases h1 : j = 1
        · subst j
          simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_second_zero, zero_smul]
        · simp only [cubeColumn, ite_eq_right h0, ite_eq_right h1]
    _ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ z k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates Y)) :=
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource_sum σ z k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates Y) Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput).symm
    _ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ z k Y := by rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.literalCombination_of_IsFast σ Y hY]

theorem cubeSource_eq_column_sum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z c d Y k =
      ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y j • cubeColumn σ z k j := by
  have hf := cubeColumn_fastCombination σ z k Y hY
  simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates, Pi.single_apply, add_smul,
    Finset.sum_add_distrib, ite_smul, cubeColumn_zero, cubeColumn_one, hf]

/-- Exact reconstruction holds on all of real five-space, with complex input. -/
theorem cubeStack_fullCoordinates (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (a : Fin 96) :
    (cubeStack σ z *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z c d Y (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) := by
  rw [cubeSource_eq_column_sum σ z c d Y hY]
  simp only [cubeStack, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem cubeGram_fullCoordinates_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram σ z) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) =
      ∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z c d Y k) := by
  rw [cubeGram, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.quadratic_gram_eq_sum_normSq]
  simp_rw [cubeStack_fullCoordinates σ z c d Y hY]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sum_normSq_flat_source (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z c d Y)

/-- Every polynomial column identifies with its actual scaled input column. -/
theorem cubeColumn_cubePoint (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (k : Fin 6) (j : Fin 15) :
    cubeColumn σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) k j =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (scaledInput σ S s j) := by
  by_cases h0 : j = 0
  · subst j
    rw [cubeColumn_zero, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstColumn_cubePoint σ S s hs k, scaledInput_zero,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_smul]
    rfl
  · by_cases h1 : j = 1
    · subst j
      rw [cubeColumn_one, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondColumn_cubePoint σ S s hS k, scaledInput_one,
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_smul]
      rfl
    · simp only [cubeColumn, scaledInput, ite_eq_right h0, ite_eq_right h1,
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource_cubePoint σ S s hS hs]

theorem cubeStack_cubePoint (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (a : Fin 96) (j : Fin 15) :
    cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) a j =
      scaledGradientStack σ S s (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceRows a) j := by
  simp only [cubeStack, cubeColumn_cubePoint σ S s hS hs, scaledGradientStack,
    ThreeLevelRealStructure.operatorStack, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceRows]
  rfl

/-- The finite 96-row Gram is literally the existing actual-gradient Gram. -/
theorem cubeGram_cubePoint (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s) :
    cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) =
      (scaledGradientStack σ S s)ᴴ * scaledGradientStack σ S s := by
  ext i j
  simp only [cubeGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    cubeStack_cubePoint σ S s hS hs]
  exact Equiv.sum_comp Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceRows
    (fun a => star (scaledGradientStack σ S s a i) * scaledGradientStack σ S s a j)

/-- Physical source action with all fifteen complex coordinates reconstructed. -/
theorem cubeStack_actual (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (c d : ℂ) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (a : Fin 96) :
    (cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s c d Y (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) := by
  rw [cubeStack_fullCoordinates σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) c d Y hY,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource_cubePoint σ S s hS hs c d Y]

/-- The complete polynomial Gram pulls back to the original source square. -/
theorem cubeGram_fullCoordinates (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (c d : ℂ) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s c d Y := by
  rw [cubeGram_cubePoint σ S s hS hs]
  exact scaledGram_fullCoordinates_quadratic σ S s c d Y hY

/-- The established physical real gauge preserves the full complex Gram. -/
theorem cubeGram_cubePoint_gauge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  rw [cubeGram_cubePoint σ S s hS hs]
  exact actual_scaled_gram_gauge_real σ S s

#print axioms cubeStack_fullCoordinates
#print axioms cubeGram_fullCoordinates_source
#print axioms cubeGram_cubePoint
#print axioms cubeStack_actual
#print axioms cubeGram_fullCoordinates
#print axioms cubeGram_cubePoint_gauge_real

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGram
