import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoordinates
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201LowFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201HighFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120LowFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120HighFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGram
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-!
# Full-cube restrictions to the two collision faces

The relaxed face points are exact algebraic substitutions on all real
parameters. Both thermal legs and both population columns agree with the
existing merged-projector sources, for every permutation and complex input.
Six literal representative matrices and their certified residuals are identified
on the entire relaxed faces. Distinct ordered population charts are retained.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFaces
open ThreeLevelInvariant
open ThreeLevelFullCubeGram
open ThreeLevelFullCubeCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section

def lowFacePoint (G q : ℝ) : Fin 5 → ℝ := ![1,G,1,q,1]
def highFacePoint (A p : ℝ) : Fin 5 → ℝ := ![A,1,p,1,1]

theorem lowFacePoint_mem_Icc (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 5) : lowFacePoint G q i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> first | exact hG | exact hq | norm_num [lowFacePoint]

theorem highFacePoint_mem_Icc (A p : ℝ)
    (hA : A ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 5) : highFacePoint A p i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> first | exact hA | exact hp | norm_num [highFacePoint]

theorem cubePoint_low (s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 s = lowFacePoint (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight s) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude s) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.cubePoint_collision_face s

theorem cubePoint_high (S : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S 0 = highFacePoint (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight S) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude S) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.cubePoint_collision_face S

theorem lowFacePoint_one : lowFacePoint 1 1 = (fun _ => 1) := by
  funext i
  fin_cases i <;> rfl

theorem highFacePoint_one : highFacePoint 1 1 = (fun _ => 1) := by
  funext i
  fin_cases i <;> rfl

theorem sharpWeights_low (G q : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpWeights (lowFacePoint G q) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceSharpWeights (G : ℂ) ((q : ℂ)*(3-(G : ℂ))/2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpWeights, lowFacePoint, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.farGain,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceSharpWeights] <;> norm_num

theorem flatWeights_low (G q : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatWeights (lowFacePoint G q) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceFlatWeights (G : ℂ) ((q : ℂ)*(3-(G : ℂ))/2) := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatWeights, sharpWeights_low]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sharpWeights_high (A p : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpWeights (highFacePoint A p) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceSharpWeights (A : ℂ) ((p : ℂ)*(3-(A : ℂ))/2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpWeights, highFacePoint, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.farGain,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceSharpWeights] <;> norm_num

theorem flatWeights_high (A p : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatWeights (highFacePoint A p) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceFlatWeights (A : ℂ) ((p : ℂ)*(3-(A : ℂ))/2) := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatWeights, sharpWeights_high]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Both complete thermal legs collapse to the merged low projector formula. -/
theorem fastSource_low (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (G q : ℝ) (k : Fin 6) (Y : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ (lowFacePoint G q) k Y =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceGradient σ (G : ℂ) ((q : ℂ)*(3-(G : ℂ))/2)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) Y := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource, sharpWeights_low, flatWeights_low,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.face_sharp_filter, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.face_flat_filter]
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceGradient, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceBase,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceUp, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceDown,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  abel

theorem fastSource_high (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (A p : ℝ) (k : Fin 6) (Y : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ (highFacePoint A p) k Y =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceGradient σ (A : ℂ) ((p : ℂ)*(3-(A : ℂ))/2)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) Y := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource, sharpWeights_high, flatWeights_high,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.face_sharp_filter, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.face_flat_filter]
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceGradient, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceBase,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceUp, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceDown,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  abel

theorem cubeSource_low (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (G q : ℝ) (c d : ℂ) (Y : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ (lowFacePoint G q) c d Y k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.compactFaceSource σ G q c d Y k := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource, fastSource_low]
  simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstColumn, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondColumn, lowFacePoint, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.compactFaceSource, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceSource,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]
  norm_num

theorem cubeSource_high (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (A p : ℝ) (c d : ℂ) (Y : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ (highFacePoint A p) c d Y k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.compactFaceSource σ A p c d Y k := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource, fastSource_high]
  simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstColumn, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondColumn, highFacePoint, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.compactFaceSource, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceSource,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]
  norm_num

theorem cubeStack_low_action (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (G q : ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (a : Fin 96) :
    (cubeStack σ (lowFacePoint G q) *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.compactFaceSource σ G q c d Y
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) := by
  rw [cubeStack_fullCoordinates σ _ c d Y hY, cubeSource_low]

theorem cubeStack_high_action (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (A p : ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (a : Fin 96) :
    (cubeStack σ (highFacePoint A p) *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.compactFaceSource σ A p c d Y
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) := by
  rw [cubeStack_fullCoordinates σ _ c d Y hY, cubeSource_high]

/-- The common scalar point agrees before any physical substitution. -/
theorem cubeSource_scalar_faces (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c d : ℂ) (Y : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.compactFaceSource σ 1 1 c d Y k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.compactFaceSource σ 1 1 c d Y k := by
  rw [← cubeSource_low, ← cubeSource_high, lowFacePoint_one, highFacePoint_one]


/-- Exact equality of all96 by15 complex entries on the relaxed low012 face. -/
theorem cubeStack_low012 (G q : ℝ) :
    cubeStack (Equiv.refl (Fin 3)) (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceStack G q := by
  apply matrix_eq_of_fullCoordinates_apply (Equiv.refl (Fin 3))
  intro c d Y hY a
  rw [cubeStack_low_action (Equiv.refl (Fin 3)) G q c d Y hY a,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceStack_fullCoordinates G q c d Y hY a]

theorem cubeGram_low012 (G q : ℝ) :
    cubeGram (Equiv.refl (Fin 3)) (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceGram G q := by
  unfold cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceGram
  rw [cubeStack_low012]

/-- Existing finite positivity is transported through a literal matrix equality. -/
theorem cubeGram_low012_residuals (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (cubeGram (Equiv.refl (Fin 3)) (lowFacePoint G q) - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram (Equiv.refl (Fin 3)) (lowFacePoint G q)).PosSemidef := by
  rw [cubeGram_low012]
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceGram_lower_posSemidef hG hq,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceGram_upper_posSemidef hG hq⟩


/-- Exact equality of all96 by15 complex entries on the relaxed high012 face. -/
theorem cubeStack_high012 (G q : ℝ) :
    cubeStack (Equiv.refl (Fin 3)) (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceStack G q := by
  apply matrix_eq_of_fullCoordinates_apply (Equiv.refl (Fin 3))
  intro c d Y hY a
  rw [cubeStack_high_action (Equiv.refl (Fin 3)) G q c d Y hY a,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceStack_fullCoordinates G q c d Y hY a]

theorem cubeGram_high012 (G q : ℝ) :
    cubeGram (Equiv.refl (Fin 3)) (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram G q := by
  unfold cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram
  rw [cubeStack_high012]

/-- Existing finite positivity is transported through a literal matrix equality. -/
theorem cubeGram_high012_residuals (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (cubeGram (Equiv.refl (Fin 3)) (highFacePoint G q) - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram (Equiv.refl (Fin 3)) (highFacePoint G q)).PosSemidef := by
  rw [cubeGram_high012]
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram_lower_posSemidef hG hq,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram_upper_posSemidef hG hq⟩


/-- Exact equality of all96 by15 complex entries on the relaxed low201 face. -/
theorem cubeStack_low201 (G q : ℝ) :
    cubeStack Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceStack G q := by
  apply matrix_eq_of_fullCoordinates_apply Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201
  intro c d Y hY a
  rw [cubeStack_low_action Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 G q c d Y hY a,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceStack_fullCoordinates G q c d Y hY a]

theorem cubeGram_low201 (G q : ℝ) :
    cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram G q := by
  unfold cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram
  rw [cubeStack_low201]

/-- Existing finite positivity is transported through a literal matrix equality. -/
theorem cubeGram_low201_residuals (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q) - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q)).PosSemidef := by
  rw [cubeGram_low201]
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram_lower_posSemidef hG hq,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram_upper_posSemidef hG hq⟩


/-- Exact equality of all96 by15 complex entries on the relaxed high201 face. -/
theorem cubeStack_high201 (G q : ℝ) :
    cubeStack Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.literalFaceStack G q := by
  apply matrix_eq_of_fullCoordinates_apply Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201
  intro c d Y hY a
  rw [cubeStack_high_action Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 G q c d Y hY a,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.literalFaceStack_fullCoordinates G q c d Y hY a]

theorem cubeGram_high201 (G q : ℝ) :
    cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.literalFaceGram G q := by
  unfold cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.literalFaceGram
  rw [cubeStack_high201]

/-- Existing finite positivity is transported through a literal matrix equality. -/
theorem cubeGram_high201_residuals (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q) - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q)).PosSemidef := by
  rw [cubeGram_high201]
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.literalFaceGram_lower_posSemidef hG hq,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.literalFaceGram_upper_posSemidef hG hq⟩


/-- Exact equality of all96 by15 complex entries on the relaxed low120 face. -/
theorem cubeStack_low120 (G q : ℝ) :
    cubeStack Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceStack G q := by
  apply matrix_eq_of_fullCoordinates_apply Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120
  intro c d Y hY a
  rw [cubeStack_low_action Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 G q c d Y hY a,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceStack_fullCoordinates G q c d Y hY a]

theorem cubeGram_low120 (G q : ℝ) :
    cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceGram G q := by
  unfold cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceGram
  rw [cubeStack_low120]

/-- Existing finite positivity is transported through a literal matrix equality. -/
theorem cubeGram_low120_residuals (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q) - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q)).PosSemidef := by
  rw [cubeGram_low120]
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceGram_lower_posSemidef hG hq,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceGram_upper_posSemidef hG hq⟩


/-- Exact equality of all96 by15 complex entries on the relaxed high120 face. -/
theorem cubeStack_high120 (G q : ℝ) :
    cubeStack Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceStack G q := by
  apply matrix_eq_of_fullCoordinates_apply Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120
  intro c d Y hY a
  rw [cubeStack_high_action Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 G q c d Y hY a,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceStack_fullCoordinates G q c d Y hY a]

theorem cubeGram_high120 (G q : ℝ) :
    cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceGram G q := by
  unfold cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceGram
  rw [cubeStack_high120]

/-- Existing finite positivity is transported through a literal matrix equality. -/
theorem cubeGram_high120_residuals (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q) - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q)).PosSemidef := by
  rw [cubeGram_high120]
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceGram_lower_posSemidef hG hq,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceGram_upper_posSemidef hG hq⟩

#print axioms sharpWeights_low
#print axioms flatWeights_high
#print axioms cubeSource_low
#print axioms cubeSource_high
#print axioms cubeSource_scalar_faces

#print axioms cubeGram_low012_residuals
#print axioms cubeGram_high012_residuals
#print axioms cubeGram_low201_residuals
#print axioms cubeGram_high201_residuals
#print axioms cubeGram_low120_residuals
#print axioms cubeGram_high120_residuals

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFaces
