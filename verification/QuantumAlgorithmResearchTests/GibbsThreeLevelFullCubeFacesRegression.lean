import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFaces
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-! Complete matrix consumers on all six certified relaxed collision faces. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeFacesRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource ThreeLevelFullCubeGram ThreeLevelFullCubeFaces
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem full_matrix_and_all_complex_vectors_low012 (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    cubeStack (Equiv.refl (Fin 3)) (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceStack G q ∧
    cubeGram (Equiv.refl (Fin 3)) (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.literalFaceGram G q ∧
    ∀ u : Fin 15 → ℂ,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram (Equiv.refl (Fin 3)) (lowFacePoint G q)) u ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram (Equiv.refl (Fin 3)) (lowFacePoint G q)) u ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u := by
  refine ⟨cubeStack_low012 G q, cubeGram_low012 G q, ?_⟩
  intro u
  have h := cubeGram_low012_residuals G q hG hq
  simpa only [one_smul, one_mul] using
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (cubeGram (Equiv.refl (Fin 3)) (lowFacePoint G q))
      1 34 (by simpa only [one_smul] using h.1) h.2 u


theorem full_matrix_and_all_complex_vectors_high012 (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    cubeStack (Equiv.refl (Fin 3)) (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceStack G q ∧
    cubeGram (Equiv.refl (Fin 3)) (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram G q ∧
    ∀ u : Fin 15 → ℂ,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram (Equiv.refl (Fin 3)) (highFacePoint G q)) u ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram (Equiv.refl (Fin 3)) (highFacePoint G q)) u ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u := by
  refine ⟨cubeStack_high012 G q, cubeGram_high012 G q, ?_⟩
  intro u
  have h := cubeGram_high012_residuals G q hG hq
  simpa only [one_smul, one_mul] using
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (cubeGram (Equiv.refl (Fin 3)) (highFacePoint G q))
      1 34 (by simpa only [one_smul] using h.1) h.2 u


theorem full_matrix_and_all_complex_vectors_low201 (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    cubeStack Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceStack G q ∧
    cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram G q ∧
    ∀ u : Fin 15 → ℂ,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q)) u ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q)) u ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u := by
  refine ⟨cubeStack_low201 G q, cubeGram_low201 G q, ?_⟩
  intro u
  have h := cubeGram_low201_residuals G q hG hq
  simpa only [one_smul, one_mul] using
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (lowFacePoint G q))
      1 34 (by simpa only [one_smul] using h.1) h.2 u


theorem full_matrix_and_all_complex_vectors_high201 (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    cubeStack Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.literalFaceStack G q ∧
    cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.literalFaceGram G q ∧
    ∀ u : Fin 15 → ℂ,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q)) u ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q)) u ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u := by
  refine ⟨cubeStack_high201 G q, cubeGram_high201 G q, ?_⟩
  intro u
  have h := cubeGram_high201_residuals G q hG hq
  simpa only [one_smul, one_mul] using
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (highFacePoint G q))
      1 34 (by simpa only [one_smul] using h.1) h.2 u


theorem full_matrix_and_all_complex_vectors_low120 (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    cubeStack Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceStack G q ∧
    cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.literalFaceGram G q ∧
    ∀ u : Fin 15 → ℂ,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q)) u ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q)) u ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u := by
  refine ⟨cubeStack_low120 G q, cubeGram_low120 G q, ?_⟩
  intro u
  have h := cubeGram_low120_residuals G q hG hq
  simpa only [one_smul, one_mul] using
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (lowFacePoint G q))
      1 34 (by simpa only [one_smul] using h.1) h.2 u


theorem full_matrix_and_all_complex_vectors_high120 (G q : ℝ)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    cubeStack Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceStack G q ∧
    cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceGram G q ∧
    ∀ u : Fin 15 → ℂ,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q)) u ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q)) u ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u := by
  refine ⟨cubeStack_high120 G q, cubeGram_high120 G q, ?_⟩
  intro u
  have h := cubeGram_high120_residuals G q hG hq
  simpa only [one_smul, one_mul] using
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (highFacePoint G q))
      1 34 (by simpa only [one_smul] using h.1) h.2 u

/-- Reconstruction is a polynomial identity on all real parameters. -/
theorem outside_cube_matrix_identity (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (G q : ℝ) (c d : ℂ)
    (Y : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ (lowFacePoint G q) c d Y k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.compactFaceSource σ G q c d Y k ∧
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ (highFacePoint G q) c d Y k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.compactFaceSource σ G q c d Y k :=
  ⟨cubeSource_low σ G q c d Y k, cubeSource_high σ G q c d Y k⟩

theorem physical_face_embeddings (S s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 s = lowFacePoint (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight s) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude s) ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S 0 = highFacePoint (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight S) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude S) :=
  ⟨cubePoint_low s, cubePoint_high S⟩

/-- Scalar intersection retains nonreal input and the original Pauli gradient. -/
theorem scalar_nonreal_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (Y : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.compactFaceSource σ 1 1 Complex.I (1+Complex.I) Y k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ 0 0 Complex.I (1+Complex.I) Y k := by
  rw [← cubeSource_low, lowFacePoint_one, ← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_zero]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource_cubePoint σ 0 0 (by norm_num) (by norm_num) _ _ Y k

#print axioms full_matrix_and_all_complex_vectors_low012
#print axioms full_matrix_and_all_complex_vectors_high012
#print axioms full_matrix_and_all_complex_vectors_low201
#print axioms full_matrix_and_all_complex_vectors_high201
#print axioms full_matrix_and_all_complex_vectors_low120
#print axioms full_matrix_and_all_complex_vectors_high120
#print axioms outside_cube_matrix_identity
#print axioms physical_face_embeddings
#print axioms scalar_nonreal_source

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeFacesRegression
