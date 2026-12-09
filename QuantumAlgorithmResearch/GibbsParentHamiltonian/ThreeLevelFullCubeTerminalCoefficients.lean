import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFiniteReduction
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoordinates
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFaces
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-!
# Canonical terminal coefficients at the actual scalar corner

The terminal five-variable coefficients evaluate at the physical zero-spacing
point, whose five coordinates are all one. For order012, the complete complex
stack equals the previously certified original scalar-corner stack. This gives
two unconditional canonical coefficient incidences and their positivity, with
the original metric and every complex coordinate retained.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeTerminalCoefficients

open ThreeLevelInvariant
open ThreeLevelFullCubeGram ThreeLevelFullCubeCoordinates
open ThreeLevelFullCubeBernstein ThreeLevelFullCubeFiniteReduction

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- Terminal indices evaluate at the actual zero-spacing physical point. -/
theorem terminal_coefficients (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ) :
    lowerCoefficient σ m (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree σ)) =
        cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric ∧
    upperCoefficient σ B (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree) =
        B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) := by
  have hz := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_mem_Icc (s := 0) (t := 0) (by norm_num) (by norm_num)
  have hL := lower_reconstruction σ m (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) hz
  have hU := upper_reconstruction σ B (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) hz
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_zero_spacings] at hL hU
  exact ⟨hL, hU⟩

/-- Equality of the complete96-by15 complex source stacks, proved through the
surjective physical coordinate chart. -/
theorem cubeStack_zero_spacings_order012 :
    cubeStack (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack := by
  apply matrix_eq_of_fullCoordinates_apply (Equiv.refl (Fin 3))
  intro c d Y hY a
  rw [cubeStack_actual (Equiv.refl (Fin 3)) 0 0 (by norm_num) (by norm_num)
      c d Y hY a,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.scaledSource_zero_spacings,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack_mulVec_eq_actualGradient (Equiv.refl (Fin 3)) a,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.literalCombination_fullCoordinates (Equiv.refl (Fin 3)) c d Y hY]

/-- Full complex matrix identity, not only equality of real quadratic parts. -/
theorem cubeGram_zero_spacings_order012 :
    cubeGram (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram := by
  unfold cubeGram Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram
  rw [cubeStack_zero_spacings_order012]

theorem lower_terminal_order012_identity :
    lowerCoefficient (Equiv.refl (Fin 3)) 1
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree (Equiv.refl (Fin 3)))) =
        (1/1458 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.primitive521 := by
  rw [(terminal_coefficients (Equiv.refl (Fin 3)) 1 34).1,
    one_smul, cubeGram_zero_spacings_order012, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_lower_identity]

theorem upper_terminal_order012_identity :
    upperCoefficient (Equiv.refl (Fin 3)) 34 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree) =
      (1/729 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.primitive878 := by
  rw [(terminal_coefficients (Equiv.refl (Fin 3)) 1 34).2,
    cubeGram_zero_spacings_order012, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_upper_identity]

/-- No finite-pool positivity premise is needed for these canonical entries. -/
theorem terminal_order012_posSemidef :
    (lowerCoefficient (Equiv.refl (Fin 3)) 1
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree (Equiv.refl (Fin 3))))).PosSemidef ∧
    (upperCoefficient (Equiv.refl (Fin 3)) 34
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree)).PosSemidef := by
  rw [lower_terminal_order012_identity, upper_terminal_order012_identity]
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.primitive521_posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1/1458),
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.primitive878_posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1/729)⟩

/-- The same terminal evaluation can consume a certified relaxed collision face. -/
theorem terminal_posSemidef_of_scalar_residuals (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (hL : (cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef)
    (hU : ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0)).PosSemidef) :
    (lowerCoefficient σ 1 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree σ))).PosSemidef ∧
      (upperCoefficient σ 34 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree)).PosSemidef := by
  rw [(terminal_coefficients σ 1 34).1, (terminal_coefficients σ 1 34).2, one_smul]
  exact ⟨hL, hU⟩

theorem scalar_point_eq_low_face :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0 = ThreeLevelFullCubeFaces.lowFacePoint 1 1 := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_zero]
  funext k
  fin_cases k <;> rfl

/-- The two other literal population charts retain their own certified matrices. -/
theorem terminal_order201_posSemidef :
    (lowerCoefficient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 1
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201))).PosSemidef ∧
    (upperCoefficient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 34
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree)).PosSemidef := by
  apply terminal_posSemidef_of_scalar_residuals
  all_goals rw [scalar_point_eq_low_face]
  · exact (ThreeLevelFullCubeFaces.cubeGram_low201_residuals 1 1
      (by norm_num) (by norm_num)).1
  · exact (ThreeLevelFullCubeFaces.cubeGram_low201_residuals 1 1
      (by norm_num) (by norm_num)).2

theorem terminal_order120_posSemidef :
    (lowerCoefficient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 1
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120))).PosSemidef ∧
    (upperCoefficient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 34
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree)).PosSemidef := by
  apply terminal_posSemidef_of_scalar_residuals
  all_goals rw [scalar_point_eq_low_face]
  · exact (ThreeLevelFullCubeFaces.cubeGram_low120_residuals 1 1
      (by norm_num) (by norm_num)).1
  · exact (ThreeLevelFullCubeFaces.cubeGram_low120_residuals 1 1
      (by norm_num) (by norm_num)).2

#print axioms terminal_coefficients
#print axioms cubeStack_zero_spacings_order012
#print axioms cubeGram_zero_spacings_order012
#print axioms lower_terminal_order012_identity
#print axioms upper_terminal_order012_identity
#print axioms terminal_order012_posSemidef
#print axioms terminal_posSemidef_of_scalar_residuals
#print axioms scalar_point_eq_low_face
#print axioms terminal_order201_posSemidef
#print axioms terminal_order120_posSemidef

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeTerminalCoefficients
