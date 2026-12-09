import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeTerminalCoefficients
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-! Strict consumers of the actual scalar-corner coefficient incidences.
The primitive positivity is discharged by the imported kernel certificates;
all vector statements retain arbitrary complex coordinates. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeTerminalCoefficientsRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
open ThreeLevelFullCubeGram ThreeLevelFullCubeBernstein
open ThreeLevelFullCubeFiniteReduction ThreeLevelFullCubeTerminalCoefficients

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- The physical zero-spacing point is the all-one tensor corner. -/
theorem actual_scalar_corner_is_not_zero :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0 = (fun _ => 1) ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0 ≠ (fun _ => 0) := by
  refine ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_zero, ?_⟩
  intro h
  have he := congrFun (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_zero.symm.trans h) (0 : Fin 5)
  norm_num at he

theorem terminal_degree_tuples :
    (fun k => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree (Equiv.refl (Fin 3))) k).val) =
      ![4,4,3,2,2] ∧
    (fun k => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree k).val) = ![4,4,2,2,2] := by
  constructor
  · funext k
    fin_cases k <;>
      norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex, lowerDegree, lowerPattern_order012, degreePattern]
  · funext k
    fin_cases k <;> rfl

/-- Full96-by15 source equality, before the Gram or positivity operation. -/
theorem original_complex_source_stack :
    cubeStack (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack :=
  cubeStack_zero_spacings_order012

theorem both_exact_complex_incidence_entries (i j : Fin 15) :
    lowerCoefficient (Equiv.refl (Fin 3)) 1
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree (Equiv.refl (Fin 3)))) i j =
        (1/1458 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.primitive521 i j ∧
    upperCoefficient (Equiv.refl (Fin 3)) 34 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree) i j =
        (1/729 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.primitive878 i j := by
  rw [lower_terminal_order012_identity, upper_terminal_order012_identity]
  exact ⟨rfl, rfl⟩

/-- Positivity is a conclusion on every complex vector, with no supplied
coefficient-PSD, source-identity, real-gauge, or matrix-factorization premise. -/
theorem all_complex_vector_nonnegativity (u : Fin 15 → ℂ) :
    0 ≤ star u ⬝ᵥ
      (lowerCoefficient (Equiv.refl (Fin 3)) 1
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree (Equiv.refl (Fin 3)))) *ᵥ u) ∧
    0 ≤ star u ⬝ᵥ
      (upperCoefficient (Equiv.refl (Fin 3)) 34
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree) *ᵥ u) :=
  ⟨terminal_order012_posSemidef.1.dotProduct_mulVec_nonneg u,
    terminal_order012_posSemidef.2.dotProduct_mulVec_nonneg u⟩

theorem independent_order201_chart :
    (lowerCoefficient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 1
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201))).PosSemidef ∧
    (upperCoefficient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 34
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree)).PosSemidef :=
  terminal_order201_posSemidef

theorem independent_order120_chart :
    (lowerCoefficient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 1
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex (lowerDegree Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120))).PosSemidef ∧
    (upperCoefficient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 34
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex gramDegree)).PosSemidef :=
  terminal_order120_posSemidef

#print axioms actual_scalar_corner_is_not_zero
#print axioms terminal_degree_tuples
#print axioms original_complex_source_stack
#print axioms both_exact_complex_incidence_entries
#print axioms all_complex_vector_nonnegativity
#print axioms independent_order201_chart
#print axioms independent_order120_chart

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeTerminalCoefficientsRegression
