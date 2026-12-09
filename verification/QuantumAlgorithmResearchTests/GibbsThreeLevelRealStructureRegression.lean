import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelRealStructure
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual


/-! Independent consumers of the actual fixed local real structure. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelRealStructure
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelRealStructureRegression

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem local_physical_unitary :
    localUnitaryᴴ*localUnitary = 1 ∧ localUnitary*localUnitaryᴴ = 1 :=
  ⟨localUnitary_adjoint_mul, localUnitary_mul_adjoint⟩

theorem complete_original_channel_table (k : Fin 6) :
    rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) = sourceSign k • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source (sourcePermutation k) :=
  rotate_source_table k

/-- The original Y channel is genuinely complex in the physical basis. -/
theorem original_yi_not_real : ¬ IsEntrywiseReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 1) := by
  intro h
  have hi : (-Complex.I).im = 0 := h 0 2
  norm_num at hi

theorem original_yi_becomes_real :
    IsEntrywiseReal (phasedSource 1) := phasedSource_real 1

theorem all_order_projectors (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (i : Fin 3) :
    IsEntrywiseReal (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order i)) :=
  rotated_spectralProjectors_real order i

theorem full_complex_quadratic_preserved {ι : Type*} [Fintype ι]
    (C : Fin 6 → ι → Operator 4) (z : ι → ℂ) :
    star z ⬝ᵥ (((operatorStack (fun k a => channelPhase k • rotate (C k a)))ᴴ *
        operatorStack (fun k a => channelPhase k • rotate (C k a))) *ᵥ z) =
      star z ⬝ᵥ (((operatorStack C)ᴴ*operatorStack C) *ᵥ z) := by
  rw [phased_operatorStack_gram]

theorem arbitrary_energies_actual_full_gram (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) :
    IsEntrywiseReal
      ((operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order E k (realInputUnit a)))ᴴ *
       operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order E k (realInputUnit a))) :=
  actualGradient_realInputUnit_gram_real order E

theorem scalar_endpoint_actual_full_gram (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c : ℝ) :
    IsEntrywiseReal
      ((operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order (fun _ => c) k
          (realInputUnit a)))ᴴ *
       operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order (fun _ => c) k
          (realInputUnit a))) :=
  actualGradient_realInputUnit_gram_real order (fun _ => c)

theorem real_population_actual_channel (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E v : Fin 3 → ℝ) (k : Fin 6) :
    IsEntrywiseReal (channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order E k
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order (fun i => (v i : ℂ))))) :=
  phased_rotated_actualGradient_real order E k _
    (rotated_population_real order v)

theorem full_complex_input_complete (X : Operator 4) :
    X = ∑ ij : Fin 4 × Fin 4, rotate X ij.1 ij.2 • realInputUnit ij :=
  realInputUnit_complete X

#print axioms full_complex_input_complete

#print axioms local_physical_unitary
#print axioms complete_original_channel_table
#print axioms original_yi_not_real
#print axioms original_yi_becomes_real
#print axioms all_order_projectors
#print axioms full_complex_quadratic_preserved
#print axioms arbitrary_energies_actual_full_gram
#print axioms scalar_endpoint_actual_full_gram
#print axioms real_population_actual_channel

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelRealStructureRegression
