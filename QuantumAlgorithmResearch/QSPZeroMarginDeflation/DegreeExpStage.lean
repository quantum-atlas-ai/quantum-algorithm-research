import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStageModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePaidScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpStageCertificate
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The new paid grid drives all live stages; erasure preserves complete old
records, and the actual extraction yields the certified finite array. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem degree_exp_setup_view (d t : ℕ) (input : GaussianDyadicArray d) :
    gramCauchyDegreeExpSetupView d t input = gramCauchyDegreePreparedRun d t input := by
  dsimp only [gramCauchyDegreeExpSetupView, gramCauchyDegreeExpPreparedRun, gramCauchyDegreePreparedRun]
  rw [gaussian_prepared_exp_stage_previous, gaussian_prepared_setup_generation_previous,
    gaussian_prepared_log_stage_previous, gaussian_prepared_defect_stage_previous]

theorem degree_exp_stages (d t : ℕ) (input : GaussianDyadicArray d) :
    gramCauchyDegreeExpStages d t input = gramCauchyDegreePreparedStages d t input := by
  dsimp only [gramCauchyDegreeExpStages, gramCauchyDegreePreparedStages]
  rw [degree_exp_setup_view]

theorem degree_exp_prepared_setup (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedExpStageRun d p source).previous.previous.previous.previous =
      generalFloorPreparedSetupLiveRun d p source := by
  rw [gaussian_prepared_exp_stage_previous, gaussian_prepared_setup_generation_previous,
    gaussian_prepared_log_stage_previous, gaussian_prepared_defect_stage_previous]

/-- G437: all old fee and residency fields survive, not just the output. -/
theorem degree_exp_stage_records : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let r := gramCauchyDegreeExpPreparedRun d t input
  r.1.value = gramCauchyDegreePlanValues d t ∧
  r.2.2.previous = generalFloorPreparedSetupGenerationRun d r.1.value r.2.1.values ∧
  r.2.2.previous.previous.previous.previous = generalFloorPreparedSetupLiveRun d r.1.value r.2.1.values ∧
  gramCauchyDegreeExpSetupView d t input = gramCauchyDegreePreparedRun d t input ∧
  gramCauchyDegreeExpStages d t input = gramCauchyDegreePreparedStages d t input := by
  intro d t input
  dsimp only [gramCauchyDegreeExpPreparedRun]
  exact ⟨(gram_cauchy_degree_plan_values d t).2.1,
    gaussian_prepared_exp_stage_previous d _ _, degree_exp_prepared_setup d _ _,
    degree_exp_setup_view d t input, degree_exp_stages d t input⟩

theorem degree_exp_grid_fit (d t : ℕ) :
    d + 1 ≤ 2 ^ (gramCauchyDegreePlan d t).value.k := by
  rw [(gram_cauchy_degree_plan_values d t).2.1]
  have h := (gram_cauchy_degree_grid_size d (t + 5)).2.1
  change d + 1 ≤ 2 ^ gramCauchyDegreeGrid d (t + 5)
  omega

theorem degree_exp_output_materialize (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreeExpOutputRun d t input).2.2.value =
      gaussianArrayMaterialize (gramCauchyDegreeExpStages d t input).output := by
  exact (gaussian_binary_extract_certificate d (gramCauchyDegreePlan d t).value.k
    (gramCauchyDegreePlan d t).value.exponent
    (gramCauchyDegreeExpStages d t input).fourth.binary.run.values (degree_exp_grid_fit d t)).1

theorem degree_exp_output_input (d t : ℕ) (input : GaussianDyadicArray d) :
    gaussianArrayInput (gramCauchyDegreeExpOutputRun d t input).2.2.value =
      (gramCauchyDegreeExpStages d t input).output := by
  rw [degree_exp_output_materialize, gaussian_array_input_materialize]

/-- G438: the actual extracted and sealed array has the new-grid certificate. -/
theorem degree_exp_stage_output : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let run := gramCauchyDegreeExpOutputRun d t input
  let a := run.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  a = gaussianArrayMaterialize (gramCauchyDegreeOptimizedOutput d t (gaussianArrayInput input)) ∧
  gaussianArrayInput a = (gramCauchyDegreeExpStages d t input).output ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) := by
  intro d t input hd hP
  have h := gram_cauchy_degree_prepared_kernel d t input hd hP
  rw [← degree_exp_stages d t input] at h
  rcases h with ⟨_, _, hout, hdegree, hcircle, hbits⟩
  have he := degree_exp_output_input d t input
  dsimp only
  refine ⟨(degree_exp_output_materialize d t input).trans (congrArg gaussianArrayMaterialize hout),
    he, ?_, ?_, ?_⟩
  · rw [he]; exact hdegree
  · rw [he]; exact hcircle
  · intro i
    have hi := hbits i
    rw [← he] at hi
    exact hi

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
