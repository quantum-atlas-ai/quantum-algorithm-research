import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseCombined
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HhlAlgorithms.Postselection
set_option autoImplicit false
namespace Qatlib.Tests.InverseFreeFivePhaseCombinedRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

private noncomputable def cR : Operator 3 :=
  !![1/3, -2/3, -2/3; -2*Complex.I/3, Complex.I/3, -2*Complex.I/3; -2/3, -2/3, 1/3]
private noncomputable def cB : Operator 3 := !![1,0,0; 0,0,1; 0,1,0]
private noncomputable def cCal : Operator 3 := !![1,0,0; 0,Complex.I,0; 0,0,-1]
private noncomputable def cU : Operator 3 := cCal * (cB * cR * cB.conjTranspose)

private theorem cR_unitary : cR ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cR, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]
private theorem cB_unitary : cB ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
private theorem cCal_unitary : cCal ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cCal, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]

private theorem cU_unitary : cU ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem cCal_unitary
    ((Matrix.unitaryGroup _ _).mul_mem
      ((Matrix.unitaryGroup _ _).mul_mem cB_unitary cR_unitary)
      (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary cB_unitary))

private theorem c_residual : cB.conjTranspose * (cCal.conjTranspose * cU) * cB = cR := by
  have hCal : cCal.conjTranspose * cCal = 1 := Matrix.mem_unitaryGroup_iff'.mp cCal_unitary
  have hB : cB.conjTranspose * cB = 1 := Matrix.mem_unitaryGroup_iff'.mp cB_unitary
  have hR : cCal.conjTranspose * cU = cB * cR * cB.conjTranspose := by
    rw [cU, ← Matrix.mul_assoc, hCal, Matrix.one_mul]
  rw [hR]
  calc
    _ = (cB.conjTranspose * cB) * cR * (cB.conjTranspose * cB) := by
      simp only [Matrix.mul_assoc]
    _ = cR := by rw [hB]; simp

-- The signal has nonzero imaginary part and couples both coordinates to the complement.
example : cR 0 0 * star (cR 1 1) = -Complex.I/9 ∧ cR 0 2 ≠ 0 ∧ cR 1 2 ≠ 0 := by
  constructor
  · norm_num [cR, map_ofNat]
    ring
  · constructor
    · change (-2/3 : ℂ) ≠ 0
      norm_num
    · change (-2*Complex.I/3 : ℂ) ≠ 0
      norm_num

private theorem c_y_true :
    (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 (by decide) (fivePhaseInput 0 1) 1 true r true) =
      4/9 := by
  have h := five_basis_ramsey_mean cB cU cCal cB_unitary cU_unitary cCal_unitary
    0 1 2 (by decide) 1 true
  rw [c_residual] at h
  norm_num [cR, fivePhaseQuadrature, map_ofNat] at h
  linarith

private theorem c_x2_true :
    (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 (by decide) (fivePhaseInput 0 1) 2 false r true) =
      40/81 := by
  have h := five_basis_ramsey_mean cB cU cCal cB_unitary cU_unitary cCal_unitary
    0 1 2 (by decide) 2 false
  rw [c_residual] at h
  norm_num [cR, fivePhaseQuadrature, map_ofNat, Complex.mul_re, Complex.mul_im, pow_two] at h
  linarith


private theorem c_y2_true :
    (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 (by decide) (fivePhaseInput 0 1) 2 true r true) =
      1/2 := by
  have h := five_basis_ramsey_mean cB cU cCal cB_unitary cU_unitary cCal_unitary
    0 1 2 (by decide) 2 true
  rw [c_residual] at h
  norm_num [cR, fivePhaseQuadrature, map_ofNat, Complex.mul_re, Complex.mul_im, pow_two] at h
  linarith

-- A bad (large-leakage) calibration is still a normalized physical experiment.
-- The one-shot fine marginal is computed from both actual axes, not an ideal state.
example : (∑ x, fiveCombinedMass cB cU cCal 0 1 2 (by decide) 1 1
    (x, fun _ _ => true)) = 20/81 := by
  rw [five_combined_fine_marginal _ _ _ cB_unitary cU_unitary cCal_unitary]
  rw [five_fine_mass_product _ _ _ cB_unitary cU_unitary cCal_unitary]
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf, Fin.prod_univ_one, fiveBasisOutcomeLaw, Fintype.prod_bool]
  change (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 _ (fivePhaseInput 0 1) 2 true r true) *
    (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 _ (fivePhaseInput 0 1) 2 false r true) = 20/81
  rw [c_y2_true, c_x2_true]
  norm_num

example (r : FiveFreshCoins (fiveCombinedPower 1 1)) :
    freshDataQueries (fiveCombinedProgram cB cCal 0 1 2 1 1 r) =
      2*(ramseyShotCount 1 0 + 2*ramseyShotCount 1 1)+4 := by
  rw [five_combined_queries]
  simp [Finset.sum_range_succ]
  ring

example (x : RamseyScheduleRecord 1) (y : FiveFineRecord 1) :
    fiveCombinedMass cB cU cCal 0 1 2 (by decide) 1 1 (x,y) =
      fiveScheduledMass cB cU cCal 0 1 2 (by decide) 1 x *
        fiveFineMass cB cU cCal 0 1 2 (by decide) 2 1 y :=
  five_combined_mass_product cB cU cCal cB_unitary cU_unitary cCal_unitary 0 1 2 (by decide) 1 1 (x,y)

#print axioms five_combined_fine_marginal
#print axioms five_combined_input_queries
#print axioms five_combined_readout_complete
end Qatlib.Tests.InverseFreeFivePhaseCombinedRegression
