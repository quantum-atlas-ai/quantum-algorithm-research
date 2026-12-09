import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseStatistics
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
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

-- Independent phase records; SAME U, different powers and axes, real full-register mass.
example : fiveFreshMass (fun _ : Fin 2 => cB) cU cCal 0 1 2 (by decide)
    ![1,2] ![true,false] (fun _ => true) = 160/729 := by
  rw [five_fresh_mass_product, Fin.prod_univ_two]
  change (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 _ (fivePhaseInput 0 1) 1 true r true) *
    (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 _ (fivePhaseInput 0 1) 2 false r true) = _
  rw [c_y_true, c_x2_true]
  norm_num

example (r : FiveFreshCoins ![1,2]) :
    freshDataQueries (fiveFreshProgram (fun _ : Fin 2 => cB) cCal 0 1 2 ![1,2] r) = 3 ∧
    freshInputQueries (fiveFreshProgram (fun _ : Fin 2 => cB) cCal 0 1 2 ![1,2] r) = 0 := by
  simpa [Fin.sum_univ_two] using five_fresh_program_counts (fun _ : Fin 2 => cB) cCal 0 1 2 ![1,2] r

example : (∑ omega, fiveFreshMass (fun _ : Fin 2 => cB) cU cCal 0 1 2 (by decide)
    ![1,2] ![true,false] omega) = 1 :=
  five_fresh_mass_sum _ _ _ (fun _ => cB_unitary) cU_unitary cCal_unitary 0 1 2 (by decide) _ _

example (r : FiveFreshCoins ![1,2]) :
    evaluateFresh cU 1 (fiveFreshProgram (fun _ : Fin 2 => cB) cCal 0 1 2 ![1,2] r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin 3) 2) ℂ :=
  five_fresh_program_unitary _ _ _ (fun _ => cB_unitary) cU_unitary cCal_unitary
    0 1 2 (by decide) _ r

-- The empty batch has one empty result, not missing probability mass.
example : fiveFreshMass (n := 0) (fun _ => cB) cU cCal 0 1 2 (by decide)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) = 1 := by
  rw [five_fresh_mass_product]
  simp

private theorem c_x0_false :
    (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 (by decide) (fivePhaseInput 0 1) 0 false r false) =
      0 := by
  have ht := five_basis_ramsey_mean cB cU cCal cB_unitary cU_unitary cCal_unitary
    0 1 2 (by decide) 0 false
  have hs := five_basis_joint_sum cB cU cCal cB_unitary cU_unitary cCal_unitary
    0 1 2 (by decide) _ (five_phase_input_normalized 0 1 (by decide)) 0 false
  rw [Finset.sum_comm] at hs
  norm_num [fivePhaseQuadrature] at ht
  simp at hs
  linarith

example : fiveFreshMass (n := 1) (fun _ => cB) cU cCal 0 1 2 (by decide)
    (fun _ => 0) (fun _ => false) (fun _ => false) = 0 := by
  rw [five_fresh_mass_product, Fin.prod_univ_one]
  exact c_x0_false

-- Full statistical type: the event mass is the new physical batch, not iid by assumption.
example {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m)
    (q : ℕ) (axis : Bool) (n : ℕ) (eta : ℝ)
    (hn : 0 < n) (heta : 0 < eta) (heta1 : eta < 1) :
    let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin n → Bool =>
      2 * Real.sqrt (Real.log (2 / eta) / (2 * (n : ℝ))) ≤
        |fiveEmpiricalMean omega - fivePhaseQuadrature axis (z^q)|),
      fiveFreshMass (fun _ => B) U U0 p m zero hpm (fun _ => q) (fun _ => axis) omega) ≤ eta :=
  five_fresh_signed_average_tail B U U0 hB hU hU0 p m zero hpm q axis n eta hn heta heta1

#print axioms five_fresh_prepared_run
#print axioms five_fresh_joint_product
#print axioms five_fresh_mass_product
#print axioms five_fresh_mass_sum
#print axioms five_fresh_program_counts
#print axioms five_fresh_program_forward
#print axioms five_fresh_program_unitary
#print axioms five_fresh_readout_complete
#print axioms five_fresh_signed_average_tail
#print axioms five_fresh_bounded_differences_tail

private theorem c_x2_identity_basis :
    (∑ r, fiveBasisJointMass 1 cU cCal 0 1 2 (by decide) (fivePhaseInput 0 1) 2 false r true) =
      41/81 := by
  have hc : cCal.conjTranspose * cCal = 1 := Matrix.mem_unitaryGroup_iff'.mp cCal_unitary
  have hr : cCal.conjTranspose * cU = cB * cR * cB.conjTranspose := by
    rw [cU, ← Matrix.mul_assoc, hc, Matrix.one_mul]
  have h := five_basis_ramsey_mean 1 cU cCal (Matrix.unitaryGroup _ _).one_mem
    cU_unitary cCal_unitary 0 1 2 (by decide) 2 false
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
  rw [hr] at h
  norm_num [cB, cR, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
    fivePhaseQuadrature] at h
  linarith

-- Distinct known bases in ONE batch change the signal, not the shared unknown oracle.
example : fiveFreshMass ![cB,1] cU cCal 0 1 2 (by decide)
    ![1,2] ![true,false] (fun _ => true) = 164/729 := by
  rw [five_fresh_mass_product, Fin.prod_univ_two]
  change (∑ r, fiveBasisJointMass cB cU cCal 0 1 2 _ (fivePhaseInput 0 1) 1 true r true) *
    (∑ r, fiveBasisJointMass 1 cU cCal 0 1 2 _ (fivePhaseInput 0 1) 2 false r true) = _
  rw [c_y_true, c_x2_identity_basis]
  norm_num
