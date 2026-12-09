import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseCalibration
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

example (c s t : ℝ) (ht : 0 < t) : ramseyAtan2 (t*c) (t*s) = ramseyAtan2 c s :=
  ramsey_atan2_pos_scale c s t ht
example : ramseyAtan2 (-1) 0 = -Real.pi := by
  have he : (⟨(-1 : ℝ), 0⟩ : ℂ) = (-1 : ℂ) := by apply Complex.ext <;> norm_num
  simp only [ramseyAtan2, he, Complex.arg_neg_one, ite_true]
example (t : ℝ) (ht : 0 < t) : ramseyAtan2 (t*0) (t*0) = ramseyAtan2 0 0 :=
  ramsey_atan2_pos_scale 0 0 t ht
example (c s theta r : ℝ) (hr : 3/4 ≤ r)
    (hc : |c-r*Real.cos theta| ≤ 1/16) (hs : |s-r*Real.sin theta| ≤ 1/16) :
    ∃ k : ℤ, |ramseyAtan2 c s+2*Real.pi*(k:ℝ)-theta| ≤ Real.pi/8 :=
  ramsey_atan2_damped_accuracy c s theta r hr hc hs

private noncomputable def nearR : Operator 3 :=
  !![32768/32769, -1/32769, 256/32769;
     -1/32769, 32768/32769, 256/32769;
     -256/32769, -256/32769, 32767/32769]
private noncomputable def nearP : Operator 3 := !![1/2, 1/2, 0; 1/2, 1/2, 0; 0, 0, 1]
private theorem near_unitary : nearR ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nearR, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]
private theorem near_projection : IsOrthogonalProjector nearP := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [nearP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]
private theorem near_gram : (nearR-1).conjTranspose*(nearR-1) = (4/32769 : ℂ) • nearP := by
  simp only [Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nearR, nearP, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Fin.sum_univ_succ, map_ofNat]
private theorem near_close : ‖nearR-1‖ ≤ (1/64 : ℝ) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (nearR-1)
  rw [near_gram, norm_smul] at h
  have hn : ‖(4/32769 : ℂ)‖ = (4/32769 : ℝ) := by norm_num
  rw [hn] at h
  have hp := IsStarProjection.norm_le nearP near_projection
  nlinarith [norm_nonneg (nearR-1)]

private noncomputable def phase : ℂ := (65535 + 512*Complex.I)/65537
private noncomputable def phaseD : Operator 3 := !![phase, 0, 0; 0, 1, 0; 0, 0, 1]
private noncomputable def firstP : Operator 3 := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
private theorem phase_unitary : phaseD ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseD, phase, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
private theorem first_projection : IsOrthogonalProjector firstP := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [firstP, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]
private theorem phase_gram : (phaseD-1).conjTranspose*(phaseD-1) = (4/65537 : ℂ) • firstP := by
  simp only [Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseD, phase, firstP, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.sub_apply, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
private theorem phase_close : ‖phaseD-1‖ ≤ (1/64 : ℝ) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (phaseD-1)
  rw [phase_gram, norm_smul] at h
  have hn : ‖(4/65537 : ℂ)‖ = (4/65537 : ℝ) := by norm_num
  rw [hn] at h
  have hp := IsStarProjection.norm_le firstP first_projection
  nlinarith [norm_nonneg (phaseD-1)]

private noncomputable def signal : Operator 3 := phaseD * nearR
private noncomputable def oracle : Operator 3 := nearR * signal
private noncomputable def basisB : Operator 3 := Matrix.diagonal ![1, Complex.I, 1]
private theorem signal_unitary : signal ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem phase_unitary near_unitary
private theorem oracle_unitary : oracle ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem near_unitary signal_unitary
private theorem basis_unitary : basisB ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basisB, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]
private theorem signal_close : ‖signal-1‖ ≤ (1/32 : ℝ) := by
  have h := l2_norm_mul_sub_mul_le phaseD nearR 1 1
  have hr := l2_norm_unitary_le_one near_unitary
  have hi := (l2_norm_one_le (I := Fin 3))
  have hp := mul_le_mul_of_nonneg_left hr (norm_nonneg (phaseD-1))
  have hq := mul_le_mul_of_nonneg_right hi (norm_nonneg (nearR-1))
  simp only [Matrix.one_mul] at h
  change ‖signal-1‖ ≤ _ at h
  nlinarith [near_close, phase_close]
private theorem oracle_close : ‖oracle-nearR‖ ≤ (1/32 : ℝ) := by
  have h := (norm_mul_le nearR (signal-1)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one near_unitary)).trans signal_close)
  simpa only [oracle, Matrix.mul_sub, Matrix.mul_one] using h
private theorem relative_eq : nearR.conjTranspose * oracle = signal := by
  have h : nearR.conjTranspose*nearR = 1 := Matrix.mem_unitaryGroup_iff'.mp near_unitary
  change nearR.conjTranspose*(nearR*signal) = signal
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]
private noncomputable def actualZ : ℂ :=
  (basisB.conjTranspose*(nearR.conjTranspose*oracle)*basisB) 0 0 *
    star ((basisB.conjTranspose*(nearR.conjTranspose*oracle)*basisB) 1 1)
private theorem actual_z_eq : actualZ = ((32768/32769 : ℂ)^2)*phase := by
  unfold actualZ
  rw [relative_eq]
  norm_num [basisB, signal, phaseD, nearR, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
-- This signal is nonreal, with nonzero leakage from both signal directions.
example : actualZ.im > 1/256 ∧ signal 0 (⟨2, by decide⟩ : Fin 3) ≠ 0 ∧ signal 1 (⟨2, by decide⟩ : Fin 3) ≠ 0 := by
  rw [actual_z_eq]
  constructor
  · norm_num [phase, Complex.mul_re, Complex.mul_im]
  · constructor
    · intro h
      have hh := congrArg Complex.re h
      norm_num [signal, phaseD, nearR, phase, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_succ] at hh
    · norm_num [signal, phaseD, nearR, phase, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_succ]

-- The actual phase, not zero or a unit-visibility idealization, is recovered.
example : 23/24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord 8 =>
      |fiveScheduledEstimate 8 omega-actualZ.arg| ≤ Real.pi/2048),
    fiveScheduledMass basisB oracle nearR 0 1 2 (by decide) 8 omega := by
  have h := five_calibrated_phase_success basisB oracle nearR basis_unitary oracle_unitary near_unitary
    0 1 2 (by decide) (1/32) (by norm_num) ⟨1, by simp, by simpa using oracle_close⟩ 8
    (by norm_num)
  simpa only [actualZ, show (8*(2 : ℝ)^8)=2048 by norm_num] using h

-- Full public type: no H, initial-arg, ideal-mean, or visibility certificate is supplied.
example {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ) (hd : δ ≤ 1/32)
    (hc : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U-ζ•U0‖ ≤ δ)
    (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1/4)
    (hw : (2:ℝ)^(ramseyFinalLevel tau)*δ^2 ≤ 1/4) :
    let L := ramseyFinalLevel tau
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    (23/24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |fiveScheduledEstimate L omega-z.arg| ≤ tau),
      fiveScheduledMass B U U0 p m zero hpm L omega) ∧
    (∀ r : FiveFreshCoins (ramseySchedulePower L),
      (freshDataQueries (fiveScheduledProgram B U0 p m zero L r) : ℝ) < 10000/tau) :=
  five_calibrated_phase_success_and_queries B U U0 hB hU hU0 p m zero hpm δ hd hc tau ht0 ht1 hw

example {d : ℕ} (B U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (L : ℕ) :
    23/24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |fiveScheduledEstimate L omega| ≤ Real.pi/(8*(2:ℝ)^L)),
      fiveScheduledMass B U0 U0 p m zero hpm L omega := by
  have h := five_calibrated_phase_success B U0 U0 hB hU0 hU0 p m zero hpm 0
    (by norm_num) ⟨1, by simp, by simp⟩ L (by simp)
  have h0 : U0.conjTranspose*U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU0
  have hb : B.conjTranspose*B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  simpa only [h0, Matrix.mul_one, hb, Matrix.one_apply_eq, star_one, mul_one,
    Complex.arg_one, sub_zero] using h

example : 23/24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord 0 =>
      |fiveScheduledEstimate 0 omega-actualZ.arg| ≤ Real.pi/8),
    fiveScheduledMass basisB oracle nearR 0 1 2 (by decide) 0 omega := by
  have h := five_calibrated_phase_success basisB oracle nearR basis_unitary oracle_unitary near_unitary
    0 1 2 (by decide) (1/32) (by norm_num) ⟨1, by simp, by simpa using oracle_close⟩ 0 (by norm_num)
  simpa only [actualZ, pow_zero, mul_one] using h

#print axioms ramsey_atan2_pos_scale
#print axioms ramsey_atan2_damped_accuracy
#print axioms five_signal_power_parts
#print axioms five_damped_unwrap_accuracy
#print axioms five_scheduled_phase_success
#print axioms five_basis_residual_close
#print axioms five_basis_signal_close
#print axioms five_basis_phase_range
#print axioms five_calibrated_phase_success
#print axioms five_calibrated_phase_success_and_queries
