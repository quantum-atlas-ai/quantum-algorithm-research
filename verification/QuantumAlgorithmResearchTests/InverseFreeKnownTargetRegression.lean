import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetPromises
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
namespace Qatlib.Tests.InverseFreeKnownTargetRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

private noncomputable def target : Operator 3 := !![1,0,0; 0,1,0; 0,0,0]
private noncomputable def cal : Operator 3 := !![1,0,0; 0,Complex.I,0; 0,0,-1]
private noncomputable def anchor : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![3/5, 0, 4*Complex.I/5]
private noncomputable def direction : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![4/5, 0, -3*Complex.I/5]
private noncomputable def fifth : Operator 3 := !![0,0,0; 0,1,0; 0,0,0]

private theorem target_valid : IsOrthogonalProjector target := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [target, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
private theorem cal_unitary : cal ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cal, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
private theorem anchor_normalized : Qatlib.Foundations.PureStateMath.Normalized anchor := by
  rw [normalized_iff_inner_self]
  norm_num [anchor, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
private theorem base_eq : localBaseAmplitude target cal anchor = 3/5 := by
  have hsq : (localBaseAmplitude target cal anchor)^2=(9/25 : ℝ) := by
    rw [localBaseAmplitude, Qatlib.Concepts.BlockEncoding.Postselection.stateVector_norm_sq]
    norm_num [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, target, cal, anchor, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hp : 0 ≤ localBaseAmplitude target cal anchor := norm_nonneg _
  nlinarith
private theorem base_pos : 0 < localBaseAmplitude target cal anchor := by rw [base_eq]; norm_num
private theorem base_lt : localBaseAmplitude target cal anchor < 1 := by rw [base_eq]; norm_num
private theorem cal_adjoint : cal.conjTranspose=!![1,0,0; 0,-Complex.I,0; 0,0,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cal, Matrix.conjTranspose_apply]
private theorem direction_eq : localGradientDirection target cal anchor=direction := by
  have hs : Real.sqrt (1-(3/5:ℝ)^2)=4/5 := by
    rw [show 1-(3/5:ℝ)^2 = (4/5)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4/5)]
  have hpull : cal.conjTranspose *ᵥ (target *ᵥ (cal *ᵥ anchor)) = ![3/5,0,0] := by
    rw [cal_adjoint]
    funext i
    fin_cases i <;> norm_num [target, cal, anchor, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hphi : localGradientVector target cal anchor= ![1,0,0] := by
    rw [localGradientVector, base_eq, hpull]
    norm_num
  rw [localGradientDirection, base_eq, hs, hphi]
  funext i
  fin_cases i <;> norm_num [anchor, direction]
  ring
private theorem frame_eq : knownTargetFrame target cal anchor =
    !![3/5,4/5; 0,0; 4*Complex.I/5,-3*Complex.I/5] := by
  ext i j
  change (if j=0 then anchor i else localGradientDirection target cal anchor i) = _
  rw [direction_eq]
  fin_cases i <;> fin_cases j <;> norm_num [anchor, direction]
private theorem target_operator_eq : knownTargetOperator target cal=target := by
  rw [knownTargetOperator, cal_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [target, cal, Matrix.mul_apply, Fin.sum_univ_succ]
private theorem fifth_eq : knownFifthProjector target cal anchor=fifth := by
  rw [knownFifthProjector, knownTargetComplement, knownTargetProjector,
    rangeProjector, frame_eq, target_operator_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [target, fifth, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct,
      Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_succ, map_ofNat]
  ring

-- The fifth observable is genuinely nonzero for this original rank-two target.
example : knownFifthProjector target cal anchor 1 1=1 := by rw [fifth_eq]; rfl
example (p m : Fin 3) (hpm : p ≠ m) :
    knownTargetBasis target cal anchor p m ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    knownTargetBasis target cal anchor p m *ᵥ Qatlib.Foundations.PureStateMath.Ket p=anchor ∧
    knownTargetBasis target cal anchor p m *ᵥ Qatlib.Foundations.PureStateMath.Ket m=direction := by
  simpa only [direction_eq] using known_target_basis_columns target cal anchor target_valid cal_unitary
    anchor_normalized base_pos base_lt p m hpm

private noncomputable def rot : Operator 3 :=
  !![32768/32769, -1/32769, 256/32769;
     -1/32769, 32768/32769, 256/32769;
     -256/32769, -256/32769, 32767/32769]
private noncomputable def rotP : Operator 3 := !![1/2,1/2,0; 1/2,1/2,0; 0,0,1]
private noncomputable def phase : ℂ := (65535+512*Complex.I)/65537
private noncomputable def phaseD : Operator 3 := !![phase,0,0; 0,1,0; 0,0,1]
private noncomputable def firstP : Operator 3 := !![1,0,0; 0,0,0; 0,0,0]
private theorem rot_unitary : rot ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rot, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]
private theorem rotP_valid : IsOrthogonalProjector rotP := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]
private theorem rot_gram : (rot-1).conjTranspose*(rot-1)=(4/32769:ℂ)•rotP := by
  simp only [Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rot, rotP, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Fin.sum_univ_succ, map_ofNat]
private theorem rot_close : ‖rot-1‖ ≤ (1/64:ℝ) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (rot-1)
  rw [rot_gram, norm_smul] at h
  have hn : ‖(4/32769:ℂ)‖=(4/32769:ℝ) := by norm_num
  rw [hn] at h
  have hp := IsStarProjection.norm_le rotP rotP_valid
  nlinarith [norm_nonneg (rot-1)]
private theorem phase_unitary : phaseD ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseD, phase, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
private theorem firstP_valid : IsOrthogonalProjector firstP := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [firstP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
private theorem phase_gram : (phaseD-1).conjTranspose*(phaseD-1)=(4/65537:ℂ)•firstP := by
  simp only [Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseD, phase, firstP, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sub_apply, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
private theorem phase_close : ‖phaseD-1‖ ≤ (1/64:ℝ) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (phaseD-1)
  rw [phase_gram, norm_smul] at h
  have hn : ‖(4/65537:ℂ)‖=(4/65537:ℝ) := by norm_num
  rw [hn] at h
  have hp := IsStarProjection.norm_le firstP firstP_valid
  nlinarith [norm_nonneg (phaseD-1)]
private noncomputable def residual : Operator 3 := phaseD*rot
private noncomputable def oracle : Operator 3 := cal*residual
private theorem oracle_unitary : oracle ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem cal_unitary
    ((Matrix.unitaryGroup _ _).mul_mem phase_unitary rot_unitary)
private theorem residual_eq : cal.conjTranspose*oracle=residual := by
  have hc : cal.conjTranspose*cal=1 := Matrix.mem_unitaryGroup_iff'.mp cal_unitary
  rw [oracle, ← Matrix.mul_assoc, hc, Matrix.one_mul]
private theorem oracle_close : ‖oracle-cal‖ ≤ (1/32:ℝ) := by
  have hres : ‖residual-1‖ ≤ (1/32:ℝ) := by
    have h := l2_norm_mul_sub_mul_le phaseD rot 1 1
    have hr := l2_norm_unitary_le_one rot_unitary
    have hp := mul_le_mul_of_nonneg_left hr (norm_nonneg (phaseD-1))
    have hq := mul_le_mul_of_nonneg_right (l2_norm_one_le (I := Fin 3)) (norm_nonneg (rot-1))
    simp only [Matrix.one_mul] at h
    change ‖residual-1‖ ≤ _ at h
    nlinarith [rot_close, phase_close]
  have h := (norm_mul_le cal (residual-1)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one cal_unitary)).trans hres)
  simpa only [oracle, Matrix.mul_sub, Matrix.mul_one] using h

-- This is the exact actual single-query fifth probability, including complex interference.
example : polarLeakageProbability (knownFifthProjector target cal anchor) oracle cal
    (knownTargetFrame target cal anchor) 2 0 true = 1048585/26845184025 := by
  rw [polarLeakageProbability, known_target_fifth_run, residual_eq, fifth_eq]
  norm_num [ProjectiveBranchMass, ProjectiveBranch, ApplyGate, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, Complex.sq_norm, Complex.normSq_apply, fifth,
    residual, phaseD, rot, anchor, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

example :
    (∀ k : Fin 4, (∑ b : Bool, polarLeakageProbability (knownTargetComplement target cal anchor)
      oracle cal (knownTargetFrame target cal anchor) 2 k b)=1 ∧
      polarLeakageProbability (knownTargetComplement target cal anchor) oracle cal
        (knownTargetFrame target cal anchor) 2 k true ≤ (1/32:ℝ)^2) ∧
    ((∑ b : Bool, polarLeakageProbability (knownFifthProjector target cal anchor) oracle cal
      (knownTargetFrame target cal anchor) 2 0 b)=1 ∧
      polarLeakageProbability (knownFifthProjector target cal anchor) oracle cal
        (knownTargetFrame target cal anchor) 2 0 true ≤ (1/32:ℝ)^2) :=
  known_target_leakage_probabilities target cal anchor target_valid cal_unitary anchor_normalized
    base_pos base_lt oracle oracle_unitary 2 (1/32) ⟨1, by simp, by simpa using oracle_close⟩

private theorem original_interval : (1/2:ℝ) ≤ localBaseAmplitude target oracle anchor ∧
    localBaseAmplitude target oracle anchor ≤ (3/4:ℝ) := by
  have hc : ‖oracle-(1:ℂ)•cal‖ ≤ (1/32:ℝ) := by simpa using oracle_close
  have he := abs_le.mp ((local_amplitude_projective_lipschitz 3 target oracle cal anchor
    target_valid anchor_normalized 1 (by simp)).trans hc)
  rw [base_eq] at he
  constructor <;> linarith

-- Every Pauli axis uses a produced full-space basis and the actual oracle program.
example (j : Fin 3) (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let B := knownTargetAxisBasis target cal anchor 0 2 j
    let z := polarAxisProduct (knownResidualCompression target oracle cal anchor) j
    (253/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveRepeatedRecord 3 (1/32) tau =>
        |fiveConfidentEstimate (1/32) tau omega-z.arg| ≤ tau),
      fiveRepeatedMass B oracle cal 0 2 1 (by decide) 3 (1/32) tau omega) ∧
    (∀ r : FiveFreshCoins (fiveRepeatedPower 3 (1/32) tau),
      (freshDataQueries (fiveRepeatedProgram B cal 0 2 1 3 (1/32) tau r) : ℝ) ≤
        600000*(1/tau+(1/32:ℝ)^2/tau^2)) :=
  promised_target_axis_success_and_queries target oracle cal anchor target_valid oracle_unitary cal_unitary
    anchor_normalized (1/2) (3/4) (by norm_num) (by norm_num) original_interval.1 original_interval.2
    0 2 1 (by decide) j (1/32) tau (by norm_num) (by norm_num)
    ⟨1, by simp, by simpa using oracle_close⟩ ht0 ht1

-- The exact identity is already about the original Hilbert target, not merely phase accuracy.
example : (localBaseAmplitude target oracle anchor)^2 =
    ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (knownTargetCompression target cal anchor *ᵥ
      (knownResidualCompression target oracle cal anchor *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))‖^2 +
    polarLeakageProbability (knownFifthProjector target cal anchor) oracle cal
      (knownTargetFrame target cal anchor) 2 0 true :=
  known_target_amplitude_split target oracle cal anchor target_valid cal_unitary anchor_normalized
    base_pos base_lt 2

#print axioms known_target_frame_isometry
#print axioms known_target_frame_invariant
#print axioms known_fifth_projector_valid
#print axioms known_target_leakage_probabilities
#print axioms known_target_axis_compression
#print axioms known_target_axis_success_and_queries
#print axioms known_target_residual_gram
#print axioms known_target_amplitude_split
end Qatlib.Tests.InverseFreeKnownTargetRegression
