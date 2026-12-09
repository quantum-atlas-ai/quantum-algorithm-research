import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseVisibility
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA

set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Matrix.Norms.L2Operator

example {d : ℕ} (U U0 : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m : Fin d) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (δ : ℝ) (hc : ‖U - ζ • U0‖ ≤ δ) (q : ℕ) :
    let z := (U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m)
    1 - (q : ℝ) * δ^2 ≤ ‖z^q‖ ∧ ‖z^q‖ ≤ 1 :=
  five_phase_visibility_power U U0 hU hU0 p m δ ⟨ζ, hζ, hc⟩ q

private noncomputable def leakR : Operator 3 :=
  !![200/201, -1/201, 20/201; -1/201, 200/201, 20/201; -20/201, -20/201, 199/201]
private noncomputable def leakP : Operator 3 :=
  !![1/2, 1/2, 0; 1/2, 1/2, 0; 0, 0, 1]

private theorem leak_unitary : leakR ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leakR, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]

private theorem leak_projection : IsOrthogonalProjector leakP := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [leakP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]

private theorem leak_error_gram :
    (leakR - 1).conjTranspose * (leakR - 1) = (4/201 : ℂ) • leakP := by
  simp only [Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leakR, leakP, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Fin.sum_univ_succ, map_ofNat]

private theorem leak_close : ‖leakR - 1‖ ≤ (1/5 : ℝ) := by
  have hg := Matrix.l2_opNorm_conjTranspose_mul_self (leakR - 1)
  rw [leak_error_gram, norm_smul] at hg
  have hn : ‖(4/201 : ℂ)‖ = (4/201 : ℝ) := by norm_num
  rw [hn] at hg
  have hp := IsStarProjection.norm_le leakP leak_projection
  nlinarith [norm_nonneg (leakR - 1)]

-- Both signal coordinates exchange amplitude with the complementary third level.
example : leakR 0 2 ≠ 0 ∧ leakR 1 2 ≠ 0 := by
  change (20/201 : ℂ) ≠ 0 ∧ (20/201 : ℂ) ≠ 0
  norm_num

example : 3/4 ≤ ‖(leakR 0 0 * star (leakR 1 1))^6‖ := by
  have h := five_phase_visibility_power leakR 1 leak_unitary
    (Matrix.unitaryGroup _ _).one_mem 0 1 (1/5) ⟨1, by simp, by simpa using leak_close⟩ 6
  have hn : (3/4 : ℝ) ≤ 1 - 6 * (1/5)^2 := by norm_num
  have h1 : (1 : ℝ) - 6 * (1/5)^2 ≤ ‖(leakR 0 0 * star (leakR 1 1))^6‖ := by
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Nat.cast_ofNat] using h.1
  exact hn.trans h1

-- Same executed nonzero-depth Born experiment, prepared from the third basis label.
example :
    let x := 2 * fivePhaseOutcomeMass leakR 1 0 1 2 (by decide) (fivePhaseInput 0 1) 6 false true - 1
    let y := 2 * fivePhaseOutcomeMass leakR 1 0 1 2 (by decide) (fivePhaseInput 0 1) 6 true true - 1
    9/16 ≤ x^2 + y^2 ∧ x^2 + y^2 ≤ 1 :=
  five_phase_born_radius leakR 1 leak_unitary (Matrix.unitaryGroup _ _).one_mem
    0 1 2 (by decide) (1/5) ⟨1, by simp, by simpa using leak_close⟩ 6 (by norm_num)

private noncomputable def phaseB : Operator 3 := Matrix.diagonal ![1, Complex.I, 1]
private theorem phase_unitary : phaseB ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseB, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]

example : phaseB * leakR ≠ leakR * phaseB := by
  intro h
  have hi := congrArg (fun M : Operator 3 => (M 0 1).im) h
  norm_num [phaseB, leakR, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ] at hi

private theorem doubled_close : ‖leakR * leakR - leakR‖ ≤ (1/5 : ℝ) := by
  have h := (norm_mul_le leakR (leakR - 1)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one leak_unitary)).trans leak_close)
  simpa only [Matrix.mul_sub, Matrix.mul_one] using h

-- Nonidentity calibration and a complex, noncommuting known basis, still using original U.
example :
    let x := 2 * (∑ r, fiveBasisJointMass phaseB (leakR * leakR) leakR 0 1 2 (by decide)
      (fivePhaseInput 0 1) 6 false r true) - 1
    let y := 2 * (∑ r, fiveBasisJointMass phaseB (leakR * leakR) leakR 0 1 2 (by decide)
      (fivePhaseInput 0 1) 6 true r true) - 1
    9/16 ≤ x^2 + y^2 ∧ x^2 + y^2 ≤ 1 :=
  five_basis_born_radius phaseB (leakR * leakR) leakR phase_unitary
    ((Matrix.unitaryGroup _ _).mul_mem leak_unitary leak_unitary) leak_unitary
    0 1 2 (by decide) (1/5) ⟨1, by simp, by simpa using doubled_close⟩ 6 (by norm_num)

example {d : ℕ} (U0 : Operator d) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m : Fin d) (q : ℕ) :
    ‖(((U0.conjTranspose * U0) p p * star ((U0.conjTranspose * U0) m m))^q)‖ = 1 := by
  have h := five_phase_visibility_power U0 U0 hU0 hU0 p m 0 ⟨1, by simp, by simp⟩ q
  norm_num only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at h
  exact le_antisymm h.2 h.1

-- The zero-query path remains in the complete physical law for any two unitaries.
example {d : ℕ} (U U0 : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) :
    2 * fivePhaseOutcomeMass U U0 p m zero hpm (fivePhaseInput p m) 0 false true - 1 = 1 := by
  rw [five_phase_ramsey_mean U U0 hU hU0 p m zero hpm 0 false]
  simp [fivePhaseQuadrature]

example {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ)
    (hc : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ)
    (q : ℕ) (hw : (q : ℝ) * δ^2 ≤ 1/4) :
    let x := 2 * (∑ r, fiveBasisJointMass B U U0 p m zero hpm (fivePhaseInput p m) q false r true) - 1
    let y := 2 * (∑ r, fiveBasisJointMass B U U0 p m zero hpm (fivePhaseInput p m) q true r true) - 1
    9/16 ≤ x^2 + y^2 ∧ x^2 + y^2 ≤ 1 :=
  five_basis_born_radius B U U0 hB hU hU0 p m zero hpm δ hc q hw

#print axioms projective_diagonal_norm_bounds
#print axioms five_phase_visibility_bounds
#print axioms five_phase_visibility_power
#print axioms five_phase_born_radius
#print axioms five_basis_visibility_power
#print axioms five_basis_born_radius
