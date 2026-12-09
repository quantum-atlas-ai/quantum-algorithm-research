import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeComplementTransport
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Strict complementary target and clipped scalar report consumers

The original complex rank-one projector has off-diagonal entries ±12i/25.
On the normalized input ket zero and the identity oracle its actual outcome
masses are 9/25 and 16/25, whereas its amplitudes are 3/5 and 4/5.
The scalar consumers include observations on both sides of the interval,
both true-amplitude endpoints, and exact observations with zero error.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.AmplitudeComplementTransportRegression

open Qatlib Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Classical

-- Independently bind every parameter and premise of all three frozen contracts.
example {I : Type*} [Fintype I] [DecidableEq I]
    (Pi U : Matrix I I ℂ) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    poissonBlockAmplitude (1 - Pi) v U =
      Real.sqrt (1 - (poissonBlockAmplitude Pi v U) ^ 2) :=
  poisson_complement_amplitude Pi U hPi hU v hv

example (alpha beta a x epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta)
    (hb : beta < 1) (halpha : alpha ≤ a) (hbeta : a ≤ beta)
    (he : 0 ≤ epsilon) (herr : |x - a| ≤ epsilon) :
    |poissonComplementReport alpha beta x - Real.sqrt (1 - a ^ 2)| ≤
      (beta / Real.sqrt (1 - beta ^ 2)) * epsilon :=
  poisson_complement_report_error alpha beta a x epsilon ha hab hb halpha hbeta he herr

example (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) :
    0 < Real.sqrt (1 - beta ^ 2) ∧
      Real.sqrt (1 - beta ^ 2) < Real.sqrt (1 - alpha ^ 2) ∧
      Real.sqrt (1 - alpha ^ 2) < 1 :=
  poisson_complement_interval alpha beta ha hab hb

example (alpha beta x : ℝ) : poissonComplementReport alpha beta x =
    Real.sqrt (1 - (max alpha (min beta x)) ^ 2) := rfl

private noncomputable def complexTarget : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  Fin.cases (3 / 5 : ℂ) (fun _ => 4 * Complex.I / 5)

private theorem target_normalized : Qatlib.Foundations.PureStateMath.Normalized complexTarget := by
  rw [normalized_iff_inner_self]
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, complexTarget, Fin.sum_univ_succ,
    Complex.star_def, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]

private noncomputable def originalPi : Operator 2 := outerProduct complexTarget

private theorem original_projector : IsOrthogonalProjector originalPi :=
  isOrthogonalProjector_outerProduct target_normalized

-- In particular, this target is not diagonal in the original data basis.
example : originalPi 0 1 = -12 * Complex.I / 25 ∧
    originalPi 1 0 = 12 * Complex.I / 25 ∧
    originalPi 0 1 ≠ 0 := by
  change (3/5:ℂ)*star (4*Complex.I/5) = -12*Complex.I/25 ∧
    (4*Complex.I/5)*star (3/5:ℂ) = 12*Complex.I/25 ∧
    (3/5:ℂ)*star (4*Complex.I/5) ≠ 0
  norm_num [Complex.star_def, Complex.ext_iff, map_ofNat]

private theorem projected_mass :
    branchMass (ApplyGate originalPi
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) = (9 / 25 : ℝ) := by
  have hinner : Qatlib.Foundations.PureStateMath.Inner complexTarget (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = (3 / 5 : ℂ) := by
    norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, complexTarget, Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_succ,
      Complex.star_def, map_ofNat]
  change Qatlib.Foundations.PureStateMath.MeasureProb (outerProduct complexTarget *ᵥ
    ((1 : Operator 2) *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))) Finset.univ = _
  rw [Matrix.one_mulVec, outerProduct_mulVec, hinner, measureProb_smul,
    measureProb_univ target_normalized]
  rw [show (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

private theorem complementary_mass :
    branchMass (ApplyGate (1 - originalPi)
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) = (16 / 25 : ℝ) := by
  have hmass := projectiveBranchMass_add original_projector
    (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))
  change branchMass (ApplyGate (1 - originalPi)
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) +
    branchMass (ApplyGate originalPi
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) =
    Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))) Finset.univ at hmass
  rw [projected_mass, measureProb_univ
    (normalized_applyGate (Matrix.unitaryGroup (Fin 2) ℂ).one_mem
      (normalized_ket (0 : Fin 2)))] at hmass
  linarith only [hmass]

private theorem original_amplitude :
    poissonBlockAmplitude originalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2) = 3 / 5 := by
  unfold poissonBlockAmplitude
  rw [projected_mass, show (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (3 / 5 : ℝ))]

private theorem complementary_amplitude :
    poissonBlockAmplitude (1 - originalPi) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2) =
      4 / 5 := by
  rw [poisson_complement_amplitude originalPi (1 : Operator 2) original_projector
    (Matrix.unitaryGroup (Fin 2) ℂ).one_mem (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))
    (normalized_ket (0 : Fin 2)), original_amplitude,
    show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (4 / 5 : ℝ))]

example : 0 < branchMass (ApplyGate originalPi
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) ∧
    0 < branchMass (ApplyGate (1 - originalPi)
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) := by
  rw [projected_mass, complementary_mass]
  norm_num

example : poissonBlockAmplitude originalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2) ≠
    branchMass (ApplyGate originalPi
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) ∧
    poissonBlockAmplitude (1 - originalPi) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2) ≠
    branchMass (ApplyGate (1 - originalPi)
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) := by
  rw [original_amplitude, complementary_amplitude, projected_mass, complementary_mass]
  norm_num

-- Clipping produces the endpoint reports even for far out-of-range observations.
example : poissonComplementReport (3 / 5) (4 / 5) (-7) = 4 / 5 := by
  unfold poissonComplementReport
  rw [min_eq_right (by norm_num : (-7 : ℝ) ≤ 4 / 5),
    max_eq_left (by norm_num : (-7 : ℝ) ≤ 3 / 5),
    show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (4 / 5 : ℝ))]

example : poissonComplementReport (3 / 5) (4 / 5) 8 = 3 / 5 := by
  unfold poissonComplementReport
  rw [min_eq_left (by norm_num : (4 / 5 : ℝ) ≤ 8),
    max_eq_right (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5),
    show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (3 / 5 : ℝ))]

example : |poissonComplementReport (3 / 5) (4 / 5) (-7) -
      Real.sqrt (1 - (3 / 5 : ℝ) ^ 2)| ≤
    ((4 / 5 : ℝ) / Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)) * (38 / 5) :=
  poisson_complement_report_error (3 / 5) (4 / 5) (3 / 5) (-7) (38 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example : |poissonComplementReport (3 / 5) (4 / 5) 8 -
      Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)| ≤
    ((4 / 5 : ℝ) / Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)) * (36 / 5) :=
  poisson_complement_report_error (3 / 5) (4 / 5) (4 / 5) 8 (36 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

-- Zero error at both closed promise endpoints consumes the actual error theorem.
example (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) :
    |poissonComplementReport alpha beta alpha - Real.sqrt (1 - alpha ^ 2)| ≤ 0 := by
  simpa only [mul_zero] using poisson_complement_report_error
    alpha beta alpha alpha 0 ha hab hb le_rfl hab.le le_rfl (by simp)

example (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) :
    |poissonComplementReport alpha beta beta - Real.sqrt (1 - beta ^ 2)| ≤ 0 := by
  simpa only [mul_zero] using poisson_complement_report_error
    alpha beta beta beta 0 ha hab hb hab.le le_rfl le_rfl (by simp)

-- Algebraic zero/one endpoints are outside the strict interior interval contract.
example : poissonComplementReport 0 1 0 = 1 ∧
    poissonComplementReport 0 1 1 = 0 := by
  norm_num [poissonComplementReport]

-- An empty physical register has no normalized input. Its total algebraic
-- amplitude definition still gives zero for either target, without that premise.
example (Pi U : Matrix (Fin 0) (Fin 0) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin 0)) :
    poissonBlockAmplitude Pi v U = 0 ∧ poissonBlockAmplitude (1 - Pi) v U = 0 := by
  simp [poissonBlockAmplitude, Qatlib.Foundations.PureStateMath.MeasureProb]

#print axioms poisson_complement_amplitude
#print axioms poisson_complement_report_error
#print axioms poisson_complement_interval
#print axioms projected_mass
#print axioms complementary_mass
#print axioms original_amplitude
#print axioms complementary_amplitude

end Qatlib.Tests.AmplitudeComplementTransportRegression
