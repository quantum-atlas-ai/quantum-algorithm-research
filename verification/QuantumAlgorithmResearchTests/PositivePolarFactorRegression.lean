import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetCompatibility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MpsAdaptation.MpsTransfer

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PositivePolarFactorRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical Matrix.Norms.L2Operator ComplexOrder

example {N : Type*} [Fintype N] [DecidableEq N] (E : Matrix N N ℂ)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (hE : E.PosSemidef)
    (hcap : (q • (1 : Matrix N N ℂ)-E).PosSemidef) :
    IsUnit (positiveComplementSqrt E) ∧ ‖(positiveComplementSqrt E)⁻¹‖ ≤ 1/(1-q) :=
  positive_complement_sqrt_inverse E q hq hq1 hE hcap

example {N : Type*} [Fintype N] [DecidableEq N] (B E : Matrix N N ℂ)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (hE : E.PosSemidef)
    (hcap : (q • (1 : Matrix N N ℂ)-E).PosSemidef) (hgram : B.conjTranspose*B=1-E) :
    B * (positiveComplementSqrt E)⁻¹ ∈ Matrix.unitaryGroup N ℂ ∧
    (B * (positiveComplementSqrt E)⁻¹) * positiveComplementSqrt E = B :=
  positive_polar_factor B E q hq hq1 hE hcap hgram

-- The strict spectral margin matters: the endpoint E=I has a singular root.
example : ¬ IsUnit (positiveComplementSqrt (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp [positiveComplementSqrt]

private noncomputable def E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![3/4, 0]
private noncomputable def B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1/2, 0]
private theorem Epos : E.PosSemidef := by
  rw [E, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num [Complex.nonneg_iff]
private theorem Ecap : ((3/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)-E).PosSemidef := by
  have he : (3/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)-E =
      Matrix.diagonal (![0, 3/4] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [E, Matrix.one_apply, Matrix.diagonal_apply,
      RCLike.real_smul_eq_coe_mul]
  rw [he, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num [Complex.nonneg_iff]
private theorem gram : B.conjTranspose*B=1-E := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, E, Matrix.conjTranspose_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, map_ofNat]

example : polarUnitaryFromGram B E ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    polarUnitaryFromGram B E * positiveComplementSqrt E = B :=
  positive_polar_factor B E (3/4) (by norm_num) (by norm_num) Epos Ecap gram

example : B*E ≠ E*B := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  norm_num [B, E, Matrix.mul_apply, Fin.sum_univ_succ] at he

example : ‖(positiveComplementSqrt E)⁻¹‖ ≤ 4 := by
  have h := (positive_complement_sqrt_inverse E (3/4) (by norm_num) (by norm_num) Epos Ecap).2
  norm_num at h
  exact h

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta^2 < 1)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    let C := knownResidualCompression Pi U U0 v
    let G := knownTargetLeakageGram Pi U U0 v
    let S := positiveComplementSqrt G
    let V := C*S⁻¹
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V*S=C ∧ ‖S⁻¹‖ ≤ 1/(1-delta^2) :=
  known_target_polar_factor Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta^2 < 1)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    let B := knownResidualCompression Pi U U0 v
    let V := polarUnitaryFromGram B (knownTargetLeakageGram Pi U U0 v)
    ∃ z : ℂ, ‖z‖=1 ∧ ‖B-z • (1 : Operator 2)‖ ≤ delta ∧
      ‖V-z • (1 : Operator 2)‖ ≤ delta+delta^2 :=
  known_target_polar_locality Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc

-- The actual construction also specializes to the empty index type.
example (B : Matrix (Fin 0) (Fin 0) ℂ) :
    polarUnitaryFromGram B 0 ∈ Matrix.unitaryGroup (Fin 0) ℂ ∧
    polarUnitaryFromGram B 0 * positiveComplementSqrt 0 = B :=
  positive_polar_factor B 0 0 (by norm_num) (by norm_num) Matrix.PosSemidef.zero
    (by simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 0) (Fin 0) ℂ).PosSemidef))
    (Subsingleton.elim _ _)

#print axioms positive_complement_sqrt_inverse
#print axioms positive_polar_factor
#print axioms known_target_polar_factor
#print axioms known_target_polar_locality
end Qatlib.Tests.PositivePolarFactorRegression
