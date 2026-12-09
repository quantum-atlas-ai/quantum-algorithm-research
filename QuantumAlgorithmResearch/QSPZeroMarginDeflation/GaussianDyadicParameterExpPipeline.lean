import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterExpPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExpPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same-execution composition of the paid global plan and full scalar exp.
The two older public records are projections, not separately executed runs. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_parameter_exp_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterExpFiniteRun d t input).previous = generalFloorExtendedExpFiniteRun d t input := by
  dsimp only [generalFloorParameterExpFiniteRun]
  rw [gaussian_parameter_scan_value]
  rfl

theorem gaussian_parameter_exp_finite_erase (d t : ℕ) (input : GaussianDyadicArray d) :
    gaussianParameterExpErase (generalFloorParameterExpFiniteRun d t input) =
      generalFloorParameterScanFiniteRun d t input := by
  dsimp only [gaussianParameterExpErase]
  rw [gaussian_parameter_exp_finite_previous, gaussian_extended_exp_finite_previous,
    gaussian_split_control_finite_previous, ← gaussian_parameter_control_finite_previous]
  rfl

/-- G262: recover both full public records and the actual plan's exact fee. -/
theorem gaussian_parameter_exp_finite_records (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := generalFloorParameterExpFiniteRun d t input
    r.previous = generalFloorExtendedExpFiniteRun d t input ∧
    gaussianParameterExpErase r = generalFloorParameterScanFiniteRun d t input ∧
    r.parameterCharge = (gaussianParameterScan d t).charge :=
  ⟨gaussian_parameter_exp_finite_previous d t input, gaussian_parameter_exp_finite_erase d t input, rfl⟩

/-- G263: same all-circle output, now including the actual parameter fee. -/
theorem gaussian_parameter_exp_finite_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterExpFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorExtendedExpFiniteRun d t input ∧
  gaussianParameterExpErase r = generalFloorParameterScanFiniteRun d t input ∧
  r.parameterCharge = (gaussianParameterScan d t).charge ∧
  r.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.previous.previous.previous.previous.previous.sourceCharge + r.previous.previous.previous.previous.previous.fftCharge +
    r.previous.previous.previous.previous.previous.pointCharge + r.previous.previous.previous.previous.previous.outputCharge +
    r.previous.previous.previous.previous.controlCharge + r.previous.previous.previous.logCharge + r.previous.previous.splitCharge +
    r.previous.extraCharge + r.parameterCharge ≤ (2 : ℕ) ^ 109 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let m := (d + 1).size
  let S := t + m + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7
  let r := generalFloorParameterExpFiniteRun d t input
  have hr := gaussian_parameter_exp_finite_records d t input
  have h := gaussian_extended_exp_finite_certificate d t input hd hP
  rw [← hr.1] at h
  dsimp only
  refine ⟨hr.1, hr.2.1, hr.2.2, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hm : m ≤ A := by dsimp only [m, A, v]; omega
  have hS : S ≤ A := by dsimp only [S, m, A, v, s]; omega
  have hbits : S.size ≤ A := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hS
  have hp := gaussian_parameter_scan_charge d t
  change r.parameterCharge ≤ 4096 + 8 * m + 512 * S.size at hp
  have hparam : r.parameterCharge ≤ 1024 * A := by omega
  have hA7 : A ≤ A ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 1 ≤ 7)
  have hAN : A ≤ 2 ^ k * A ^ 7 := hA7.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hparamB : r.parameterCharge ≤ 1024 * B :=
    hparam.trans (Nat.mul_le_mul_left 1024 (hAN.trans (by dsimp only [B]; omega)))
  have hold := h.2.2.2.2
  change _ ≤ (2 : ℕ) ^ 108 * B at hold
  change _ ≤ (2 : ℕ) ^ 109 * B
  calc
    _ ≤ (2 : ℕ) ^ 108 * B + 1024 * B := Nat.add_le_add hold hparamB
    _ = ((2 : ℕ) ^ 108 + 1024) * B := by ring
    _ ≤ (2 : ℕ) ^ 109 * B := Nat.mul_le_mul_right B (by norm_num)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
