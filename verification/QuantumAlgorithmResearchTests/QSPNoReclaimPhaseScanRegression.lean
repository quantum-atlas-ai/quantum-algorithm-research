import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPhaseScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimPhaseScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G255: literal full record and no positivity or nonzero-divisor hypothesis.
example : ∀ (a : ℕ) (y : ℤ) (pi : GaussianLogFraction),
    (gaussianScanPhaseReduction a y pi).value = gaussianPhaseReduction a y pi :=
  gaussian_scan_phase_reduction_value
#print axioms gaussian_scan_phase_reduction_value

-- G256: actual old reduction work operands, including quotient and remainder.
example : ∀ (a K W : ℕ) (y : ℤ),
    (∀ z ∈ gaussianPhaseReductionWork a K y, z.natAbs.size ≤ W) →
    (gaussianScanPhaseReduction a y (gaussianIntegerPi K)).charge ≤
      32768 * (W + a + K + 32) ^ 2 :=
  gaussian_scan_phase_reduction_charge
#print axioms gaussian_scan_phase_reduction_charge

-- G257: the complete signed integer angle with the exact old precision.
example : ∀ (a : ℕ) (y : ℤ) (b : ℕ),
    (gaussianScanReducedAngle a y b).value = gaussianReducedAngle a y b :=
  gaussian_scan_reduced_angle_value
#print axioms gaussian_scan_reduced_angle_value

-- G258: precisely the five existing data-work conditions, with strict atan range.
example : ∀ (a : ℕ) (y : ℤ) (b W : ℕ),
    let K := b + y.natAbs.size + 2
    (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) →
    (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) →
    (∀ z ∈ gaussianPiWork K, z.natAbs.size ≤ W) →
    (∀ z ∈ gaussianPhaseReductionWork a K y, z.natAbs.size ≤ W) →
    (∀ z ∈ gaussianReducedAngleWork a y b, z.natAbs.size ≤ W) →
    (gaussianScanReducedAngle a y b).charge ≤
      1048576 * (K + 4) * (W + a + b + K + 32) ^ 2 :=
  gaussian_scan_reduced_angle_charge
#print axioms gaussian_scan_reduced_angle_charge
#print axioms gaussian_scan_signed_divmod_value

-- One divmod retains both results for either divisor sign and for zero.
example : (gaussianScanSignedDivMod (-57) 56).value = (-2, 55) := by
  rw [gaussian_scan_signed_divmod_value]; rfl
example : (gaussianScanSignedDivMod (-57) (-56)).value = (2, 55) := by
  rw [gaussian_scan_signed_divmod_value]; rfl
example : (gaussianScanSignedDivMod (-57) 0).value = (0, -57) := by
  rw [gaussian_scan_signed_divmod_value]; rfl
example : (gaussianScanSignedDivMod 57 (-56)).value = (-1, 1) := by
  rw [gaussian_scan_signed_divmod_value]; rfl
example : (gaussianScanSignedDivMod 0 (-56)).value = (0, 0) := by
  rw [gaussian_scan_signed_divmod_value]; rfl

-- Full-record boundary checks include the unchanged denominator field.
example : (gaussianScanPhaseReduction 2 (-19) ⟨7, 3⟩).value = ⟨-2, 55, 12⟩ := by
  rw [gaussian_scan_phase_reduction_value]; rfl
example : (gaussianScanPhaseReduction 2 (-19) ⟨-7, 3⟩).value = ⟨2, 55, 12⟩ := by
  rw [gaussian_scan_phase_reduction_value]; rfl
example : (gaussianScanPhaseReduction 2 (-19) ⟨0, 3⟩).value = ⟨0, -57, 12⟩ := by
  rw [gaussian_scan_phase_reduction_value]; rfl
example : (gaussianScanPhaseReduction 2 0 ⟨-7, 3⟩).value = ⟨0, 0, 12⟩ := by
  rw [gaussian_scan_phase_reduction_value]; rfl
example : (gaussianScanPhaseReduction 0 (-19) ⟨0, 0⟩).value = ⟨0, 0, 0⟩ := by
  rw [gaussian_scan_phase_reduction_value]; rfl

-- The quotient and remainder come from the same total division, even at zero.
example (a : ℕ) (y : ℤ) (pi : GaussianLogFraction) :
    (gaussianScanPhaseReduction a y pi).value.remainder +
      ((2 : ℤ) ^ (a + 1) * pi.numerator) *
        (gaussianScanPhaseReduction a y pi).value.quotient = y * pi.denominator := by
  rw [gaussian_scan_phase_reduction_value]
  exact Int.emod_add_mul_ediv _ _

example (a b : ℕ) :
    (gaussianScanReducedAngle a (-7) b).value = gaussianReducedAngle a (-7) b :=
  gaussian_scan_reduced_angle_value a (-7) b
example (a b : ℕ) : (gaussianScanReducedAngle a 0 b).value = 0 := by
  rw [gaussian_scan_reduced_angle_value]
  simp [gaussianReducedAngle, gaussianPhaseReduction]

end Qatlib.Tests.QSPNoReclaimPhaseScanRegression
