import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPiScans
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AmplitudeCore.PreparedReadout

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimPiScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G248: literal full record equality, not merely its rational interpretation.
example : ∀ D n : ℕ,
    (gaussianScanAtanLoop D n).value = gaussianAtanIntegerRun D n :=
  gaussian_scan_atan_loop_value
#print axioms gaussian_scan_atan_loop_value

-- G249: strict step range and explicit initialization condition, including n=0.
example : ∀ D n W : ℕ, D.size ≤ W →
    (∀ i : ℕ, i < n → ∀ z ∈ gaussianAtanIntegerWork D i, z.natAbs.size ≤ W) →
    (gaussianScanAtanLoop D n).charge ≤ 65536 * (n + 1) * (W + (n + 1).size + 16) ^ 2 :=
  gaussian_scan_atan_loop_charge
#print axioms gaussian_scan_atan_loop_charge

-- G250: original complete fraction and all three original pi work conditions.
example : ∀ k W : ℕ,
    (gaussianScanIntegerPi k).value = gaussianIntegerPi k ∧
    ((∀ i : ℕ, i < k + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) ∧
     (∀ i : ℕ, i < k + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) ∧
     (∀ z ∈ gaussianPiWork k, z.natAbs.size ≤ W) →
     (gaussianScanIntegerPi k).charge ≤ 262144 * (k + 4) * (W + (k + 4).size + 16) ^ 2) :=
  gaussian_scan_integer_pi_certificate
#print axioms gaussian_scan_integer_pi_certificate
#print axioms gaussian_scan_integer_pi_value

-- G251: no external bit, positivity, accuracy, cutoff or validity promise.
example : ∀ k : ℕ,
    (gaussianScanIntegerPi k).charge ≤ 2 ^ 40 * (k + 16) ^ 5 :=
  gaussian_scan_integer_pi_charge
#print axioms gaussian_scan_integer_pi_charge

-- The original direct-phase predicate can consume the conditional fee.
example (b level j W : ℕ) (h : GaussianDirectPhaseWorkBounded b level j W) :
    (gaussianScanIntegerPi (b + 4)).charge ≤
      262144 * (b + 8) * (W + (b + 8).size + 16) ^ 2 :=
  gaussian_scan_integer_pi_direct_phase_charge b level j W h
#print axioms gaussian_scan_integer_pi_direct_phase_charge

-- Initialization, the negative step, and the subsequent positive step retain
-- all old counters and signed numerators. Zero denominator is also supported.
example (D : ℕ) : (gaussianScanAtanLoop D 0).value = ⟨1, 1, 0, 1, 0, 0⟩ := rfl
example : (gaussianScanAtanLoop 5 1).value = ⟨1, 25, 5, -1, 7, 1⟩ := by
  rw [gaussian_scan_atan_loop_value]; rfl
example : (gaussianScanAtanLoop 5 2).value = ⟨3, 1875, 370, 1, 14, 2⟩ := by
  rw [gaussian_scan_atan_loop_value]; rfl
example : (gaussianScanAtanLoop 5 3).value = ⟨15, 234375, 46265, -1, 21, 3⟩ := by
  rw [gaussian_scan_atan_loop_value]; rfl
example : (gaussianScanAtanLoop 239 1).value = ⟨1, 57121, 239, -1, 7, 1⟩ := by
  rw [gaussian_scan_atan_loop_value]; rfl
example : (gaussianScanAtanLoop 0 2).value = ⟨3, 0, 0, 1, 14, 2⟩ := by
  rw [gaussian_scan_atan_loop_value]; rfl
example : (gaussianScanAtanLoop 0 0).charge ≤ 65536 * (0 + 1) * (0 + (0 + 1).size + 16) ^ 2 :=
  gaussian_scan_atan_loop_charge 0 0 0 (by decide) (by intros; omega)

-- Equality with the certified rational Machin approximation, at arbitrary
-- precision and at the k=0 boundary (which still executes three terms).
example (k : ℕ) :
    (((gaussianScanIntegerPi k).value.numerator : ℚ) /
      (gaussianScanIntegerPi k).value.denominator) = piRatApprox k := by
  rw [gaussian_scan_integer_pi_value]
  exact (gaussian_integer_pi_correct k).2.1
example :
    (((gaussianScanIntegerPi 0).value.numerator : ℚ) /
      (gaussianScanIntegerPi 0).value.denominator) = piRatApprox 0 := by
  rw [gaussian_scan_integer_pi_value]
  exact (gaussian_integer_pi_correct 0).2.1

end Qatlib.Tests.QSPNoReclaimPiScanRegression
