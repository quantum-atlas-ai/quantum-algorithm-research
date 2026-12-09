import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableEntryScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPTableEntryScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G293: complete frozen type.
example : ∀ (pi : GaussianLogFraction) (p level j : ℕ),
  let r := gaussianScanPhaseAngle pi p level j
  let S := p + level + j.size + pi.numerator.natAbs.size + pi.denominator.size + 16
  r.value = gaussianIntegerPhaseAngle pi p level j ∧ r.value.natAbs.size ≤ S ∧
  r.charge ≤ 65536 * S ^ 2 :=
  gaussian_scan_phase_angle_certificate
#print axioms gaussian_scan_phase_angle_certificate

-- G294: complete frozen type.
example : ∀ (pi : GaussianLogFraction) (b level j : ℕ),
  let r := gaussianScanDirectTwiddle pi b level j
  r.value = gaussianDirectTwiddle pi b level j ∧ GaussianScalarBits r.value (b + 1) :=
  gaussian_scan_direct_twiddle_records
#print axioms gaussian_scan_direct_twiddle_records

-- G295: complete frozen type.
example : ∀ (b level j W : ℕ),
  GaussianDirectPhaseWorkBounded b level j W →
  (gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j).charge ≤
    33554432 * (b + level + 88) * (W + 16) ^ 2 :=
  gaussian_scan_direct_twiddle_charge
#print axioms gaussian_scan_direct_twiddle_charge

-- G296: complete frozen type.
example : ∀ (b level : ℕ) (j : Fin (2 ^ level)),
  let r := gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j.val
  r.value = gaussianDirectTwiddle (gaussianIntegerPi (b + 4)) b level j.val ∧
  GaussianScalarBits r.value (b + 1) ∧ r.charge ≤ (2 : ℕ) ^ 46 * (b + level + 88) ^ 5 :=
  gaussian_scan_direct_twiddle_certificate
#print axioms gaussian_scan_direct_twiddle_certificate

example : (gaussianScanPhaseAngle ⟨3, 1⟩ 0 0 1).value = -3 := by decide
example : (gaussianScanPhaseAngle ⟨-3, 0⟩ 1 0 4).value = 0 := by decide
example (pi : GaussianLogFraction) (b l j : ℕ) :
    let p := gaussianScanNatAdd b 4
    let a := gaussianScanPhaseAngle pi p.value l j
    let e := gaussianScanIntegerExp p.value (0, a.value) 8 p.value
    let f := gaussianScanPhaseFinish p.value b e.value.value
    (gaussianScanDirectTwiddle pi b l j).value = f.value := rfl

end Qatlib.Tests.QSPTableEntryScanRegression
