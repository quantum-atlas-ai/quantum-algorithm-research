import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicTableScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimTableScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

example : ∀ (pi : GaussianLogFraction) (b level j : ℕ),
    (gaussianScanDirectTwiddle pi b level j).value = gaussianDirectTwiddle pi b level j :=
  gaussian_scan_direct_twiddle_value
#print axioms gaussian_scan_direct_twiddle_value

example : ∀ b level j W : ℕ, j < 2 ^ level →
    GaussianDirectPhaseWorkBounded b level j W →
    (gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j).charge ≤
      2 ^ 40 * (b + 128) * (W + b + level + 128) ^ 2 :=
  gaussian_scan_direct_twiddle_charge
#print axioms gaussian_scan_direct_twiddle_charge

example : ∀ b k : ℕ,
    (gaussianScanDirectStorage b k).table = gaussianFFTDirectStorage b k ∧
    GaussianFFTTableShaped (gaussianScanDirectStorage b k).table ∧
    gaussianFFTTableRead (gaussianScanDirectStorage b k).table = gaussianDirectTwiddles b k :=
  gaussian_scan_direct_storage_certificate
#print axioms gaussian_scan_direct_storage_certificate

example : ∀ b k : ℕ,
    (gaussianScanDirectStorage b k).charge ≤ 2 ^ 64 * 2 ^ k * (b + k + 128) ^ 5 :=
  gaussian_scan_direct_storage_charge
#print axioms gaussian_scan_direct_storage_charge

example (pi : GaussianLogFraction) (p level : ℕ) :
    (gaussianScanTableAngle pi p level 0).value = 0 := by
  rw [gaussian_scan_table_angle_value]
  simp [gaussianIntegerPhaseAngle]

-- Exact signed division, including total zero-denominator semantics.
example : (gaussianScanTableAngle ⟨3, 1⟩ 4 1 1).value = -24 := by
  rw [gaussian_scan_table_angle_value]; decide
example : (gaussianScanTableAngle ⟨3, 0⟩ 4 1 1).value = 0 := by
  rw [gaussian_scan_table_angle_value]; decide
example : (gaussianScanTableClamp (-2) 2 (-3)).value = -2 := rfl
example : (gaussianScanTableClamp (-2) 2 3).value = 2 := rfl
example : (gaussianScanTableClamp (-2) 2 1).value = 1 := rfl

example (b k : ℕ) (l : Fin k) :
    (gaussianScanDirectStorage b k).table[l.val].size = 2 ^ l.val :=
  gaussian_scan_direct_storage_shaped b k l
example (b k : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
    gaussianFFTTableRead (gaussianScanDirectStorage b k).table l j =
      gaussianDirectTwiddle (gaussianIntegerPi (b + 4)) b l.val j.val := by
  rw [(gaussian_scan_direct_storage_certificate b k).2.2]
  simp [gaussianDirectTwiddles]

example (b : ℕ) : (gaussianScanDirectStorage b 0).charge =
    (gaussianScanNatAdd b 4).charge + (gaussianScanIntegerPi (b + 4)).charge + 64 * (b.size + 8) :=
  gaussian_scan_direct_storage_zero_charge b
example (b : ℕ) : (gaussianScanIntegerPi (b + 4)).charge <
    (gaussianScanDirectStorage b 0).charge := by
  rw [gaussian_scan_direct_storage_zero_charge]
  omega
example (b : ℕ) : (gaussianScanDirectStorage b 0).table.toArray.size = 0 := by simp

-- Tiny tables only: the nonzero phase checks signed flooring and clamping.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
example : gaussianFFTTableRead (gaussianScanDirectStorage 1 2).table ⟨1, by decide⟩ ⟨1, by decide⟩ = (-1, -2) := by
  rw [(gaussian_scan_direct_storage_certificate 1 2).2.2]
  change gaussianDirectTwiddle (gaussianIntegerPi 5) 1 1 1 = (-1, -2)
  decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
example : gaussianFFTTableRead (gaussianScanDirectStorage 1 1).table ⟨0, by decide⟩ ⟨0, by decide⟩ = (2, 0) := by
  rw [(gaussian_scan_direct_storage_certificate 1 1).2.2]
  change gaussianDirectTwiddle (gaussianIntegerPi 5) 1 0 0 = (2, 0)
  decide

end Qatlib.Tests.QSPNoReclaimTableScanRegression
