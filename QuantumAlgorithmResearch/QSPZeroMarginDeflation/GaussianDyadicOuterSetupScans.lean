import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupModel
set_option backward.isDefEq.respectTransparency false
/-! R45 value erasure and complete additional declared outer setup fee. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G302: all seven words come from the eight actual paid primitive calls. -/
theorem gaussian_outer_setup_scan_value (p : GaussianParameterValues) :
    (gaussianOuterSetupScan p).value = gaussianOuterSetupReference p := by
  simp only [gaussianOuterSetupScan, gaussianOuterSetupReference,
    gaussian_scan_pow2_value, gaussianScanNatAdd, Nat.two_mul]

/-- G303: five written powers are bounded by their output word lengths,
not by the exponentially large values of the powers. Input/copy/control are paid. -/
theorem gaussian_outer_setup_scan_charge (p : GaussianParameterValues) :
    (gaussianOuterSetupScan p).charge ≤
      4096 * (p.k + p.s + p.first + p.log + p.half + p.last + 16) := by
  have hsize (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hk := hsize p.k
  have hs := hsize p.s
  have hfirst := hsize p.first
  have hlog := hsize p.log
  have hhalf := hsize p.half
  have hlast := hsize p.last
  have htwice := hsize (p.first + p.first)
  have hscale := hsize (p.first + p.first + p.s)
  have hbound := hsize (p.s + 2)
  simp only [gaussianOuterSetupScan, gaussianOuterSetupCopyCharge, gaussian_scan_pow2_value,
    gaussianScanNatAdd, show (2 : ℕ).size = 2 by decide]
  dsimp only [gaussianScanNatPow2]
  simp only [Nat.size_pow]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
