import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitAssemblyScans
set_option backward.isDefEq.respectTransparency false
/-! R40: actual clipping, phase finishing and numerical split assembly.
No claim of integration into the full driver or whole-program storage. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPAssemblyScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G280: complete frozen type.
example : ∀ (b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianScanClampPair b x
  r.value = gaussianClampPair b x ∧ GaussianScalarBits r.value (b + 1) ∧
  r.charge ≤ 1024 * (b + x.1.natAbs.size + x.2.natAbs.size + 16) :=
  gaussian_scan_clamp_pair_certificate
#print axioms gaussian_scan_clamp_pair_certificate

-- G281: complete frozen type.
example : ∀ (e b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianScanPhaseFinish e b x
  r.value = gaussianClampPair b (gaussianShiftScalar e b x.1, gaussianShiftScalar e b x.2) ∧
  GaussianScalarBits r.value (b + 1) ∧
  r.charge ≤ 131072 * (x.1.natAbs.size + x.2.natAbs.size + b + e.size + 16) ^ 2 :=
  gaussian_scan_phase_finish_certificate
#print axioms gaussian_scan_phase_finish_certificate

-- G282: complete frozen type.
example : ∀ (p b W : ℕ) (real phase : GaussianDyadicScalar),
  GaussianScalarBits real W → GaussianScalarBits phase W → p ≤ W → b ≤ W →
  let r := gaussianScanSplitAssembly p b real phase
  let q := gaussianClampPair p (gaussianShiftScalar (p + 3) p phase.1, gaussianShiftScalar (p + 3) p phase.2)
  let z := gaussianIntegerMul real q
  r.value = (gaussianShiftScalar (p + p) b z.1, gaussianShiftScalar (p + p) b z.2) ∧
  GaussianScalarBits r.value (4 * W + 4) ∧ r.charge ≤ 16777216 * (W + 16) ^ 2 :=
  gaussian_scan_split_assembly_certificate
#print axioms gaussian_scan_split_assembly_certificate

example : (gaussianScanClampPair 2 (-17, 11)).value = (-4, 4) := by decide
example : (gaussianScanPhaseFinish 1000 0 (-4, 7)).value = (-1, 0) := by decide
example : (gaussianScanPhaseFinish 0 2 (-3, 2)).value = (-4, 4) := by decide
example (p b : ℕ) (real phase : GaussianDyadicScalar) :
    let finished := gaussianScanPhaseFinish (p + 3) p phase
    let product := gaussianScanComplexMul real finished.value
    (gaussianScanSplitAssembly p b real phase).value =
      ((gaussianBinarySourceScalar (p + p) b product.value.1).value,
       (gaussianBinarySourceScalar (p + p) b product.value.2).value) := rfl
end Qatlib.Tests.QSPAssemblyScanRegression
