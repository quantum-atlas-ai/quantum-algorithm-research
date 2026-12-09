import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectLifetime
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPDefectLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G348: complete frozen type.
example : ∀ (scale dc : ℤ) (x : GaussianDyadicScalar),
  (gaussianDefectCoreLive scale dc x).previous = gaussianBinaryDefectCore scale dc x :=
  gaussian_defect_live_previous
#print axioms gaussian_defect_live_previous

-- G349: complete frozen type.
example : ∀ (b s W : ℕ) (x : GaussianDyadicScalar),
  (∀ z ∈ gaussianDefectWork b s x, z.natAbs.size ≤ W) →
  let r := gaussianDefectCoreLive ((2 : ℤ) ^ s) ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)) x
  r.previous.value = gaussianIntegerDefect b s x ∧
  r.previous.charge ≤ 1024 * (W + 1) ^ 2 ∧ r.peak ≤ 8192 * (W + 4) ^ 2 :=
  gaussian_defect_live_certificate
#print axioms gaussian_defect_live_certificate

-- G350: complete frozen type.
example : ∀ (scale dc : ℤ) (x : GaussianDyadicScalar),
  let r := gaussianDefectCoreLive scale dc x
  scale.natAbs.size + dc.natAbs.size + x.1.natAbs.size + x.2.natAbs.size + 8 ≤ r.peak ∧
  r.previous.value.natAbs.size + 1 ≤ r.peak :=
  gaussian_defect_live_resident
#print axioms gaussian_defect_live_resident

example : (gaussianDefectCoreLive 2 10 (1, -2)).previous.value = 0 := by decide
example : (gaussianDefectCoreLive 2 0 (1, -2)).previous.value = -10 := by decide
example : (gaussianDefectCoreLive (-2) 0 (1, -2)).previous.value = 10 := by decide
example : gaussianDefectLivePeak 1 1 1 1 1 1 100 100 100 = 104 := by decide

end Qatlib.Tests.QSPDefectLifetimeRegression
