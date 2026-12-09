import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlanScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimPlanScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G270: the complete literal precision record, without magnitude assumptions.
example : ∀ k s v : ℕ,
    (gaussianScanOptimizedPrecisions k s v).value = gaussianOptimizedPrecisions k s v :=
  gaussian_scan_optimized_precisions_value

-- G271: actual primitive fees, retaining all three input widths.
example : ∀ k s v : ℕ,
    (gaussianScanOptimizedPrecisions k s v).charge ≤
      65536 * (k.size + s.size + v.size + 16) :=
  gaussian_scan_optimized_precisions_charge

-- G272: exact five-field equality, including outputExponent and zero inputs.
example : ∀ d t : ℕ,
    (gaussianScanPublicPlan d t).value =
      let s := t + 5
      let k := gaussianSqrtGrid d s
      let v := s + (d + 1).size + 2
      let p := gaussianOptimizedPrecisions k s v
      (⟨s, k, v, p, p.last + k⟩ : GaussianPublicPlan) :=
  gaussian_scan_public_plan_value

-- G273: no conversion of size(t) into t in the public fee bound.
example : ∀ d t : ℕ,
    (gaussianScanPublicPlan d t).charge ≤
      1048576 * ((d + 1).size + (t + (d + 1).size + 16).size + 16) :=
  gaussian_scan_public_plan_charge

#print axioms gaussian_scan_optimized_precisions_value
#print axioms gaussian_scan_optimized_precisions_charge
#print axioms gaussian_scan_public_plan_value
#print axioms gaussian_scan_public_plan_charge
#print axioms gaussian_scan_nat_half_value
#print axioms gaussian_scan_nat_half_charge
#print axioms gaussian_scan_plan_fft_value
#print axioms gaussian_plan_size_add
#print axioms gaussian_plan_size_add_sum
#print axioms gaussian_plan_size_self
#print axioms gaussian_plan_size_le_eight
#print axioms gaussian_scan_optimized_precisions_last_size

-- Right shift is total, including zero and odd operands, and is always paid.
example : (gaussianScanNatHalf 0).value = 0 ∧ (gaussianScanNatHalf 0).charge = 1 := by decide
example : (gaussianScanNatHalf 7).value = 3 ∧ (gaussianScanNatHalf 7).charge = 4 := by decide
example (x : ℕ) : 0 < (gaussianScanNatHalf x).charge := by
  rw [gaussian_scan_nat_half_charge]
  omega

-- Kernel reduction exercises the actual scans, independently of erasure.
example :
    let p := (gaussianScanOptimizedPrecisions 0 0 0).value
    p.first = 33 ∧ p.log = 22 ∧ p.half = 23 ∧ p.last = 7 := by decide

example :
    let p := (gaussianScanPublicPlan 0 0).value
    p.s = 5 ∧ p.k = 27 ∧ p.v = 8 ∧ p.outputExponent = 110 := by decide

-- These execute only parameter selection. Even the selected k can be enormous;
-- no vector, twiddle table, denominator power, or FFT array is materialized.
#eval do
  let d := Nat.shiftLeft 1 100000
  let r := gaussianScanPublicPlan d 0
  unless r.value.s == 5 && r.value.v == 100008 && r.value.k > 200000 do
    throw (IO.userError "large-degree plan fields")
  unless r.charge ≤ 1048576 * ((d + 1).size + (0 + (d + 1).size + 16).size + 16) do
    throw (IO.userError "large-degree plan fee")
  IO.println ("large d selector", r.value.k.size, r.value.outputExponent.size, r.charge)

#eval do
  let t := Nat.shiftLeft 1 100000
  let r := gaussianScanPublicPlan 0 t
  unless r.value.s == t + 5 && r.value.v == t + 8 && r.value.k.size ≥ 100000 do
    throw (IO.userError "large-tolerance plan fields")
  unless r.charge ≤ 1048576 * ((0 + 1 : ℕ).size + (t + (0 + 1 : ℕ).size + 16).size + 16) do
    throw (IO.userError "large-tolerance plan fee")
  IO.println ("large t selector", r.value.k.size, r.value.outputExponent.size, r.charge)

end Qatlib.Tests.QSPNoReclaimPlanScanRegression
