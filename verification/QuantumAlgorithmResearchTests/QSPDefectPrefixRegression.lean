import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectPrefix
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPDefectPrefixRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

-- G360: literal frozen contract
example : ∀ (n : ℕ) (xs : Vector ℤ n) (a b : ℕ),
  (a ≤ b → gaussianIntPrefixFootprint xs a ≤ gaussianIntPrefixFootprint xs b) ∧
  gaussianIntPrefixFootprint xs a ≤ gaussianIntVectorFootprint xs ∧
  (n ≤ a → gaussianIntPrefixFootprint xs a = gaussianIntVectorFootprint xs) ∧
  gaussianIntPrefixFootprint xs 0 = n.size + 1 :=
  gaussian_int_prefix_certificate
#print axioms gaussian_int_prefix_certificate

-- G361: literal frozen contract
example : ∀ (d : ℕ) (p : GaussianParameterValues)
  (source : Vector GaussianDyadicScalar (d + 1)) (limit : ℕ),
  let r := generalFloorPreparedDefectStageRun d p source
  gaussianDefectStagePrefix d p source limit ≤ r.defectWindowPeak ∧
  gaussianDefectStagePrefix d p source limit ≤ r.selectedWordPeak :=
  gaussian_defect_stage_prefix_covered
#print axioms gaussian_defect_stage_prefix_covered

-- Zero initialized words still retain the logical allocation length header.
example : gaussianIntPrefixFootprint (#v[] : Vector ℤ 0) 10 = 1 := by
  simp [gaussianIntPrefixFootprint]
example : gaussianIntPrefixFootprint (#v[3, -5] : Vector ℤ 2) 0 = 3 := by
  simpa only [show Nat.size 2 = 2 by decide] using
    (gaussian_int_prefix_certificate 2 (#v[3, -5]) 0 0).2.2.2
example : gaussianIntPrefixFootprint (#v[3, -5] : Vector ℤ 2) 2 =
    gaussianIntVectorFootprint (#v[3, -5]) :=
  (gaussian_int_prefix_certificate 2 (#v[3, -5]) 2 2).2.2.1 (le_refl _)
example : gaussianIntPrefixFootprint (#v[3, -5] : Vector ℤ 2) 9 =
    gaussianIntVectorFootprint (#v[3, -5]) :=
  (gaussian_int_prefix_certificate 2 (#v[3, -5]) 9 9).2.2.1 (by decide)
example (n : ℕ) (xs : Vector ℤ n) : gaussianIntPrefixFootprint xs 1 ≤ gaussianIntVectorFootprint xs :=
  (gaussian_int_prefix_certificate n xs 1 1).2.1
end Qatlib.Tests.QSPDefectPrefixRegression
