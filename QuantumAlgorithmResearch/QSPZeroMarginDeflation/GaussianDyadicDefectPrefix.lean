import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectPrefixModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectStageCertificate
set_option backward.isDefEq.respectTransparency false
/-! Partial initialized output data are covered by the actual defect window. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- G360: partial numeric slots, with the allocated logical length header. -/
theorem gaussian_int_prefix_certificate (n : ℕ) (xs : Vector ℤ n) (a b : ℕ) :
    (a ≤ b → gaussianIntPrefixFootprint xs a ≤ gaussianIntPrefixFootprint xs b) ∧
    gaussianIntPrefixFootprint xs a ≤ gaussianIntVectorFootprint xs ∧
    (n ≤ a → gaussianIntPrefixFootprint xs a = gaussianIntVectorFootprint xs) ∧
    gaussianIntPrefixFootprint xs 0 = n.size + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hab
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> omega
  · apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> omega
  · intro hna
    simp only [gaussianIntPrefixFootprint, gaussianIntVectorFootprint,
      if_pos (lt_of_lt_of_le (Fin.isLt _) hna)]
  · simp only [gaussianIntPrefixFootprint, Nat.not_lt_zero, if_false, Finset.sum_const_zero, Nat.add_zero]

private theorem prefix_context (n : ℕ) (xs : Vector ℤ n) (limit words tables source pad first dp : ℕ) :
    gaussianIntPrefixFootprint xs limit ≤
      words + tables + source + pad + first + gaussianIntVectorFootprint xs + dp := by
  have h := (gaussian_int_prefix_certificate n xs limit limit).2.1
  omega

/-- G361: every initialization prefix belongs to the same measured producer. -/
theorem gaussian_defect_stage_prefix_covered (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) (limit : ℕ) :
    let r := generalFloorPreparedDefectStageRun d p source
    gaussianDefectStagePrefix d p source limit ≤ r.defectWindowPeak ∧
    gaussianDefectStagePrefix d p source limit ≤ r.selectedWordPeak := by
  have h : gaussianDefectStagePrefix d p source limit ≤
      (generalFloorPreparedDefectStageRun d p source).defectWindowPeak := by
    dsimp only [gaussianDefectStagePrefix, generalFloorPreparedDefectStageRun]
    simp only [Vector.map_map, Function.comp_def]
    exact prefix_context _ _ _ _ _ _ _ _ _
  exact ⟨h, h.trans (le_max_right _ _)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
