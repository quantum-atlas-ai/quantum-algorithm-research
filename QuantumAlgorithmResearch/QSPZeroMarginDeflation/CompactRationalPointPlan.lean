import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CompactRationalPointModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalPointCorrectness
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySource
set_option backward.isDefEq.respectTransparency false
/-! The actual short precision plan and its shared original denominator. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem compact_rational_point_precision_value (d u t : ℕ) :
    (compactRationalPointPrecision d u t).value=t+strictRootSafeGuard u+(d+1).size+6 := by
  simp only [compactRationalPointPrecision,gaussianScanNatAdd,gaussianScanNatSize,
    gaussian_scan_nat_half_value,strictRootSafeGuard]

theorem compact_rational_point_parameter_bounds (d u t : ℕ) :
    let A := compactRationalPointA d u t
    16≤A ∧ t+strictRootSafeGuard u+(d+1).size+6≤A ∧ t+3≤A ∧ (d+1).size≤A ∧
    (compactRationalPointPrecision d u t).charge≤1024*A := by
  let A := compactRationalPointA d u t
  have hA : 16≤A := by dsimp [A,compactRationalPointA,strictFiniteRetainedA]; omega
  have hb : t+strictRootSafeGuard u+(d+1).size+6≤A := by
    dsimp [A,compactRationalPointA,strictFiniteRetainedA]; omega
  have ht : t+3≤A := by omega
  have hm : (d+1).size≤A := by omega
  refine ⟨hA,hb,ht,hm,?_⟩
  have sz (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hd : d.size≤(d+1).size := Nat.size_le_size (by omega)
  have hu := sz u
  have hu1 := sz (u+1)
  have hg := sz (strictRootSafeGuard u)
  have htg := sz (t+strictRootSafeGuard u)
  have htgm := sz (t+strictRootSafeGuard u+(d+1).size)
  have hbs := sz (t+strictRootSafeGuard u+(d+1).size+6)
  have hms := sz ((d+1).size)
  have hts := sz t
  have huA : u+1≤A := by dsimp [A,compactRationalPointA,strictFiniteRetainedA]; omega
  dsimp only [compactRationalPointPrecision,gaussianScanNatAdd,gaussianScanNatSize,gaussianScanNatHalf]
  rw [show (u+1).shiftRight 1=strictRootSafeGuard u from gaussian_scan_nat_half_value (u+1)]
  norm_num only [show (1:ℕ).size=1 by decide,show (6:ℕ).size=3 by decide]
  change _≤1024*A
  omega

theorem compact_rational_point_source_array (d u t : ℕ) (input : GaussianDyadicArray d) :
    (compactRationalPointPrepare d u t input).source.value=
      ⟨t+strictRootSafeGuard u+(d+1).size+6,
        (gaussianBinarySourceArray d (t+strictRootSafeGuard u+(d+1).size+6) input).values⟩ := by
  dsimp only [compactRationalPointPrepare]
  rw [compact_rational_point_precision_value]

theorem compact_rational_point_original (d u t : ℕ) (input : GaussianDyadicArray d) :
    (compactRationalPointPrepare d u t input).original=strictRationalPointPrepare d u t input := rfl

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
