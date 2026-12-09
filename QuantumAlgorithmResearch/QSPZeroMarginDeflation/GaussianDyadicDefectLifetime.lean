import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicMulLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwise
set_option backward.isDefEq.respectTransparency false
/-! Same non-FFT defect result, numerical scan fee and live primitive bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G348: only the newly executed products supply the old complete record. -/
theorem gaussian_defect_live_previous (scale dc : ℤ) (x : GaussianDyadicScalar) :
    (gaussianDefectCoreLive scale dc x).previous = gaussianBinaryDefectCore scale dc x := by
  simp only [gaussianDefectCoreLive, gaussianBinaryDefectCore, gaussian_signed_mul_live_previous]

private theorem defect_live_edges (inputs re im sum scaled output p1 p2 p3 : ℕ) :
    inputs ≤ gaussianDefectLivePeak inputs re im sum scaled output p1 p2 p3 ∧
    output ≤ gaussianDefectLivePeak inputs re im sum scaled output p1 p2 p3 := by
  dsimp only [gaussianDefectLivePeak]; omega

/-- G350: shared scalar inputs and the final defect occur in the measured scope. -/
theorem gaussian_defect_live_resident (scale dc : ℤ) (x : GaussianDyadicScalar) :
    let r := gaussianDefectCoreLive scale dc x
    scale.natAbs.size + dc.natAbs.size + x.1.natAbs.size + x.2.natAbs.size + 8 ≤ r.peak ∧
    r.previous.value.natAbs.size + 1 ≤ r.peak := defect_live_edges _ _ _ _ _ _ _ _ _

private theorem defect_live_bound (V inputs re im sum scaled output p1 p2 p3 : ℕ)
    (hi : inputs ≤ 8 * V) (hr : re ≤ 8 * V) (hm : im ≤ 8 * V) (hs : sum ≤ 8 * V)
    (hc : scaled ≤ 8 * V) (ho : output ≤ 8 * V)
    (h1 : p1 ≤ 512 * V ^ 2) (h2 : p2 ≤ 512 * V ^ 2) (h3 : p3 ≤ 512 * V ^ 2) :
    gaussianDefectLivePeak inputs re im sum scaled output p1 p2 p3 ≤ 8192 * V ^ 2 := by
  have hh : V ≤ V ^ 2 := by nlinarith
  dsimp only [gaussianDefectLivePeak]; omega

theorem gaussian_defect_live_peak (b s W : ℕ) (x : GaussianDyadicScalar)
    (hw : ∀ z ∈ gaussianDefectWork b s x, z.natAbs.size ≤ W) :
    (gaussianDefectCoreLive ((2 : ℤ) ^ s) ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)) x).peak ≤
      8192 * (W + 4) ^ 2 := by
  let scale := (2 : ℤ) ^ s
  let dc := (2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)
  have val (a b : ℤ) : (gaussianSignedMulLive a b).previous.value = a * b := by
    rw [gaussian_signed_mul_live_previous, (gaussian_signed_mul_certificate a b).1]
  have hx1 := hw x.1 (by simp [gaussianDefectWork])
  have hx2 := hw x.2 (by simp [gaussianDefectWork])
  have hscale : scale.natAbs.size ≤ W := hw _ (by simp [scale, gaussianDefectWork])
  have hdc : dc.natAbs.size ≤ W := hw _ (by simp [dc, gaussianDefectWork])
  have hsum : ((gaussianSignedMulLive x.1 x.1).previous.value + (gaussianSignedMulLive x.2 x.2).previous.value).natAbs.size ≤ W := by
    rw [val, val]; exact hw _ (by simp [gaussianDefectWork])
  have hout : (dc - (gaussianSignedMulLive scale
      ((gaussianSignedMulLive x.1 x.1).previous.value + (gaussianSignedMulLive x.2 x.2).previous.value)).previous.value).natAbs.size ≤ W := by
    rw [val, val, val]
    exact hw _ (by simp [gaussianDefectWork, gaussianIntegerDefect, dc, scale])
  have one (a b : ℤ) (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
      gaussianMulResultWords (gaussianSignedMulLive a b).previous ≤ 8 * (W + 4) ∧
      (gaussianSignedMulLive a b).peak ≤ 512 * (W + 4) ^ 2 := by
    constructor
    · rw [gaussian_signed_mul_live_previous]
      have hc := gaussian_signed_mul_certificate a b
      have hm := gaussian_integer_mul_bits a b W W ha hb
      have hr : a.natAbs.size.size ≤ a.natAbs.size := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [gaussianMulResultWords, hc.1, hc.2.1]; omega
    · have hp := (gaussian_signed_mul_live_certificate a b).2
      have hh := Nat.pow_le_pow_left (show a.natAbs.size + b.natAbs.size + 4 ≤ 2 * (W + 4) by omega) 2
      nlinarith only [hp, hh, Nat.zero_le ((W + 4) ^ 2)]
  have h1 := one x.1 x.1 hx1 hx1
  have h2 := one x.2 x.2 hx2 hx2
  have h3 := one scale _ hscale hsum
  dsimp only [scale, dc] at hscale hdc hout h3
  dsimp only [gaussianDefectCoreLive]
  exact defect_live_bound (W + 4) _ _ _ _ _ _ _ _ _ (by omega) h1.1 h2.1
    (by omega) h3.1 (by omega) h1.2 h2.2 h3.2

/-- G349: old work audit supplies all operands; the same result keeps its fee. -/
theorem gaussian_defect_live_certificate (b s W : ℕ) (x : GaussianDyadicScalar)
    (hw : ∀ z ∈ gaussianDefectWork b s x, z.natAbs.size ≤ W) :
    let r := gaussianDefectCoreLive ((2 : ℤ) ^ s) ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)) x
    r.previous.value = gaussianIntegerDefect b s x ∧
    r.previous.charge ≤ 1024 * (W + 1) ^ 2 ∧ r.peak ≤ 8192 * (W + 4) ^ 2 := by
  refine ⟨?_, ?_, gaussian_defect_live_peak b s W x hw⟩
  · rw [gaussian_defect_live_previous]; exact gaussian_binary_defect_core_value b s x
  · rw [gaussian_defect_live_previous]; exact (gaussian_binary_defect_certificate b s x).2 W hw

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
