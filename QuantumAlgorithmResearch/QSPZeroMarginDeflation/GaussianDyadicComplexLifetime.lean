import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicComplexLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicMulLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionLifetime
set_option backward.isDefEq.respectTransparency false
/-! Sequential complex multiplication consumes the same new primitive runs. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G333: the complete earlier numerical record and scan fee survive. -/
theorem gaussian_complex_mul_live_previous (D : ℕ) (x y : GaussianDyadicScalar) :
    (gaussianComplexMulLive D x y).previous = gaussianBinaryComplexMul D x y := by
  simp only [gaussianComplexMulLive, gaussianBinaryComplexMul,
    gaussian_signed_mul_live_previous, gaussian_signed_division_live_previous]

private theorem complex_live_edges (inputs a b c d re im out p1 p2 p3 p4 p5 p6 : ℕ) :
    inputs ≤ gaussianComplexLivePeak inputs a b c d re im out p1 p2 p3 p4 p5 p6 ∧
    out ≤ gaussianComplexLivePeak inputs a b c d re im out p1 p2 p3 p4 p5 p6 := by
  dsimp only [gaussianComplexLivePeak]; omega

/-- G335: input and final output cannot disappear from the declared scope. -/
theorem gaussian_complex_mul_live_resident (D : ℕ) (x y : GaussianDyadicScalar) :
    let r := gaussianComplexMulLive D x y
    D.size + x.1.natAbs.size + x.2.natAbs.size + y.1.natAbs.size + y.2.natAbs.size + 8 ≤ r.peak ∧
    r.previous.value.1.natAbs.size + r.previous.value.2.natAbs.size + 2 ≤ r.peak :=
  complex_live_edges _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem complex_mul_words (a b : ℤ) (W : ℕ)
    (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
    gaussianMulResultWords (gaussianSignedMulLive a b).previous ≤ 8 * (W + 4) := by
  rw [gaussian_signed_mul_live_previous]
  have hc := gaussian_signed_mul_certificate a b
  have hp := gaussian_integer_mul_bits a b W W ha hb
  have hr : a.natAbs.size.size ≤ a.natAbs.size := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [gaussianMulResultWords, hc.1, hc.2.1]
  omega

private theorem complex_div_words (n : ℤ) (D W : ℕ)
    (hn : n.natAbs.size ≤ W) (hd : D.size ≤ W) :
    gaussianDivResultWords (gaussianSignedDivisionLive n D).previous ≤ 8 * (W + 4) := by
  rw [gaussian_signed_division_live_previous]
  simp only [gaussianDivResultWords, (gaussian_charged_signed_certificate n D).1]
  by_cases hD : D = 0
  · subst D; simp only [gaussianSignedDivision, if_true, Int.natAbs_zero, Nat.size_zero, Nat.zero_add, Nat.add_zero]; omega
  have hw := gaussian_signed_division_work_bits n D (Nat.pos_of_ne_zero hD)
  have hq : (gaussianSignedDivision n D).quotient.natAbs.size ≤ max n.natAbs.size D.size + 2 := by
    apply hw; simp [gaussianSignedDivisionWork, hD]
  have hr : (gaussianSignedDivision n D).remainder.natAbs.size ≤ max n.natAbs.size D.size + 2 := by
    apply hw; simp [gaussianSignedDivisionWork, hD]
  have hc : (gaussianSignedDivision n D).rounds.size ≤ n.natAbs.size := by
    rw [(gaussian_signed_division_correct n D).2.2, if_neg hD]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem complex_live_bound (V inputs a b c d re im out p1 p2 p3 p4 p5 p6 : ℕ)
    (_hv : 1 ≤ V) (hi : inputs ≤ 8 * V)
    (ha : a ≤ 8 * V) (hb : b ≤ 8 * V) (hc : c ≤ 8 * V) (hd : d ≤ 8 * V)
    (hr : re ≤ 8 * V) (hm : im ≤ 8 * V) (ho : out ≤ 8 * V)
    (h1 : p1 ≤ 512 * V ^ 2) (h2 : p2 ≤ 512 * V ^ 2) (h3 : p3 ≤ 512 * V ^ 2)
    (h4 : p4 ≤ 512 * V ^ 2) (h5 : p5 ≤ 512 * V ^ 2) (h6 : p6 ≤ 512 * V ^ 2) :
    gaussianComplexLivePeak inputs a b c d re im out p1 p2 p3 p4 p5 p6 ≤ 16384 * V ^ 2 := by
  have hs : V ≤ V ^ 2 := by nlinarith
  dsimp only [gaussianComplexLivePeak]; omega

/-- G334: the old actual multiply audit controls every new primitive frame. -/
theorem gaussian_complex_mul_live_peak (D W : ℕ) (x y : GaussianDyadicScalar)
    (hw : ∀ z ∈ gaussianMulWork (D : ℤ) x y, z.natAbs.size ≤ W) :
    (gaussianComplexMulLive D x y).peak ≤ 16384 * (W + 4) ^ 2 := by
  have hd : D.size ≤ W := by simpa only [Int.natAbs_natCast] using hw (D : ℤ) (by simp [gaussianMulWork])
  have hxr := hw x.1 (by simp [gaussianMulWork])
  have hxi := hw x.2 (by simp [gaussianMulWork])
  have hyr := hw y.1 (by simp [gaussianMulWork])
  have hyi := hw y.2 (by simp [gaussianMulWork])
  have mulpeak (a b : ℤ) (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
      (gaussianSignedMulLive a b).peak ≤ 512 * (W + 4) ^ 2 := by
    apply (gaussian_signed_mul_live_certificate a b).2.trans
    have hh := Nat.pow_le_pow_left (show a.natAbs.size + b.natAbs.size + 4 ≤ 2 * (W + 4) by omega) 2
    nlinarith only [hh, Nat.zero_le ((W + 4) ^ 2)]
  have divpeak (a : ℤ) (ha : a.natAbs.size ≤ W) :
      (gaussianSignedDivisionLive a D).peak ≤ 512 * (W + 4) ^ 2 := by
    apply (gaussian_signed_division_live_certificate a D).2.trans
    have hh := Nat.pow_le_pow_left (show a.natAbs.size + D.size + 4 ≤ 2 * (W + 4) by omega) 2
    nlinarith only [hh]
  have val (a b : ℤ) : (gaussianSignedMulLive a b).previous.value = a * b := by
    rw [gaussian_signed_mul_live_previous, (gaussian_signed_mul_certificate a b).1]
  have hre : ((gaussianSignedMulLive x.1 y.1).previous.value - (gaussianSignedMulLive x.2 y.2).previous.value).natAbs.size ≤ W := by
    rw [val, val]; exact hw _ (by simp [gaussianMulWork])
  have him : ((gaussianSignedMulLive x.1 y.2).previous.value + (gaussianSignedMulLive x.2 y.1).previous.value).natAbs.size ≤ W := by
    rw [val, val]; exact hw _ (by simp [gaussianMulWork])
  have hout : (gaussianComplexMulLive D x y).previous.value.1.natAbs.size +
      (gaussianComplexMulLive D x y).previous.value.2.natAbs.size + 2 ≤ 8 * (W + 4) := by
    rw [gaussian_complex_mul_live_previous, gaussian_binary_complex_value]
    have hr := hw (gaussianScalarMulShared (D : ℤ) x y).1 (by simp [gaussianMulWork])
    have hi := hw (gaussianScalarMulShared (D : ℤ) x y).2 (by simp [gaussianMulWork])
    omega
  dsimp only [gaussianComplexMulLive]
  apply complex_live_bound (W + 4)
  · omega
  · omega
  · exact complex_mul_words _ _ W hxr hyr
  · exact complex_mul_words _ _ W hxi hyi
  · exact complex_mul_words _ _ W hxr hyi
  · exact complex_mul_words _ _ W hxi hyr
  · exact complex_div_words _ D W hre hd
  · exact complex_div_words _ D W him hd
  · exact hout
  · exact mulpeak _ _ hxr hyr
  · exact mulpeak _ _ hxi hyi
  · exact mulpeak _ _ hxr hyi
  · exact mulpeak _ _ hxi hyr
  · exact divpeak _ hre
  · exact divpeak _ him

/-- G336: the same actual scalar has both scan and numerical residency certificates. -/
theorem gaussian_complex_mul_live_certificate (D W : ℕ) (x y : GaussianDyadicScalar)
    (hw : ∀ z ∈ gaussianMulWork (D : ℤ) x y, z.natAbs.size ≤ W) :
    let r := gaussianComplexMulLive D x y
    r.previous.value = gaussianScalarMulShared (D : ℤ) x y ∧
    r.previous.charge ≤ 2048 * (W + 1) ^ 2 ∧ r.peak ≤ 16384 * (W + 4) ^ 2 := by
  refine ⟨?_, ?_, gaussian_complex_mul_live_peak D W x y hw⟩
  · rw [gaussian_complex_mul_live_previous]; exact gaussian_binary_complex_value D x y
  · rw [gaussian_complex_mul_live_previous]; exact (gaussian_binary_complex_certificate D x y).2 W hw

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
