import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyScans
set_option backward.isDefEq.respectTransparency false
/-! Actual phase-finish output supplies the complex product and output shifts. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_split_assembly_value (p b : ℕ) (real phase : GaussianDyadicScalar) :
    let q := gaussianClampPair p (gaussianShiftScalar (p + 3) p phase.1, gaussianShiftScalar (p + 3) p phase.2)
    let z := gaussianIntegerMul real q
    (gaussianScanSplitAssembly p b real phase).value =
      (gaussianShiftScalar (p + p) b z.1, gaussianShiftScalar (p + p) b z.2) := by
  simp only [gaussianScanSplitAssembly, gaussianScanNatAdd, gaussian_scan_phase_finish_value,
    gaussian_scan_complex_mul_value, gaussian_binary_source_scalar_value, gaussian_short_shift_scalar_eq]

/-- G282: the entire numerical assembly, including the four precision conversions. -/
theorem gaussian_scan_split_assembly_certificate (p b W : ℕ) (real phase : GaussianDyadicScalar)
    (hr : GaussianScalarBits real W) (hp : GaussianScalarBits phase W) (hprec : p ≤ W) (hb : b ≤ W) :
    let r := gaussianScanSplitAssembly p b real phase
    let q := gaussianClampPair p (gaussianShiftScalar (p + 3) p phase.1, gaussianShiftScalar (p + 3) p phase.2)
    let z := gaussianIntegerMul real q
    r.value = (gaussianShiftScalar (p + p) b z.1, gaussianShiftScalar (p + p) b z.2) ∧
    GaussianScalarBits r.value (4 * W + 4) ∧ r.charge ≤ 16777216 * (W + 16) ^ 2 := by
  let X := W + 16
  let q := gaussianScanPhaseFinish (p + 3) p phase
  let z := gaussianScanComplexMul real q.value
  let re := gaussianBinarySourceScalar (p + p) b z.value.1
  let im := gaussianBinarySourceScalar (p + p) b z.value.2
  have hX : 16 ≤ X := by dsimp only [X]; omega
  have hc := gaussian_scan_phase_finish_certificate (p + 3) p phase
  have hq : GaussianScalarBits q.value (p + 1) := hc.2.1
  have hes : (p + 3).size ≤ p + 3 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hf : q.charge ≤ 2097152 * X ^ 2 := by
    have harg : phase.1.natAbs.size + phase.2.natAbs.size + p + (p + 3).size + 16 ≤ 4 * X := by
      obtain ⟨h1, h2⟩ := hp
      dsimp only [X]; omega
    calc
      _ ≤ 131072 * (phase.1.natAbs.size + phase.2.natAbs.size + p + (p + 3).size + 16) ^ 2 := hc.2.2
      _ ≤ 131072 * (4 * X) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 2)
      _ = _ := by ring
  have hz : GaussianScalarBits z.value (2 * W + 2) := by
    rw [show z.value = gaussianIntegerMul real q.value from gaussian_scan_complex_mul_value real q.value]
    have h := gaussian_integer_pair_mul_bits real q.value W (p + 1) hr hq
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have hm : z.charge ≤ 4096 * X ^ 2 := by
    have h := gaussian_scan_complex_mul_charge real q.value (W + 1)
      ⟨hr.1.trans (by omega), hr.2.trans (by omega)⟩
      ⟨hq.1.trans (by omega), hq.2.trans (by omega)⟩
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [X]; omega) 2))
  have hps : p.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hprec
  have hbs : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hb
  have htwice : (p + p).size ≤ 2 * W :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have shift (n : ℤ) (hn : n.natAbs.size ≤ 2 * W + 2) :
      (gaussianBinarySourceScalar (p + p) b n).charge ≤ 65536 * X ^ 2 := by
    have h1 : n.natAbs.size + 1 ≤ 4 * X := by dsimp only [X]; omega
    have h2 : n.natAbs.size + b + (p + p).size + b.size + 8 ≤ 8 * X := by dsimp only [X]; omega
    calc
      _ ≤ 2048 * (n.natAbs.size + 1) * (n.natAbs.size + b + (p + p).size + b.size + 8) :=
        (gaussian_binary_source_scalar_certificate (p + p) b n).2
      _ ≤ 2048 * (4 * X) * (8 * X) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = _ := by ring
  have fr : re.charge ≤ 65536 * X ^ 2 := shift _ hz.1
  have fi : im.charge ≤ 65536 * X ^ 2 := shift _ hz.2
  have outbits (n : ℤ) (hn : n.natAbs.size ≤ 2 * W + 2) :
      (gaussianBinarySourceScalar (p + p) b n).value.natAbs.size ≤ 4 * W + 4 := by
    rw [gaussian_binary_source_scalar_value, gaussian_short_shift_scalar_eq]
    exact (gaussian_shift_scalar_bits (p + p) b n).trans (by omega)
  have hor : re.value.natAbs.size ≤ 4 * W + 4 := outbits _ hz.1
  have hoi : im.value.natAbs.size ≤ 4 * W + 4 := outbits _ hz.2
  refine ⟨gaussian_scan_split_assembly_value p b real phase, ⟨hor, hoi⟩, ?_⟩
  have hcopy : (gaussianScanNatAdd p 3).charge + (gaussianScanNatAdd p p).charge +
      8 * (p.size + b.size + real.1.natAbs.size + real.2.natAbs.size +
        phase.1.natAbs.size + phase.2.natAbs.size + re.value.natAbs.size + im.value.natAbs.size + 8) ≤ 256 * X := by
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨hp1, hp2⟩ := hp
    dsimp only [gaussianScanNatAdd, X]
    rw [show (3 : ℕ).size = 2 by decide]
    omega
  have hsq : X ≤ X ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ X) (by decide : 1 ≤ 2)
  change (gaussianScanNatAdd p 3).charge + (gaussianScanNatAdd p p).charge +
    q.charge + z.charge + re.charge + im.charge +
    8 * (p.size + b.size + real.1.natAbs.size + real.2.natAbs.size +
      phase.1.natAbs.size + phase.2.natAbs.size + re.value.natAbs.size + im.value.natAbs.size + 8) ≤ 16777216 * X ^ 2
  nlinarith only [hf, hm, fr, fi, hcopy, hsq, Nat.zero_le (X ^ 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
