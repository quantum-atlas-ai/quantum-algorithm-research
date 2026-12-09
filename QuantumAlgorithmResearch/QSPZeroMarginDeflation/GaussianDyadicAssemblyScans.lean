import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicResources
set_option backward.isDefEq.respectTransparency false
/-! Actual binary precision conversion followed by paid signed clipping. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem assembly_min_bits (x y : ℤ) :
    (min x y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

private theorem assembly_clamp_bits (b : ℕ) (n : ℤ) :
    (gaussianClampScalar b n).natAbs.size ≤ b + 1 := by
  have hp : (0 : ℤ) ≤ 2 ^ b := by positivity
  have hb : |gaussianClampScalar b n| ≤ (2 : ℤ) ^ b := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
  rw [← Int.natCast_natAbs] at hb
  have hh : (gaussianClampScalar b n).natAbs ≤ (2 : ℕ) ^ b := by exact_mod_cast hb
  simpa only [Nat.size_pow] using Nat.size_le_size hh

theorem gaussian_scan_clamp_pair_value (b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianScanClampPair b x).value = gaussianClampPair b x := by
  simp only [gaussianScanClampPair, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussianScanIntNeg, gaussianScanClip, gaussianClampPair, gaussianClampScalar, Nat.cast_pow, Nat.cast_ofNat]

/-- G280: the one shared threshold clips both actual inputs and pays copies. -/
theorem gaussian_scan_clamp_pair_certificate (b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianScanClampPair b x
    r.value = gaussianClampPair b x ∧ GaussianScalarBits r.value (b + 1) ∧
    r.charge ≤ 1024 * (b + x.1.natAbs.size + x.2.natAbs.size + 16) := by
  have hc1 := assembly_clamp_bits b x.1
  have hc2 := assembly_clamp_bits b x.2
  refine ⟨gaussian_scan_clamp_pair_value b x, ?_, ?_⟩
  · rw [gaussian_scan_clamp_pair_value]; exact ⟨hc1, hc2⟩
  · have hp : ((2 : ℤ) ^ b).natAbs.size = b + 1 := by norm_num [Int.natAbs_pow, Nat.size_pow]
    have hm1 := assembly_min_bits ((2 : ℤ) ^ b) x.1
    have hm2 := assembly_min_bits ((2 : ℤ) ^ b) x.2
    rw [hp] at hm1 hm2
    have hbs : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [gaussianClampScalar] at hc1 hc2
    simp only [gaussianScanClampPair, gaussian_scan_pow2_value, gaussianScanNatCast,
      gaussianScanIntNeg, gaussianScanClip, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_neg]
    dsimp only [gaussianScanNatPow2]
    simp only [Nat.size_pow, hp]
    omega

theorem gaussian_scan_phase_finish_value (e b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianScanPhaseFinish e b x).value =
      gaussianClampPair b (gaussianShiftScalar e b x.1, gaussianShiftScalar e b x.2) := by
  simp only [gaussianScanPhaseFinish, gaussian_scan_clamp_pair_value,
    gaussian_binary_source_scalar_value, gaussian_short_shift_scalar_eq]

/-- G281: real binary shifts, with no cost proportional to the source exponent. -/
theorem gaussian_scan_phase_finish_certificate (e b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianScanPhaseFinish e b x
    r.value = gaussianClampPair b (gaussianShiftScalar e b x.1, gaussianShiftScalar e b x.2) ∧
    GaussianScalarBits r.value (b + 1) ∧
    r.charge ≤ 131072 * (x.1.natAbs.size + x.2.natAbs.size + b + e.size + 16) ^ 2 := by
  let U := x.1.natAbs.size + x.2.natAbs.size + b + e.size + 16
  let re := gaussianBinarySourceScalar e b x.1
  let im := gaussianBinarySourceScalar e b x.2
  have hU : 16 ≤ U := by dsimp only [U]; omega
  have hbs : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have scalar (n : ℤ) (hn : n.natAbs.size + b + e.size + 8 ≤ U) :
      (gaussianBinarySourceScalar e b n).charge ≤ 4096 * U ^ 2 := by
    calc
      _ ≤ 2048 * (n.natAbs.size + 1) * (n.natAbs.size + b + e.size + b.size + 8) :=
        (gaussian_binary_source_scalar_certificate e b n).2
      _ ≤ 2048 * U * (2 * U) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (by omega : n.natAbs.size + 1 ≤ U)) (by omega)
      _ = _ := by ring
  have hr := scalar x.1 (by dsimp only [U]; omega)
  have hi := scalar x.2 (by dsimp only [U]; omega)
  have bits (n : ℤ) : (gaussianBinarySourceScalar e b n).value.natAbs.size ≤ n.natAbs.size + b := by
    rw [gaussian_binary_source_scalar_value, gaussian_short_shift_scalar_eq]
    exact (gaussian_shift_scalar_bits e b n).trans (by omega)
  have hbr : re.value.natAbs.size ≤ x.1.natAbs.size + b := bits x.1
  have hbi : im.value.natAbs.size ≤ x.2.natAbs.size + b := bits x.2
  have hc := gaussian_scan_clamp_pair_certificate b (re.value, im.value)
  have hcfee : (gaussianScanClampPair b (re.value, im.value)).charge ≤ 3072 * U := by
    have h := hc.2.2
    change _ ≤ 1024 * (b + re.value.natAbs.size + im.value.natAbs.size + 16) at h
    apply h.trans
    dsimp only [U]
    omega
  refine ⟨gaussian_scan_phase_finish_value e b x, hc.2.1, ?_⟩
  have hsq : U ≤ U ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ U) (by decide : 1 ≤ 2)
  change re.charge + im.charge + (gaussianScanClampPair b (re.value, im.value)).charge ≤ 131072 * U ^ 2
  nlinarith only [hr, hi, hcfee, hsq, Nat.zero_le (U ^ 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
