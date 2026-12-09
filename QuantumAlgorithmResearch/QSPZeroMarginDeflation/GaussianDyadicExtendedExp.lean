import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExpModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFullExpScans
set_option backward.isDefEq.respectTransparency false
/-! Full scalar fees, with the old loop ledger retained from the same calls.
Exact record equality permits clients to retain every previous fee field. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_extended_integer_exp_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianExtendedIntegerExp a x B b).previous = gaussianLoopScanIntegerExp a x B b := by
  simp only [gaussianExtendedIntegerExp, gaussian_scan_exp_setup_value,
    gaussianScanExpFinish, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussian_scan_int_mul_value, gaussian_scan_int_div_value, gaussianScanNatAdd,
    gaussianLoopScanIntegerExp, Nat.cast_pow, Nat.cast_ofNat]

theorem gaussian_extended_integer_exp_total (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianExtendedIntegerExp a x B b
    r.previous.charge + r.extraCharge = (gaussianScanIntegerExp a x B b).charge := by
  simp only [gaussianExtendedIntegerExp, gaussianScanIntegerExp]
  omega

/-- G257: the same value and every old loop fee, plus exact new total. -/
theorem gaussian_extended_integer_exp_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianExtendedIntegerExp a x B b
    r.previous = gaussianLoopScanIntegerExp a x B b ∧
    r.previous.charge + r.extraCharge = (gaussianScanIntegerExp a x B b).charge :=
  ⟨gaussian_extended_integer_exp_previous a B b x, gaussian_extended_integer_exp_total a B b x⟩

theorem gaussian_extended_split_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianExtendedSplitCore a x B b).previous = gaussianLoopScanSplitCore a x B b := by
  simp only [gaussianExtendedSplitCore, gaussian_extended_integer_exp_previous, gaussianLoopScanSplitCore]

/-- Exact separation into the two complete scalar executions. -/
theorem gaussian_extended_split_total (a B b : ℕ) (x : GaussianDyadicScalar) :
    let p := gaussianSplitPrecision B b
    let pi := gaussianCountedPi (p + x.2.natAbs.size + 2)
    let red := gaussianPhaseReduction a x.2 pi.value
    let y := ((2 : ℤ) ^ (p + 3) * red.remainder) / red.denominator
    let r := gaussianExtendedSplitCore a x B b
    r.previous.charge + r.extraCharge =
      (gaussianScanIntegerExp a (x.1, 0) B p).charge +
      (gaussianScanIntegerExp (p + 3) (0, y) 8 (p + 3)).charge := by
  dsimp only
  rw [← gaussian_extended_integer_exp_total, ← gaussian_extended_integer_exp_total]
  dsimp only [gaussianExtendedSplitCore]
  omega

/-- G258: both complete scalar fees, with exact preservation of old fields. -/
theorem gaussian_extended_split_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianExtendedSplitCore a x B b
    r.previous = gaussianLoopScanSplitCore a x B b ∧
    (∀ W : ℕ, GaussianSplitAllWorkBounded a x B b W →
      r.previous.charge + r.extraCharge ≤ 4194304 * gaussianSplitExpLoopSteps B b * (W + 16) ^ 2) := by
  refine ⟨gaussian_extended_split_previous a B b x, ?_⟩
  intro W hw
  let p := gaussianSplitPrecision B b
  let y := gaussianReducedAngle a x.2 p
  obtain ⟨hr, _h5, _h239, _hpi, _hred, _hang, hq, _hfin, _hprod⟩ := hw
  have fr := gaussian_scan_integer_exp_charge a B p W (x.1, 0) hr
  have fq := gaussian_scan_integer_exp_charge (p + 3) 8 (p + 3) W (0, y) hq
  dsimp only at fr fq ⊢
  rw [gaussian_extended_split_total]
  simp only [(gaussian_counted_pi_correct (gaussianSplitPrecision B b + x.2.natAbs.size + 2)).1]
  change (gaussianScanIntegerExp a (x.1, 0) B p).charge +
    (gaussianScanIntegerExp (p + 3) (0, y) 8 (p + 3)).charge ≤ _
  calc
    _ ≤ 4194304 * (gaussianExpTerms B (p + 2) + gaussianExpScale B + 2) * (W + 16) ^ 2 +
        4194304 * (gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 2) * (W + 16) ^ 2 :=
      Nat.add_le_add fr fq
    _ = _ := by dsimp only [gaussianSplitExpLoopSteps, p]; ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
