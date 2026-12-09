import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResources
set_option backward.isDefEq.respectTransparency false
/-! Complete old setup and conservative numeric-generation slot coverage.
No phase uses an independently evaluated old producer to recover numerical data. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G362: the eight actual calls retain the complete old value and charge. -/
theorem gaussian_outer_setup_lifetime_previous (p : GaussianParameterValues) :
    (gaussianOuterSetupLifetime p).previous = gaussianOuterSetupScan p := rfl

private theorem fold_max_acc_le (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons b xs ih => exact (le_max_left a b).trans (ih (max a b))

private theorem fold_max_stage_le (xs : List ℕ) (a n : ℕ) (hn : n ∈ xs) :
    n ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hn
  | cons b xs ih =>
    simp only [List.mem_cons] at hn
    rw [List.foldl_cons]
    rcases hn with hn | hn
    · rw [hn]
      exact (le_max_right a b).trans (fold_max_acc_le xs (max a b))
    · exact ih (max a b) hn

/-- All locals are retained until the conservative seven-word copied record. -/
theorem gaussian_outer_setup_lifetime_peak_eq (p : GaussianParameterValues) :
    (gaussianOuterSetupLifetime p).peak =
      gaussianOuterSetupInputWords p + gaussianOuterSetupWord 2 +
        2 * gaussianOuterSetupOutputWords (gaussianOuterSetupLifetime p).previous.value +
        gaussianOuterSetupWord (p.first + p.first) := by
  dsimp only [gaussianOuterSetupLifetime]
  simp only [List.foldl_cons, List.foldl_nil]
  repeat' rw [max_eq_right (by omega)]
  simp only [gaussianOuterSetupOutputWords, gaussianScanNatAdd]
  ring

/-- G363: complete input/constant/output coverage and each declared phase. -/
theorem gaussian_outer_setup_lifetime_coverage (p : GaussianParameterValues) :
    let r := gaussianOuterSetupLifetime p
    gaussianOuterSetupInputWords p + gaussianOuterSetupWord 2 ≤ r.peak ∧
    gaussianOuterSetupOutputWords r.previous.value ≤ r.peak ∧
    (∀ stage ∈ r.stages, stage ≤ r.peak) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [gaussian_outer_setup_lifetime_peak_eq]; omega
  · rw [gaussian_outer_setup_lifetime_peak_eq]; omega
  · intro stage hs
    exact fold_max_stage_le (gaussianOuterSetupLifetime p).stages 0 stage hs

private theorem setup_input_word_bound (p : GaussianParameterValues) :
    gaussianOuterSetupInputWords p ≤ p.k + p.s + p.first + p.log + p.half + p.last + 6 := by
  have hs (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hk := hs p.k
  have ht := hs p.s
  have hf := hs p.first
  have hl := hs p.log
  have hh := hs p.half
  have hz := hs p.last
  dsimp only [gaussianOuterSetupInputWords, gaussianOuterSetupWord]
  omega

private theorem setup_output_word_bound (p : GaussianParameterValues) :
    gaussianOuterSetupOutputWords (gaussianOuterSetupScan p).value ≤
      3 * (p.k + p.s + p.first + p.log + p.half + p.last) + 14 := by
  rw [gaussian_outer_setup_scan_value]
  have hs : (2 * p.first + p.s).size ≤ 2 * p.first + p.s := Nat.size_le.mpr Nat.lt_two_pow_self
  have hb : (p.s + 2).size ≤ p.s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [gaussianOuterSetupOutputWords, gaussianOuterSetupReference, gaussianOuterSetupWord, Nat.size_pow]
  omega

/-- G364: no caller-supplied intermediate widths or P validity. -/
theorem gaussian_outer_setup_lifetime_peak_bound (p : GaussianParameterValues) :
    (gaussianOuterSetupLifetime p).peak ≤
      256 * (p.k + p.s + p.first + p.log + p.half + p.last + 16) := by
  rw [gaussian_outer_setup_lifetime_peak_eq, gaussian_outer_setup_lifetime_previous]
  have hi := setup_input_word_bound p
  have ho := setup_output_word_bound p
  have ht : (p.first + p.first).size ≤ p.first + p.first := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [gaussianOuterSetupWord, show (2 : ℕ).size = 2 by decide]
  omega

/-- G365: actual old plan retains both numerical/fee identity and slot bounds. -/
theorem gaussian_parameter_outer_setup_lifetime_certificate : ∀ (d t : ℕ),
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let p := (gaussianParameterScan d t).value
    let r := gaussianOuterSetupLifetime p
    r.previous = gaussianOuterSetupScan p ∧
    r.previous.value = gaussianOuterSetupReference p ∧
    r.previous.charge ≤ (2 : ℕ) ^ 20 * (k + s + v + 16) ∧
    r.peak ≤ (2 : ℕ) ^ 16 * (k + s + v + 16) ∧
    gaussianOuterSetupInputWords p + gaussianOuterSetupWord 2 ≤ r.peak ∧
    gaussianOuterSetupOutputWords r.previous.value ≤ r.peak := by
  intro d t
  dsimp only
  have hv := gaussian_outer_setup_lifetime_previous (gaussianParameterScan d t).value
  have hcover := gaussian_outer_setup_lifetime_coverage (gaussianParameterScan d t).value
  refine ⟨hv, ?_, ?_, ?_, hcover.1, hcover.2.1⟩
  · rw [hv]
    exact gaussian_outer_setup_scan_value _
  · rw [hv]
    have hfee := gaussian_outer_setup_scan_charge (gaussianParameterScan d t).value
    rw [gaussian_parameter_scan_value] at hfee ⊢
    have hp := gaussian_optimized_precision_envelope (gaussianSqrtGrid d (t + 5))
      (t + 5) (t + 5 + (d + 1).size + 2)
    apply hfee.trans
    dsimp only [gaussianParameterReference] at hp ⊢
    norm_num
    omega
  · have hpeak := gaussian_outer_setup_lifetime_peak_bound (gaussianParameterScan d t).value
    rw [gaussian_parameter_scan_value] at hpeak ⊢
    have hp := gaussian_optimized_precision_envelope (gaussianSqrtGrid d (t + 5))
      (t + 5) (t + 5 + (d + 1).size + 2)
    apply hpeak.trans
    dsimp only [gaussianParameterReference] at hp ⊢
    norm_num
    omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
