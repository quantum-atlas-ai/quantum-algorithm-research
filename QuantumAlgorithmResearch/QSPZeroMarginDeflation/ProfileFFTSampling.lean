module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTModel
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Actual first-transform Laurent sampling

The zero-padded low and high frequency bands are disjoint under the frozen
strict bandwidth bound.  A bijection sends the high bins to the negative
frequencies.  The positive FFT is unnormalised, so no extra factor of its grid
length occurs.  Real coefficients may be signed; bandwidth/grid exponent zero
are included.  This is sampling correctness, not a logarithm or FFT error bound.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

private theorem split_laurent_bin (n N r : ℕ) (q : ℕ → ℂ)
    (hfit : 2 * n < N) (_hr : r < N) :
    (if r ≤ n then q r else if N - n ≤ r then q (N - r) else 0) =
      (if r ≤ n then q r else 0) +
        (if N - n ≤ r then q (N - r) else 0) := by
  by_cases hlo : r ≤ n
  · have hhi : ¬N - n ≤ r := by omega
    simp [hlo, hhi]
  · simp [hlo]

private theorem low_band_sum (n N : ℕ) (q : ℕ → ℂ) (z : ℂ)
    (hfit : 2 * n < N) :
    (∑ r ∈ Finset.range N, if r ≤ n then q r * z ^ r else 0) =
      ∑ r ∈ Finset.range (n + 1), q r * z ^ r := by
  classical
  rw [← Finset.sum_filter]
  have hs : (Finset.range N).filter (fun r => r ≤ n) = Finset.range (n + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]

private theorem high_band_sum (n N : ℕ) (q : ℕ → ℂ) (z : ℂ)
    (hfit : 2 * n < N) :
    (∑ r ∈ Finset.range N, if N - n ≤ r then q (N - r) * z ^ r else 0) =
      ∑ l ∈ Finset.range (n + 1), if l = 0 then 0 else q l * z ^ (N - l) := by
  classical
  calc
    _ = ∑ r ∈ (Finset.range N).filter (fun r => N - n ≤ r),
        q (N - r) * z ^ r := by rw [Finset.sum_filter]
    _ = ∑ l ∈ (Finset.range (n + 1)).filter (fun l => l ≠ 0),
        q l * z ^ (N - l) := by
      symm
      apply Finset.sum_bij (fun l _ => N - l)
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨N - r, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          omega
        · omega
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_range] at hl
        have hback : N - (N - l) = l := by omega
        rw [hback]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l = 0 <;> simp [hl]

private theorem root_negative_power (N l : ℕ) (z : ℂ)
    (hN : 0 < N) (hl : l ≤ N) (hz : z ^ N = 1) :
    z ^ (N - l) = z ^ (-(l : ℤ)) := by
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hN.ne'] at hz
    exact zero_ne_one hz
  calc
    z ^ (N - l) = z ^ ((N : ℤ) - (l : ℤ)) := by
      rw [← zpow_natCast z (N - l), Nat.cast_sub hl]
    _ = z ^ (N : ℤ) * (z ^ (l : ℤ))⁻¹ := by
      rw [zpow_sub₀ hz0, div_eq_mul_inv]
    _ = z ^ (-(l : ℤ)) := by
      rw [zpow_natCast z N, hz, one_mul, zpow_neg]

/-- Literal low/high padding equals the two-sided Laurent sum at any Nth root. -/
private theorem padded_laurent_sum (n N : ℕ) (q : ℕ → ℂ) (z : ℂ)
    (hfit : 2 * n < N) (hz : z ^ N = 1) :
    (∑ r ∈ Finset.range N,
      (if r ≤ n then q r else if N - n ≤ r then q (N - r) else 0) * z ^ r) =
    ∑ l ∈ Finset.range (n + 1),
      if l = 0 then q l else q l * (z ^ l + z ^ (-(l : ℤ))) := by
  have hN : 0 < N := by omega
  have hnegative :
      (∑ l ∈ Finset.range (n + 1), if l = 0 then 0 else q l * z ^ (N - l)) =
      ∑ l ∈ Finset.range (n + 1), if l = 0 then 0 else q l * z ^ (-(l : ℤ)) := by
    apply Finset.sum_congr rfl
    intro l hl
    have hlN : l ≤ N := by
      simp only [Finset.mem_range] at hl
      omega
    by_cases hl0 : l = 0
    · simp [hl0]
    · simp only [hl0, if_false]
      rw [root_negative_power N l z hN hlN hz]
  calc
    _ = ∑ r ∈ Finset.range N,
        ((if r ≤ n then q r * z ^ r else 0) +
          (if N - n ≤ r then q (N - r) * z ^ r else 0)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [split_laurent_bin n N r q hfit (Finset.mem_range.mp hr)]
      simp only [add_mul, ite_mul, zero_mul]
    _ = (∑ r ∈ Finset.range N, if r ≤ n then q r * z ^ r else 0) +
        (∑ r ∈ Finset.range N, if N - n ≤ r then q (N - r) * z ^ r else 0) :=
      Finset.sum_add_distrib
    _ = (∑ l ∈ Finset.range (n + 1), q l * z ^ l) +
        (∑ l ∈ Finset.range (n + 1), if l = 0 then 0 else q l * z ^ (-(l : ℤ))) := by
      rw [low_band_sum n N q z hfit, high_band_sum n N q z hfit, hnegative]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l = 0
      · simp [hl]
      · simp only [hl, if_false]
        rw [mul_add]

private theorem literal_laurent_range (n : ℕ) (c : Fin (n + 1) → ℝ) (z : ℂ) :
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z =
      ∑ l ∈ Finset.range (n + 1),
        if l = 0 then (c (Fin.ofNat (n + 1) l) : ℂ)
        else (c (Fin.ofNat (n + 1) l) : ℂ) * (z ^ l + z ^ (-(l : ℤ))) := by
  have hfin (l : Fin (n + 1)) : Fin.ofNat (n + 1) l.val = l := by
    apply Fin.ext
    change l.val % (n + 1) = l.val
    exact Nat.mod_eq_of_lt l.isLt
  calc
    _ = ∑ l : Fin (n + 1),
        if l.val = 0 then (c (Fin.ofNat (n + 1) l.val) : ℂ)
        else (c (Fin.ofNat (n + 1) l.val) : ℂ) *
          (z ^ l.val + z ^ (-(l.val : ℤ))) := by
      simp only [Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval, hfin, zpow_natCast]
    _ = _ := Fin.sum_univ_eq_sum_range (fun l : ℕ =>
      if l = 0 then (c (Fin.ofNat (n + 1) l) : ℂ)
      else (c (Fin.ofNat (n + 1) l) : ℂ) *
        (z ^ l + z ^ (-(l : ℤ)))) (n + 1)

/-- G18: the first actual, unnormalised positive FFT samples the same supplied
literal Laurent polynomial.  There is no input-factor or sample-certificate hypothesis. -/
theorem profile_fourier_samples_correct (n k : ℕ) (c : Fin (n + 1) → ℝ)
    (hfit : 2 * n < 2 ^ k) (j : Fin (2 ^ k)) :
    (profileFourierRun c k).profileSamples j =
      Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c
        ((Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val) := by
  let N : ℕ := 2 ^ k
  let ω : ℂ := Complex.exp ((2 * Real.pi / (N : ℕ) : ℝ) * Complex.I)
  let q : ℕ → ℂ := fun l => (c (Fin.ofNat (n + 1) l) : ℂ)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp only [ω]
    congr 1
    push_cast
    ring
  have hz : (ω ^ j.val) ^ N = 1 := by
    rw [← pow_mul, mul_comm j.val N, pow_mul, hω.pow_eq_one, one_pow]
  change (radixTwoPositiveFourier k (profileLaurentBins c k)).1 j =
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c (ω ^ j.val)
  rw [radixTwoPositiveFourier_root_semantics]
  calc
    _ = ∑ l : Fin N,
        (if l.val ≤ n then q l.val
          else if N - n ≤ l.val then q (N - l.val) else 0) * (ω ^ j.val) ^ l.val := by
      apply Finset.sum_congr rfl
      intro l _
      change (if l.val ≤ n then q l.val
        else if N - n ≤ l.val then q (N - l.val) else 0) * ω ^ (j.val * l.val) = _
      rw [pow_mul]
    _ = ∑ l ∈ Finset.range N,
        (if l ≤ n then q l else if N - n ≤ l then q (N - l) else 0) *
          (ω ^ j.val) ^ l :=
      Fin.sum_univ_eq_sum_range (fun l : ℕ =>
        (if l ≤ n then q l else if N - n ≤ l then q (N - l) else 0) *
          (ω ^ j.val) ^ l) N
    _ = ∑ l ∈ Finset.range (n + 1),
        if l = 0 then q l else q l * ((ω ^ j.val) ^ l + (ω ^ j.val) ^ (-(l : ℤ))) :=
      padded_laurent_sum n N q (ω ^ j.val) hfit hz
    _ = Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c (ω ^ j.val) :=
      (literal_laurent_range n c (ω ^ j.val)).symm

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
