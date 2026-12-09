module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HalfSpectrumModel
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # A generic half-spectrum alias and tail kernel

This is a sequence-level kernel.  Its summability, geometric decay and sample
interpolation hypotheses must be derived from the actual analytic function in
an algorithm consumer.  Every congruent integer frequency is retained by the
sample DFT, including negative aliases and the full Nyquist bin.  The kernel
uses no special input polynomial or canonical-complement decay theorem.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

private def halfProjectionWeight (K : ℕ) (q : ℤ) : ℝ :=
  if q % (2 * K : ℕ) = 0 then 1 / 2
  else if q % (2 * K : ℕ) ≤ K then 1 else 0

private def positiveHalfWeight (q : ℤ) : ℝ :=
  if q = 0 then 1 / 2 else if 0 < q then 1 else 0

private theorem halfProjectionWeight_bound (K : ℕ) (q : ℤ) :
    |halfProjectionWeight K q - positiveHalfWeight q| ≤ 1 := by
  unfold halfProjectionWeight positiveHalfWeight
  split_ifs <;> norm_num

/-- Strictly inside the half-grid bandwidth the weights agree.  The inequality
must remain strict: the frequency `-K` aliases into the retained Nyquist bin. -/
private theorem halfProjectionWeight_low (K : ℕ) (hK : 0 < K)
    (q : ℤ) (hq : q.natAbs < K) :
    halfProjectionWeight K q = positiveHalfWeight q := by
  cases q with
  | ofNat n =>
    have hn : n < K := hq
    have he : (n : ℤ) % (2 * K : ℕ) = n :=
      Int.emod_eq_of_lt (by omega) (by omega)
    change halfProjectionWeight K (n : ℤ) = positiveHalfWeight (n : ℤ)
    dsimp only [halfProjectionWeight, positiveHalfWeight]
    rw [he]
    split_ifs <;> first | rfl | omega
  | negSucc n =>
    have hn : n + 1 < K := hq
    have he : (Int.negSucc n) % (2 * K : ℕ) = (2 * K : ℕ) - (n + 1) := by
      change (-(n + 1 : ℤ)) % (2 * K : ℕ) = (2 * K : ℕ) - (n + 1)
      push_cast
      rw [show -(n + 1 : ℤ) = (2 * (K : ℤ) - (n + 1)) - 2 * K by ring,
        Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    change halfProjectionWeight K (-(n + 1 : ℤ)) = positiveHalfWeight (-(n + 1 : ℤ))
    dsimp only [halfProjectionWeight, positiveHalfWeight]
    change (-(n + 1 : ℤ)) % (2 * K : ℕ) = (2 * K : ℕ) - (n + 1) at he
    rw [he]
    split_ifs <;> first | rfl | omega

private theorem halfProjectionWeight_filtered (K : ℕ) (hK : 0 < K) (q : ℤ) :
    (∑ l ∈ Finset.range (K + 1), if ((2 * K : ℕ) : ℤ) ∣ q - l then
      (if l = 0 then (1 / 2 : ℝ) else 1) else 0) = halfProjectionWeight K q := by
  have hN : (2 * K : ℤ) ≠ 0 := by omega
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg q hN)
  have hv' : q % ((2 * K : ℕ) : ℤ) = v := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hv
  have hfilter (l : ℕ) (hl : l ∈ Finset.range (K + 1)) :
      ((2 * K : ℕ) : ℤ) ∣ q - l ↔ v = l := by
    have hln : l < K + 1 := Finset.mem_range.mp hl
    have hlmod : (l : ℤ) % (2 * K : ℕ) = l :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hv', hlmod]
    exact Nat.cast_inj
  calc
    _ = ∑ l ∈ Finset.range (K + 1), if v = l then
        (if l = 0 then (1 / 2 : ℝ) else 1) else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      simp only [hfilter l hl]
    _ = halfProjectionWeight K q := by
      dsimp only [halfProjectionWeight]
      rw [hv']
      simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.cast_eq_zero, Nat.cast_le]
      split_ifs <;> first | rfl | omega

private theorem geometric_nat_tail (B r : ℝ) (hB : 0 ≤ B) (hr : 1 < r) (K : ℕ) :
    (∑' n : ℕ, if K ≤ n then B / r ^ n else 0) = B * r / (r - 1) / r ^ K := by
  have hr0 : 0 < r := by linarith
  have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
    ((inv_lt_one₀ hr0).mpr hr)).mul_left B
  have hbase : Summable (fun n : ℕ => B / r ^ n) := by
    simpa only [div_eq_mul_inv, inv_pow] using hgeom
  have hs : Summable (fun n : ℕ => if K ≤ n then B / r ^ n else 0) := by
    apply hbase.of_norm_bounded
    intro n
    have hpos : 0 ≤ B / r ^ n := by positivity
    split_ifs
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using (le_refl (B / r ^ n))
    · simpa only [norm_zero] using hpos
  have hzero : (∑ n ∈ Finset.range K, if K ≤ n then B / r ^ n else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [show ¬ K ≤ n by have := Finset.mem_range.mp hn; omega]
  have he := hs.sum_add_tsum_nat_add K
  rw [hzero, zero_add] at he
  rw [← he]
  simp only [Nat.le_add_left, ite_true, pow_add]
  calc
    _ = (B / r ^ K) * ∑' n : ℕ, (r⁻¹) ^ n := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [inv_pow]
      ring
    _ = B * r / (r - 1) / r ^ K := by
      rw [tsum_geometric_of_lt_one (inv_nonneg.mpr hr0.le) ((inv_lt_one₀ hr0).mpr hr)]
      field_simp

private theorem geometric_int_tail (B r : ℝ) (hB : 0 ≤ B) (hr : 1 < r)
    (K : ℕ) (hK : 0 < K) :
    (∑' q : ℤ, if K ≤ q.natAbs then B / r ^ q.natAbs else 0) =
      2 * B * r / (r - 1) / r ^ K := by
  have hr0 : 0 < r := by linarith
  have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
    ((inv_lt_one₀ hr0).mpr hr)).mul_left B
  have hn : Summable (fun n : ℕ => B / r ^ n) := by
    simpa only [div_eq_mul_inv, inv_pow] using hgeom
  have hbase : Summable (fun q : ℤ => B / r ^ q.natAbs) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa only [Int.natAbs_natCast, Int.natAbs_neg] using hn
  let f : ℤ → ℝ := fun q => if K ≤ q.natAbs then B / r ^ q.natAbs else 0
  have hf : Summable f := by
    apply hbase.of_norm_bounded
    intro q
    have hpos : 0 ≤ B / r ^ q.natAbs := by positivity
    dsimp only [f]
    split_ifs
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using (le_refl (B / r ^ q.natAbs))
    · simpa only [norm_zero] using hpos
  have hfpos := (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hfneg := (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hf).2
  have hz : f 0 = 0 := by simp [f, hK.ne']
  have hshift : (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) = ∑' n : ℕ, f n := by
    have he := hfpos.tsum_eq_zero_add
    simp only [Nat.cast_zero, hz, zero_add] at he
    simpa only [f, Int.natAbs_natCast, Int.natAbs_neg, Nat.cast_add, Nat.cast_one]
      using he.symm
  change (∑' q : ℤ, f q) = _
  simp only [Nat.cast_add, Nat.cast_one] at hshift
  rw [tsum_of_nat_of_neg_add_one hfpos hfneg, hshift]
  have htail : (∑' n : ℕ, f n) = B * r / (r - 1) / r ^ K := by
    simpa only [f, Int.natAbs_natCast] using geometric_nat_tail B r hB hr K
  rw [htail]
  ring

/-- The discrepancy of the two weighted integer series is bounded by the full
two-sided tail, including `-K`.  The bound `r ≤ 2` is used only at the last step. -/
private theorem half_projection_tail_bound (a : ℤ → ℂ) (ha : Summable a)
    (B r : ℝ) (hB : 0 ≤ B) (hr : 1 < r) (hr2 : r ≤ 2)
    (hcoeff : ∀ q : ℤ, ‖a q‖ ≤ B / r ^ q.natAbs)
    (K : ℕ) (hK : 0 < K) (ω : ℂ) (hω : ‖ω‖ = 1) (j : ℤ) :
    ‖(∑' q : ℤ, (halfProjectionWeight K q : ℂ) * a q * ω ^ (q * j)) -
      (∑' q : ℤ, (positiveHalfWeight q : ℂ) * a q * ω ^ (q * j))‖ ≤
      4 * B / ((r - 1) * r ^ K) := by
  have hr0 : 0 < r := by linarith
  have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
    ((inv_lt_one₀ hr0).mpr hr)).mul_left B
  have hn : Summable (fun n : ℕ => B / r ^ n) := by
    simpa only [div_eq_mul_inv, inv_pow] using hgeom
  have hbase : Summable (fun q : ℤ => B / r ^ q.natAbs) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa only [Int.natAbs_natCast, Int.natAbs_neg] using hn
  let tail : ℤ → ℝ := fun q => if K ≤ q.natAbs then B / r ^ q.natAbs else 0
  have ht : Summable tail := by
    apply hbase.of_norm_bounded
    intro q
    have hpos : 0 ≤ B / r ^ q.natAbs := by positivity
    dsimp only [tail]
    split_ifs
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using (le_refl (B / r ^ q.natAbs))
    · simpa only [norm_zero] using hpos
  have hweight (q : ℤ) : ‖(halfProjectionWeight K q : ℂ)‖ ≤ 1 ∧
      ‖(positiveHalfWeight q : ℂ)‖ ≤ 1 := by
    constructor
    · unfold halfProjectionWeight
      split_ifs <;> norm_num
    · unfold positiveHalfWeight
      split_ifs <;> norm_num
  have hb : Summable (fun q : ℤ => (halfProjectionWeight K q : ℂ) * a q * ω ^ (q * j)) := by
    apply ha.norm.of_norm_bounded
    intro q
    simp only [norm_mul, norm_zpow, hω, one_zpow, mul_one]
    simpa using mul_le_mul_of_nonneg_right (hweight q).1 (norm_nonneg (a q))
  have hc : Summable (fun q : ℤ => (positiveHalfWeight q : ℂ) * a q * ω ^ (q * j)) := by
    apply ha.norm.of_norm_bounded
    intro q
    simp only [norm_mul, norm_zpow, hω, one_zpow, mul_one]
    simpa using mul_le_mul_of_nonneg_right (hweight q).2 (norm_nonneg (a q))
  let e : ℤ → ℂ := fun q =>
    ((halfProjectionWeight K q - positiveHalfWeight q : ℝ) : ℂ) * a q * ω ^ (q * j)
  have he (q : ℤ) : ‖e q‖ ≤ tail q := by
    dsimp only [e, tail]
    by_cases hq : q.natAbs < K
    · rw [halfProjectionWeight_low K hK q hq, sub_self]
      simp [show ¬ K ≤ q.natAbs by omega]
    · rw [ite_eq_left (by omega : K ≤ q.natAbs)]
      simp only [norm_mul, norm_zpow, hω, one_zpow, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul (halfProjectionWeight_bound K q) (hcoeff q)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hes : Summable e := ht.of_norm_bounded he
  have hdiff :
      (∑' q : ℤ, (halfProjectionWeight K q : ℂ) * a q * ω ^ (q * j)) -
      (∑' q : ℤ, (positiveHalfWeight q : ℂ) * a q * ω ^ (q * j)) = ∑' q : ℤ, e q := by
    rw [← hb.tsum_sub hc]
    apply tsum_congr
    intro q
    dsimp only [e]
    push_cast
    ring
  rw [hdiff]
  calc
    ‖∑' q : ℤ, e q‖ ≤ ∑' q : ℤ, ‖e q‖ := norm_tsum_le_tsum_norm hes.norm
    _ ≤ ∑' q : ℤ, tail q := hes.norm.tsum_le_tsum he ht
    _ = 2 * B * r / (r - 1) / r ^ K := geometric_int_tail B r hB hr K hK
    _ ≤ 4 * B / ((r - 1) * r ^ K) := by
      rw [div_div]
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < (r - 1) * r ^ K)).mpr
      nlinarith

private theorem project_alias_series
    (K : ℕ) (hK : 0 < K) (ω : ℂ) (hω : IsPrimitiveRoot ω (2 * K))
    (a : ℤ → ℂ) (ha : Summable a) (j : ℕ) :
    (∑ l ∈ Finset.range (K + 1),
      (if l = 0 then (2 : ℂ)⁻¹ else 1) *
        (∑' q : ℤ, if ((2 * K : ℕ) : ℤ) ∣ q - l then a q else 0) * ω ^ (l * j)) =
      ∑' q : ℤ, (halfProjectionWeight K q : ℂ) * a q * ω ^ (q * j) := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have halias (l : ℕ) : Summable (fun q : ℤ =>
      if ((2 * K : ℕ) : ℤ) ∣ q - l then a q else 0) := by
    apply ha.norm.of_norm_bounded
    intro q
    split_ifs <;> simp
  let α : ℕ → ℂ := fun l => if l = 0 then (2 : ℂ)⁻¹ else 1
  have hterms (l : ℕ) : Summable (fun q : ℤ =>
      α l * (if ((2 * K : ℕ) : ℤ) ∣ q - l then a q else 0) * ω ^ (l * j)) :=
    ((halias l).mul_left (α l)).mul_right (ω ^ (l * j))
  have hcomm := Summable.tsum_finsetSum (s := Finset.range (K + 1)) (fun l _ => hterms l)
  have hexpand (l : ℕ) : α l *
      (∑' q : ℤ, if ((2 * K : ℕ) : ℤ) ∣ q - l then a q else 0) * ω ^ (l * j) =
      ∑' q : ℤ, α l * (if ((2 * K : ℕ) : ℤ) ∣ q - l then a q else 0) * ω ^ (l * j) := by
    rw [← (halias l).tsum_mul_left, ← ((halias l).mul_left (α l)).tsum_mul_right]
  change (∑ l ∈ Finset.range (K + 1), α l *
    (∑' q : ℤ, if ((2 * K : ℕ) : ℤ) ∣ q - l then a q else 0) * ω ^ (l * j)) = _
  simp_rw [hexpand]
  rw [← hcomm]
  apply tsum_congr
  intro q
  have hw : (∑ l ∈ Finset.range (K + 1),
      if ((2 * K : ℕ) : ℤ) ∣ q - l then α l else 0) = (halfProjectionWeight K q : ℂ) := by
    dsimp only [α]
    have hh := congrArg (fun x : ℝ => (x : ℂ)) (halfProjectionWeight_filtered K hK q)
    norm_num only [Complex.ofReal_sum, apply_ite, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero,
      Complex.ofReal_inv, one_div] at hh ⊢
    exact hh
  calc
    _ = (∑ l ∈ Finset.range (K + 1),
        if ((2 * K : ℕ) : ℤ) ∣ q - l then α l else 0) * a q * ω ^ (q * j) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hql : ((2 * K : ℕ) : ℤ) ∣ q - l
      · simp only [hql, ite_true]
        have hphase : ω ^ (l * j) = ω ^ (q * j) := by
          have he := (hω.zpow_eq_one_iff_dvd (q - l)).mpr hql
          rw [zpow_sub₀ hω0, zpow_natCast] at he
          have hp := congrArg (fun u : ℂ => u ^ j) (eq_of_div_eq_one he)
          simpa only [← zpow_natCast, ← zpow_mul, Nat.cast_mul] using hp.symm
        rw [hphase]
      · simp only [ite_eq_right hql, mul_zero, zero_mul]
    _ = _ := by rw [hw]

private theorem positive_half_series
    (a : ℤ → ℂ) (ha : Summable a) (ω : ℂ) (hω : ‖ω‖ = 1) (j : ℕ) :
    (∑' q : ℤ, (positiveHalfWeight q : ℂ) * a q * ω ^ (q * j)) =
      (∑' n : ℕ, a n * ω ^ (n * j)) - a 0 / 2 := by
  let g : ℤ → ℂ := fun q => (positiveHalfWeight q : ℂ) * a q * ω ^ (q * j)
  have hg : Summable g := by
    apply ha.norm.of_norm_bounded
    intro q
    have hc : ‖(positiveHalfWeight q : ℂ)‖ ≤ 1 := by
      unfold positiveHalfWeight
      split_ifs <;> norm_num
    dsimp only [g]
    simp only [norm_mul, norm_zpow, hω, one_zpow, mul_one]
    simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg (a q))
  have hgpos := (summable_int_iff_summable_nat_and_neg.mp hg).1
  have hgzero (n : ℕ) : g (-((n + 1 : ℕ) : ℤ)) = 0 := by
    have hn0 : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hnneg : ¬ 0 < -((n + 1 : ℕ) : ℤ) := by omega
    dsimp only [g, positiveHalfWeight]
    simp only [ite_eq_right hn0, ite_eq_right hnneg, Complex.ofReal_zero, zero_mul]
  have hgn : Summable (fun n : ℕ => g (-((n + 1 : ℕ) : ℤ))) := by
    simp_rw [hgzero]
    exact summable_zero
  have hnat : Summable (fun n : ℕ => a n * ω ^ (n * j)) := by
    apply (summable_int_iff_summable_nat_and_neg.mp ha).1.norm.of_norm_bounded
    intro n
    simp only [norm_mul, norm_pow, hω, one_pow, mul_one]
    exact le_rfl
  change (∑' q : ℤ, g q) = _
  rw [tsum_of_nat_of_neg_add_one hgpos hgn]
  have hnzero : (∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))) = 0 := by
    simp_rw [hgzero]
    exact tsum_zero
  simp only [Nat.cast_add, Nat.cast_one] at hnzero
  rw [hnzero, add_zero, hgpos.tsum_eq_zero_add, hnat.tsum_eq_zero_add]
  have htail : (∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) =
      ∑' n : ℕ, a ((n + 1 : ℕ) : ℤ) * ω ^ ((n + 1) * j) := by
    apply tsum_congr
    intro n
    have hn0 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hnpos : 0 < ((n + 1 : ℕ) : ℤ) := by omega
    dsimp only [g, positiveHalfWeight]
    simp only [ite_eq_right hn0, ite_eq_left hnpos, Complex.ofReal_one, one_mul]
    rw [show ((n + 1 : ℕ) : ℤ) * (j : ℤ) = (((n + 1) * j : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast]
  rw [htail]
  simp only [g, positiveHalfWeight, Nat.cast_zero, ite_true, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, zero_mul, zpow_zero, mul_one, pow_zero]
  ring

/-- G26: the literal discrete sample half-spectrum differs from the outer
half-series by the safe uniform bound `4B / ((r-1) r^K)`.  This generic kernel
retains both alias signs, the full Nyquist mode and the DC half weight.
Its spectral premises are kernel inputs, not an algorithm-input certificate. -/
theorem discrete_half_spectrum_error
    (K : ℕ) (ω : ℂ) (a : ℤ → ℂ) (samples : Fin (2 * K) → ℂ) (r B : ℝ)
    (hK : 0 < K) (hω : IsPrimitiveRoot ω (2 * K)) (hωnorm : ‖ω‖ = 1)
    (hr : 1 < r) (hr2 : r ≤ 2) (hB : 0 ≤ B) (ha : Summable a)
    (hcoeff : ∀ q : ℤ, ‖a q‖ ≤ B / r ^ q.natAbs)
    (hs : ∀ l : Fin (2 * K),
      HasSum (fun q : ℤ => a q * ω ^ (q * l.val)) (samples l))
    (j : ℕ) :
    ‖discreteHalfSpectrum (2 * K) samples ω j - outerHalfSeries a (ω ^ j)‖ ≤
      4 * B / ((r - 1) * r ^ K) := by
  have hN : 0 < 2 * K := by omega
  let A : ℕ → ℂ := sampleLogCoefficient (2 * K) samples ω
  have hA (n : ℕ) : A n =
      ∑' q : ℤ, if ((2 * K : ℕ) : ℤ) ∣ q - n then a q else 0 := by
    dsimp only [A, sampleLogCoefficient]
    simpa only [Nat.cast_mul] using
      canonicalComplement_sample_alias (2 * K) (n : ℤ) ω hN hω hωnorm a ha samples hs
  have hfinite : (∑ l ∈ Finset.range (K + 1),
      (if l = 0 then (2 : ℂ)⁻¹ else 1) * A l * ω ^ (l * j)) =
      (2 : ℂ)⁻¹ * A 0 +
        ∑ l ∈ Finset.range (K + 1), if l = 0 then 0 else A l * ω ^ (l * j) := by
    have hterm (l : ℕ) : (if l = 0 then (2 : ℂ)⁻¹ else 1) * A l * ω ^ (l * j) =
        (if l = 0 then (2 : ℂ)⁻¹ * A 0 else 0) +
          (if l = 0 then 0 else A l * ω ^ (l * j)) := by
      by_cases hl : l = 0 <;> simp [hl]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp
  have hproject : (2 : ℂ)⁻¹ * A 0 +
      (∑ l ∈ Finset.range (K + 1), if l = 0 then 0 else A l * ω ^ (l * j)) =
      ∑' q : ℤ, (halfProjectionWeight K q : ℂ) * a q * ω ^ (q * j) := by
    rw [← hfinite]
    simp_rw [hA]
    exact project_alias_series K hK ω hω a ha j
  have houter : outerHalfSeries a (ω ^ j) =
      ∑' q : ℤ, (positiveHalfWeight q : ℂ) * a q * ω ^ (q * j) := by
    rw [positive_half_series a ha ω hωnorm j]
    unfold outerHalfSeries
    congr 1
    apply tsum_congr
    intro n
    rw [← pow_mul, Nat.mul_comm]
  unfold discreteHalfSpectrum
  rw [show (2 * K) / 2 = K by omega]
  change ‖(2 : ℂ)⁻¹ * A 0 +
    (∑ l ∈ Finset.range (K + 1), if l = 0 then 0 else A l * ω ^ (l * j)) -
    outerHalfSeries a (ω ^ j)‖ ≤ _
  rw [hproject, houter]
  exact half_projection_tail_bound a ha B r hB hr hr2 hcoeff K hK ω hωnorm j

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
