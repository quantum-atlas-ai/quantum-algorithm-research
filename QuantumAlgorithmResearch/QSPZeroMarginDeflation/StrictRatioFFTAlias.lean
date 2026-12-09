module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTSamples
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Actual nonpolynomial ratio Fourier aliases. Every congruent signed mode
is retained. No polynomial DFT-exactness is used for the comparison ratio. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators ComplexOrder
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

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
  simp only [Nat.le_add_left, if_true, pow_add]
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

private theorem low_alias_unique (K n : ℕ) (hK : 0 < K) (hn : n < K) (q : ℤ)
    (hq : q.natAbs < K) (hd : ((2 * K : ℕ) : ℤ) ∣ q - n) : q = n := by
  have hnmod : (n : ℤ) % (2 * K : ℕ) = n := Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hnmod] at hd
  cases q with
  | ofNat m =>
    have hm : m < K := hq
    change (m : ℤ) % (2 * K : ℕ) = n at hd
    have hmlt : (m : ℤ) < (2 * K : ℕ) := by exact_mod_cast (show m < 2 * K by omega)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg m) hmlt] at hd
    exact hd
  | negSucc m =>
    have hm : m + 1 < K := hq
    have he : (Int.negSucc m) % (2 * K : ℕ) = (2 * K : ℕ) - (m + 1 : ℤ) := by
      change (-(m + 1 : ℤ)) % (2 * K : ℕ) = (2 * K : ℕ) - (m + 1)
      push_cast
      rw [show -(m + 1 : ℤ) = (2 * (K : ℤ) - (m + 1)) - 2 * K by ring, Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [he] at hd
    omega

private theorem alias_tail_bound (a : ℤ → ℂ) (ha : Summable a)
    (C r : ℝ) (hC : 0 ≤ C) (hr : 1 < r) (hr2 : r ≤ 2)
    (hc : ∀ q : ℤ, ‖a q‖ ≤ C / r ^ q.natAbs)
    (K n : ℕ) (hK : 0 < K) (hn : n < K) :
    ‖(∑' q : ℤ, if ((2 * K : ℕ) : ℤ) ∣ q - n then a q else 0) - a n‖ ≤
      4 * C / ((r - 1) * r ^ K) := by
  have hr0 : 0 < r := by linarith
  have hg := (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
    ((inv_lt_one₀ hr0).mpr hr)).mul_left C
  have hsN : Summable (fun n : ℕ => C / r ^ n) := by
    simpa only [div_eq_mul_inv, inv_pow] using hg
  have hsZ : Summable (fun q : ℤ => C / r ^ q.natAbs) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa only [Int.natAbs_natCast, Int.natAbs_neg] using hsN
  let tail : ℤ → ℝ := fun q => if K ≤ q.natAbs then C / r ^ q.natAbs else 0
  have ht : Summable tail := by
    apply hsZ.of_norm_bounded
    intro q
    have hp : 0 ≤ C / r ^ q.natAbs := by positivity
    dsimp only [tail]
    split_ifs
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using le_refl (C / r ^ q.natAbs)
    · simpa only [norm_zero] using hp
  let e : ℤ → ℂ := fun q =>
    (if ((2 * K : ℕ) : ℤ) ∣ q - n then a q else 0) - (if q = n then a q else 0)
  have he (q : ℤ) : ‖e q‖ ≤ tail q := by
    dsimp only [e, tail]
    by_cases hlo : q.natAbs < K
    · rw [if_neg (by omega : ¬ K ≤ q.natAbs)]
      by_cases hd : ((2 * K : ℕ) : ℤ) ∣ q - n
      · have hqn := low_alias_unique K n hK hn q hlo hd
        subst q
        simp only [sub_self, dvd_zero, if_true, norm_zero, le_refl]
      · have hqn : q ≠ (n : ℤ) := by intro h; subst q; simp at hd
        rw [if_neg hd, if_neg hqn, sub_self, norm_zero]
    · rw [if_pos (by omega : K ≤ q.natAbs)]
      by_cases hqn : q = (n : ℤ)
      · subst q
        simpa only [sub_self, dvd_zero, if_true, norm_zero] using (show 0 ≤ C / r ^ (n : ℤ).natAbs by positivity)
      · rw [if_neg hqn]
        split_ifs
        · simpa only [sub_zero] using hc q
        · simpa only [sub_zero, norm_zero] using (show 0 ≤ C / r ^ q.natAbs by positivity)
  have hes : Summable e := ht.of_norm_bounded he
  have hleft : Summable (fun q : ℤ => if ((2 * K : ℕ) : ℤ) ∣ q - n then a q else 0) := by
    apply ha.norm.of_norm_bounded
    intro q
    split_ifs <;> simp
  have hright : Summable (fun q : ℤ => if q = (n : ℤ) then a q else 0) := by
    apply ha.norm.of_norm_bounded
    intro q
    split_ifs <;> simp
  have hdiff : (∑' q : ℤ, if ((2 * K : ℕ) : ℤ) ∣ q - n then a q else 0) - a n = ∑' q : ℤ, e q := by
    calc
      _ = (∑' q : ℤ, if ((2 * K : ℕ) : ℤ) ∣ q - n then a q else 0) -
          (∑' q : ℤ, if q = (n : ℤ) then a q else 0) := by simp only [tsum_ite_eq]
      _ = _ := (hleft.tsum_sub hright).symm
  rw [hdiff]
  calc
    _ ≤ ∑' q : ℤ, ‖e q‖ := norm_tsum_le_tsum_norm hes.norm
    _ ≤ ∑' q : ℤ, tail q := hes.norm.tsum_le_tsum he ht
    _ = 2 * C * r / (r - 1) / r ^ K := geometric_int_tail C r hC hr K hK
    _ ≤ 4 * C / ((r - 1) * r ^ K) := by
      rw [div_div]
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < (r - 1) * r ^ K)).mpr
      nlinarith

private theorem sample_dft_perturbation (N : ℕ) (hN : 0 < N) (ω : ℂ) (hω : ‖ω‖ = 1)
    (x y : Fin N → ℂ) (E : ℝ) (he : ∀ j : Fin N, ‖x j - y j‖ ≤ E) (n : ℕ) :
    ‖(N : ℂ)⁻¹ * (∑ j : Fin N, x j * ω ^ (-(n * j.val : ℤ))) -
      (N : ℂ)⁻¹ * (∑ j : Fin N, y j * ω ^ (-(n * j.val : ℤ)))‖ ≤ E := by
  have hid : (N : ℂ)⁻¹ * (∑ j : Fin N, x j * ω ^ (-(n * j.val : ℤ))) -
      (N : ℂ)⁻¹ * (∑ j : Fin N, y j * ω ^ (-(n * j.val : ℤ))) =
      (N : ℂ)⁻¹ * ∑ j : Fin N, (x j - y j) * ω ^ (-(n * j.val : ℤ)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (sub_mul _ _ _).symm
  rw [hid, norm_mul, norm_inv, Complex.norm_natCast]
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs : (∑ j : Fin N, ‖x j - y j‖) ≤ (N : ℝ) * E := by
    calc
      _ ≤ ∑ _j : Fin N, E := Finset.sum_le_sum (fun j _ => he j)
      _ = _ := by simp
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x j - y j‖ := by
      apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp.le)
      simpa only [norm_mul, norm_zpow, hω, one_zpow, mul_one] using
        norm_sum_le (Finset.univ : Finset (Fin N)) (fun j => (x j - y j) * ω ^ (-(n * j.val : ℤ)))
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * E) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hp.le)
    _ = E := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

private theorem ratio_grid_alias (d k : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ) (R : Polynomial ℂ)
    (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ)
    (hspec : strictRatioOuterSpec p R) (n : ℕ) :
    ((2 ^ k : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 ^ k),
      strictRatioFFTFunction p R (strictRatioFFTOmega k ^ j.val) * strictRatioFFTOmega k ^ (-(n * j.val : ℤ)) =
      ∑' q : ℤ, if ((2 ^ k : ℕ) : ℤ) ∣ q - n then strictRatioFFTFourier p R q else 0 := by
  let N := 2 ^ k
  let ω := strictRatioFFTOmega k
  have hN : 0 < N := by positivity
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp only [ω, strictRatioFFTOmega, N]
    congr 1
    push_cast
    ring
  have hw : ‖ω‖ = 1 := hω.norm'_eq_one hN.ne'
  have hb := strict_ratio_annulus_certificate d p δ R hd hδ hδ1 hP hspec
  have hgrid (j : Fin N) :
      (AddCircle.toCircle ((2 * Real.pi * j.val / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) : ℂ) = ω ^ j.val := by
    rw [← fourier_one, fourier_coe_apply]
    dsimp only [ω, strictRatioFFTOmega, N]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hmode (j : Fin N) (q : ℤ) :
      fourier q ((2 * Real.pi * j.val / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = ω ^ (q * j.val) := by
    rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, hgrid,
      ← zpow_natCast ω j.val, ← zpow_mul]
    congr 1
    ring
  apply canonicalComplement_sample_alias N (n : ℤ) ω hN hω hw _ hb.2.2.2.1.of_norm
  intro j
  have hs := hb.2.2.2.2 ((2 * Real.pi * j.val / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi))
  simp_rw [hmode, hgrid] at hs
  exact hs

/-- R85/G490: actual ratio FFT coefficients include all signed alias modes. -/
theorem strict_ratio_fft_accuracy_certificate :
    ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (δ τ : ℝ) (R : Polynomial ℂ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  strictRatioOuterSpec p R → 1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  strictRatioFFTErrorBound d (generalFloorScale p) δ k ≤ τ →
  ∀ l : Fin (d + 1),
    ‖(strictRatioFFTExecutionRun p k).coefficients (Fin.ofNat (2 ^ k) l.val) -
      strictRatioFFTFourier p R (l.val : ℤ)‖ ≤ 3 * strictRatioFFTNormBound p δ * τ := by
  intro d k p δ τ R hd hδ hδ1 hP hspec hk hfit hτ hτhalf hbudget l
  let N := 2 ^ k
  let K := 2 ^ k / 2
  let r := gramCauchyAnnulusRadius d δ
  let C := strictRatioFFTNormBound p δ
  let B := strictGramFFTLogBound p δ
  let ω := strictRatioFFTOmega k
  let a := strictRatioFFTFourier p R
  let exactSamples : Fin N → ℂ := fun j => strictRatioFFTFunction p R (ω ^ j.val)
  let actualSamples := (strictRatioFFTExecutionRun p k).ratioValues
  let m := Fin.ofNat N l.val
  have hN : 0 < N := by positivity
  have hl : m.val = l.val := by
    change l.val % N = l.val
    apply Nat.mod_eq_of_lt
    dsimp only [N]
    omega
  have hK : 0 < K := by dsimp only [K]; omega
  have hNK : N = 2 * K := by
    cases k with
    | zero => omega
    | succ q =>
      dsimp only [N, K]
      rw [pow_succ]
      omega
  have hlK : l.val < K := by
    have hfitN : 2 * d < N := hfit
    have hlBound := l.isLt
    omega
  have hω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hb := strict_ratio_annulus_certificate d p δ R hd hδ hδ1 hP hspec
  have hr := gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1
  have hM : 0 < generalFloorScale p := lt_of_lt_of_le
    (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hC : 0 ≤ C := by dsimp only [C, strictRatioFFTNormBound]; positivity
  have hα := strict_gram_circle_bounds d p δ hδ hδ1 hP
  have hlog : 0 ≤ Real.log (2 / (δ / generalFloorScale p)) :=
    Real.log_nonneg ((le_div_iff₀ hα.1).mpr (by linarith [hα.2.1]))
  have hB : 1 ≤ B := by
    change 1 ≤ Real.log (2 / (δ / generalFloorScale p)) + Real.pi / 2
    linarith [Real.pi_gt_three]
  let exactDFT := (N : ℂ)⁻¹ * ∑ j : Fin N, exactSamples j * ω ^ (-(l.val * j.val : ℤ))
  have halias : ‖exactDFT - a (l.val : ℤ)‖ ≤ 4 * C / ((r - 1) * r ^ K) := by
    dsimp only [exactDFT, exactSamples]
    rw [ratio_grid_alias d k p δ R hd hδ hδ1 hP hspec l.val]
    change ‖(∑' q : ℤ, if (N : ℤ) ∣ q - l.val then a q else 0) - a l.val‖ ≤ _
    rw [hNK]
    exact alias_tail_bound a hb.2.2.2.1.of_norm C r hC hr.1 hr.2.1 hb.2.2.1 K l.val hK hlK
  have hraw : 4 * B / ((r - 1) * r ^ K) ≤ τ := hbudget
  have halias' : ‖exactDFT - a (l.val : ℤ)‖ ≤ C * τ := by
    apply halias.trans
    calc
      _ ≤ C * (4 * B / ((r - 1) * r ^ K)) := by
        have hr1 : 1 < r := hr.1
        have hden : 0 < (r - 1) * r ^ K := by positivity
        calc
          _ = C * (4 / ((r - 1) * r ^ K)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((div_le_div_iff_of_pos_right hden).mpr (by linarith)) hC
      _ ≤ C * τ := mul_le_mul_of_nonneg_left hraw hC
  have hpoint := (strict_ratio_samples_certificate d k p δ τ R hd hδ hδ1 hP hspec hk hfit hτ hτhalf hbudget).1
  have hpert := sample_dft_perturbation N hN ω hω actualSamples exactSamples (2 * C * τ)
    (fun j => (hpoint j).2.2) l.val
  have hactual : (strictRatioFFTExecutionRun p k).coefficients m =
      (N : ℂ)⁻¹ * ∑ j : Fin N, actualSamples j * ω ^ (-(l.val * j.val : ℤ)) := by
    change (2 ^ k : ℂ)⁻¹ * (radixTwoFourier k actualSamples).1 m = _
    rw [radixTwoFourier_root_semantics, hl]
    dsimp only [ω, strictRatioFFTOmega, N]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hactual]
  calc
    _ = ‖((N : ℂ)⁻¹ * (∑ j : Fin N, actualSamples j * ω ^ (-(l.val * j.val : ℤ))) - exactDFT) +
        (exactDFT - a (l.val : ℤ))‖ := by congr 1; ring
    _ ≤ ‖(N : ℂ)⁻¹ * (∑ j : Fin N, actualSamples j * ω ^ (-(l.val * j.val : ℤ))) - exactDFT‖ +
        ‖exactDFT - a (l.val : ℤ)‖ := norm_add_le _ _
    _ ≤ 2 * C * τ + C * τ := add_le_add hpert halias'
    _ = 3 * C * τ := by ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
