import QuantumAlgorithmResearch.NonlinearFourierBaxter.Bridge
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Grid
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Layers
import QuantumAlgorithmResearch.NonlinearFourierBaxter.WitnessLimits

/-!

Spectral-moment witnesses at fixed pointwise margin.
-/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace L19

noncomputable section

private def gridBase (h : ℕ) : ℕ := 6 + (h + 1) * (2 * h)

private def gridSlope (h : ℕ) : ℕ := 2 * (1 + (2 * h) ^ 2)

private theorem witness_grid_card (h v : ℕ) :
    8 * (4 ^ v * ((h * (4 ^ v) ^ (2 * h) + 1) ^ (2 * h) + 1)) + 1 <
      4 ^ (gridBase h + gridSlope h * v) := by
  let m := 4 ^ v
  let n := 2 * h
  let D := (h * m ^ n + 1) ^ n
  let q := gridBase h + gridSlope h * v
  change 8 * (m * (D + 1)) + 1 < 4 ^ q
  have hm : 1 ≤ m := Nat.succ_le_of_lt (by dsimp [m]; positivity)
  have hD : 1 ≤ D := Nat.succ_le_of_lt (by dsimp [D]; positivity)
  have hMD : 1 ≤ m * D := by simpa using Nat.mul_le_mul hm hD
  have hc : 8 * (m * (D + 1)) + 1 ≤ 2 ^ 5 * (m * D) := by
    have hD' : D + 1 ≤ 2 * D := by omega
    calc
      _ ≤ 8 * (m * (2 * D)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD')) _
      _ = 16 * (m * D) + 1 := by ring
      _ ≤ _ := by norm_num; omega
  have hB : h * m ^ n + 1 ≤ 2 ^ (h + 1) * m ^ n := by
    have hm' : 1 ≤ m ^ n := Nat.succ_le_of_lt (pow_pos (by omega) _)
    calc
      _ ≤ h * m ^ n + m ^ n := Nat.add_le_add_left hm' _
      _ = (h + 1) * m ^ n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hbound : D ≤ 2 ^ ((h + 1) * n) * m ^ (n * n) := by
    calc
      D ≤ (2 ^ (h + 1) * m ^ n) ^ n := Nat.pow_le_pow_left hB n
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hmpow : m = 2 ^ (2 * v) := by dsimp [m]; rw [pow_mul]; norm_num
  have hpow : 2 ^ 5 * (m * (2 ^ ((h + 1) * n) * m ^ (n * n))) =
      2 ^ (5 + (h + 1) * n + (2 * v) * (1 + n * n)) := by
    calc
      _ = (2 ^ 5 * 2 ^ ((h + 1) * n)) * (m ^ 1 * m ^ (n * n)) := by rw [pow_one]; ring
      _ = _ := by rw [← pow_add, ← pow_add, hmpow, ← pow_mul, ← pow_add]
  have hq : 5 + (h + 1) * n + (2 * v) * (1 + n * n) < 2 * q := by
    dsimp [q, n, gridBase, gridSlope]
    nlinarith
  calc
    _ ≤ 2 ^ 5 * (m * D) := hc
    _ ≤ 2 ^ 5 * (m * (2 ^ ((h + 1) * n) * m ^ (n * n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbound)
    _ = _ := hpow
    _ < 2 ^ (2 * q) := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    _ = _ := by rw [pow_mul]; norm_num

private theorem frequencies_injective (h m : ℕ) (hh : 0 < h) :
    Function.Injective (momentFrequency h m) := by
  classical
  intro i j he
  let a (k : Fin m) : ℕ := if k = i then 1 else 0
  let b (k : Fin m) : ℕ := if k = j then 1 else 0
  have ha : (∑ k, a k) ≤ h := by simpa [a] using Nat.succ_le_of_lt hh
  have hb : (∑ k, b k) ≤ h := by simpa [b] using Nat.succ_le_of_lt hh
  have hab : ∑ k, a k * momentFrequency h m k = ∑ k, b k * momentFrequency h m k := by
    simp [a, b, ite_mul, he]
  have hc := momentFrequency_distinguishes h m a b ha hb hab
  by_contra hn
  simpa [a, b, hn] using congrFun hc i

private theorem sparse_polynomial (h m : ℕ) (a : Fin m → ℂ)
    (hh : 0 < h) (ρ : ℝ) (ha : ∀ j, ‖a j‖ = ρ) :
    ∃ p : ℂ[X], p.coeff 0 = 0 ∧ (Summable fun j => ‖polynomialCoeffs p j‖) ∧
      (∑' j, ‖polynomialCoeffs p j‖) = m * ρ ∧
      circleSeries (polynomialCoeffs p) = sparseBoundary h m a := by
  classical
  let D := momentFrequency h m
  let p : ℂ[X] := ∑ j, Polynomial.monomial (D j) (a j)
  let e : Fin m ↪ ℤ := ⟨fun j => (D j : ℤ), Nat.cast_injective.comp (frequencies_injective h m hh)⟩
  let J : Finset ℤ := univ.map e
  have hcoeff (j : Fin m) : polynomialCoeffs p (e j) = a j := by
    have hne (i k : Fin m) : D i = D k ↔ i = k := (frequencies_injective h m hh).eq_iff
    change polynomialCoeffs p (D j : ℤ) = _
    simp [p, polynomialCoeffs, coeff_monomial, hne]
  have hpos (j : Fin m) : 0 < D j := by
    change 0 < ∑ u ∈ range (2 * h), (j.val + 1) ^ u * (h * m ^ (2 * h) + 1) ^ u
    have he := single_le_sum (f := fun u => (j.val + 1) ^ u * (h * m ^ (2 * h) + 1) ^ u)
      (fun _ _ => Nat.zero_le _) (show 0 ∈ range (2 * h) by simp; omega)
    exact Nat.succ_le_iff.mp (by simpa using he)
  have hp0 : p.coeff 0 = 0 := by
    change (∑ i, Polynomial.monomial (D i) (a i)).coeff 0 = 0
    rw [Polynomial.finsetSum_coeff]
    exact sum_eq_zero fun j _ => by simp [coeff_monomial, (hpos j).ne']
  have hz (j : ℤ) (hj : j ∉ J) : ‖polynomialCoeffs p j‖ = 0 := by
    by_cases hpos : 0 ≤ j
    · rw [polynomialCoeffs, ite_eq_left hpos]
      change ‖(∑ i, Polynomial.monomial (D i) (a i)).coeff j.natAbs‖ = _
      rw [Polynomial.finsetSum_coeff]
      have he (i : Fin m) : D i ≠ j.natAbs := by
        intro hi
        apply hj
        exact mem_map.mpr ⟨i, mem_univ _, by
          change (D i : ℤ) = j
          rw [hi, Int.natAbs_of_nonneg hpos]⟩
      rw [sum_eq_zero (fun i _ => by simp [coeff_monomial, he i]), norm_zero]
    · simp [polynomialCoeffs, hpos]
  have hs : Summable fun j => ‖polynomialCoeffs p j‖ := summable_of_ne_finset_zero hz
  refine ⟨p, hp0, hs, ?_, ?_⟩
  · rw [tsum_eq_sum hz, sum_map]
    simp [hcoeff, ha]
  · rw [circleSeries_polynomialCoeffs p hs]
    simp [p, D, sparseBoundary, Polynomial.toAddCircle_monomial_eq_smul_fourier]

private theorem scaled_sparse_bound (h v : ℕ) (hh : 0 < h) (M : ℝ) (hM : 0 ≤ M) :
    ∃ a : Fin (4 ^ v) → ℂ, (∀ j, ‖a j‖ = M / (4 : ℝ) ^ v) ∧
      (∀ z : Boundary, ‖sparseBoundary h (4 ^ v) a z‖ ≤
        marginEnvelope (M * (2 * ((gridBase h : ℝ) + gridSlope h) + 1)) v) := by
  let m := 4 ^ v
  let D := (h * m ^ (2 * h) + 1) ^ (2 * h)
  let q := gridBase h + gridSlope h * v
  have hm : 0 < m := by dsimp [m]; positivity
  have hq : 0 < q := by dsimp [q, gridBase]; positivity
  have hd (j : Fin m) : momentFrequency h m j ≤ D := (momentFrequency_upper h m hh j).le
  obtain ⟨e, he⟩ := exists_signs_on_circle m q D hm hq (momentFrequency h m) hd
    (witness_grid_card h v)
  let ρ := M / (4 : ℝ) ^ v
  have hρ : 0 ≤ ρ := div_nonneg hM (by positivity)
  let a (j : Fin m) := (ρ : ℂ) * polynomialSign e j
  refine ⟨a, fun j => ?_, fun z => ?_⟩
  · have hsign : ‖polynomialSign e j‖ = 1 := by
      cases h : e j <;> simp [polynomialSign, h]
    simp [a, Complex.norm_real, hM, hsign, ρ]
  · let x := (2 : ℝ) ^ v
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num) (n := v)
    have h4 : (4 : ℝ) ^ v = x ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
    have hm' : (m : ℝ) = x ^ 2 := by simpa [m] using h4
    have hroot : Real.sqrt (m : ℝ) = x := by rw [hm', Real.sqrt_sq hx.le]
    have hval : sparseBoundary h m a z =
        (ρ : ℂ) * ∑ j, polynomialSign e j * (z.toCircle : ℂ) ^ momentFrequency h m j := by
      simp only [sparseBoundary, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        mul_sum, a, mul_assoc]
      apply sum_congr rfl
      intro j hj
      simp [fourier_apply, AddCircle.toCircle_nsmul]
    rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    have hq' : (q : ℝ) ≤ ((gridBase h : ℝ) + gridSlope h) * ((v : ℝ) + 1) := by
      dsimp [q]
      push_cast
      nlinarith
    calc
      _ ≤ ρ * (2 * x * q + 1) := by
        rw [← hroot]
        exact mul_le_mul_of_nonneg_left (he (z.toCircle : ℂ) (Circle.norm_coe _)) hρ
      _ ≤ ρ * (x * (2 * q + 1)) := mul_le_mul_of_nonneg_left (by nlinarith) hρ
      _ = M / x * (2 * q + 1) := by
        rw [show ρ = M / x ^ 2 by dsimp [ρ]; rw [h4]]
        field_simp
      _ ≤ _ := by
        rw [marginEnvelope, one_div_pow, one_div]
        change M / x * (2 * q + 1) ≤ _ * x⁻¹
        rw [div_eq_mul_inv, mul_right_comm M x⁻¹]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hx.le)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hM
        nlinarith

/-- At every subcritical Wiener radius, one analytic polynomial and its
normalized outer data attain the prescribed pointwise margin and all
spectral moments up to any prescribed finite order, to arbitrary accuracy. -/
theorem spectral_moment_witness (η M ε : ℝ) (hη : η < 1)
    (hM : 0 ≤ M) (hM1 : M < 1) (hε : 0 < ε) (K : ℕ) :
    ∃ p : ℂ[X], p.coeff 0 = 0 ∧ WienerSummable Weight.unweighted (polynomialCoeffs p) ∧
      wienerNorm Weight.unweighted (polynomialCoeffs p) = M ∧
      ∃ o : WienerOuter Weight.unweighted (polynomialCoeffs p),
        (∀ z : Boundary, ‖circleSeries (convolve (polynomialCoeffs p) o.A) z‖ ≤ 1 - η) ∧
        (∑ k ∈ range (K + 1), (M ^ 2) ^ k) ≤
          wienerNorm Weight.unweighted (convolve o.A (reflect o.A)) + ε := by
  let h := 2 * K + 1
  let C := M * (2 * ((gridBase h : ℝ) + gridSlope h) + 1)
  obtain ⟨v, hv, hfinite⟩ := exists_witness_scale M C (1 - η) ε (sub_pos.mpr hη) hε K
  let m := 4 ^ v
  let ρ := M / (4 : ℝ) ^ v
  let σ := marginEnvelope C v
  have hσ : 0 ≤ σ := by dsimp [σ, marginEnvelope, C]; positivity
  have hh : 0 < h := by dsimp [h]; omega
  obtain ⟨a, ha, hab⟩ := scaled_sparse_bound h v hh M hM
  obtain ⟨p, hp0, hp, hmass, hpoly⟩ := sparse_polynomial h m a hh ρ ha
  have hp' : WienerSummable Weight.unweighted (polynomialCoeffs p) :=
    hp.congr fun j => by simp [inputMass, Weight.unweighted]
  have hmass' : wienerNorm Weight.unweighted (polynomialCoeffs p) = M := by
    unfold wienerNorm
    have he (j : ℤ) : inputMass Weight.unweighted (polynomialCoeffs p) j =
        ‖polynomialCoeffs p j‖ := by simp [inputMass, Weight.unweighted]
    simp only [he, hmass, m, Nat.cast_pow, Nat.cast_ofNat, ρ]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨o⟩ := wienerOuter_exists Weight.unweighted (polynomialCoeffs p) hp' (hmass'.trans_lt hM1)
  refine ⟨p, hp0, hp', hmass', o, ?_, ?_⟩
  · intro z
    refine (outer_off_diagonal_le_symbol _ _ hp' o z).trans ?_
    rw [hpoly]
    exact (hab z).trans hv
  · let W := convolve o.A (reflect o.A)
    have hW := (convolve_bound Weight.unweighted o.A (reflect o.A) o.summable_A
      (reflect_mass _ _ o.summable_A).1).1
    have hWnorm : Summable fun j => ‖W j‖ := hW.congr fun j => by
      simp [W, inputMass, Weight.unweighted]
    have hrec (z : Boundary) : circleSeries W z =
        ((1 + ‖sparseBoundary h m a z‖ ^ 2)⁻¹ : ℝ) := by
      rw [← hpoly]
      exact outer_spectral_reciprocal _ _ hp' o z
    have hMbound := spectral_moment_lower_of_separation
      (sparseBoundary h m a) W hWnorm hrec σ hσ hab K (spectralLayer h m)
      (spectralLayer_pairwise m K)
      (fun k hk j hj l hl => sparseFourier_lower_vanish m K a k hk j hj l hl)
    have hsum :
        (∑ k ∈ range (K + 1),
          ((m.descFactorial (2 * k) : ℝ) * ρ ^ (2 * k) -
            ((2 : ℝ) ^ v) ^ (2 * k) * σ ^ (2 * k + 2))) ≤ ∑' j, ‖W j‖ := by
      refine le_trans (sum_le_sum (fun k hk => ?_)) hMbound
      rw [sparseFourier_leading_mass m K a ρ ha k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
      apply sub_le_sub_left
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcap : ((spectralLayer h m k).card : ℝ) ≤ (m : ℝ) ^ (2 * k) :=
        by exact_mod_cast spectralLayer_card_le h m k
      refine (Real.sqrt_le_sqrt hcap).trans_eq ?_
      have hm : (m : ℝ) = ((2 : ℝ) ^ v) ^ 2 := by
        simp only [m, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
      rw [hm, ← pow_mul, Nat.mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]
    have hmassW : (∑' j, ‖W j‖) = wienerNorm Weight.unweighted W := by
      simp [wienerNorm, inputMass, Weight.unweighted]
    rw [hmassW] at hsum
    simp_rw [← pow_mul]
    exact hfinite.trans (by simpa only [add_comm ε] using add_le_add_right hsum ε)

end

end L19
