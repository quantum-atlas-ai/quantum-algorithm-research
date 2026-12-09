import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyProfileBounds
import Mathlib.Data.Nat.Choose.Basic
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
/-!
# Sharp binomial bounds for unconditional noisy-contact quotients

Binomial coefficient moments retain choose(D,r), rather than a falling factorial
from naive one-step norm multiplication. A polynomial resolvent identity gives
root-displacement Lipschitz control without dividing by the root difference.
The final original-input consumer locates its own selected point, uses the actual
source and fixed-count integer quotient, and derives all comparison budgets.
Complex division and iteration are proof-side interpretations, not runtime
oracles. Phase/projection Gamma, positivity, FFT and bit/heap fees remain separate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial
open scoped BigOperators

/-- Binomial column moments of the exact coefficient-SUM mass. -/
noncomputable def noisyBinomialMass (s : ℕ) (p : Polynomial ℂ) : ℝ :=
  p.sum (fun j c => (j.choose s : ℝ) * ‖c‖)

private theorem noisy_binomial_mass_range (s D : ℕ) (p : Polynomial ℂ)
    (hD : p.natDegree ≤ D) :
    noisyBinomialMass s p = ∑ j ∈ Finset.range (D + 1), (j.choose s : ℝ) * ‖p.coeff j‖ := by
  exact Polynomial.sum_over_range' p (fun _ => by simp) (D + 1) (by omega)

private theorem noisy_hockey_stick (j s : ℕ) :
    (∑ i ∈ Finset.range j, i.choose s) = j.choose (s + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      omega

private theorem noisy_lower_triangle_sum (D j s : ℕ) (hj : j ≤ D) :
    (∑ i ∈ Finset.range (D + 1), if i < j then (i.choose s : ℝ) else 0) =
      (j.choose (s + 1) : ℝ) := by
  have hsum : (∑ i ∈ Finset.range j, (i.choose s : ℝ)) =
      ∑ i ∈ Finset.range (D + 1), if i < j then (i.choose s : ℝ) else 0 := by
    calc
      _ = ∑ i ∈ Finset.range j, if i < j then (i.choose s : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
      _ = _ := by
        apply Finset.sum_subset (by intro i hi; simp only [Finset.mem_range] at *; omega)
        intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        simp [not_lt.mpr hi]
  rw [← hsum]
  exact_mod_cast noisy_hockey_stick j s

private theorem noisy_tail_window (p : Polynomial ℂ) (i D : ℕ) :
    (∑ j ∈ Finset.Icc (i + 1) D, ‖p.coeff j‖) =
      ∑ j ∈ Finset.range (D + 1), if i < j then ‖p.coeff j‖ else 0 := by
  have hsets : Finset.Icc (i + 1) D = (Finset.range (D + 1)).filter (fun j => i < j) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsets, Finset.sum_filter]

/-- A single exact monic division loses one binomial-moment index, not a
factor D. Its repeated use keeps the sharp choose(D,r) column count. -/
theorem noisy_binomial_mass_single (s : ℕ) (p : Polynomial ℂ) (σ : ℂ)
    (hσ : ‖σ‖ = 1) :
    noisyBinomialMass s (p /ₘ (X - C σ)) ≤ noisyBinomialMass (s + 1) p := by
  classical
  let D := p.natDegree
  have hq : (p /ₘ (X - C σ)).natDegree ≤ D :=
    Polynomial.natDegree_le_natDegree (Polynomial.degree_divByMonic_le _ _)
  rw [noisy_binomial_mass_range s D _ hq, noisy_binomial_mass_range (s + 1) D p (le_refl _)]
  have hcoeff (i : ℕ) : ‖(p /ₘ (X - C σ)).coeff i‖ ≤
      ∑ j ∈ Finset.range (D + 1), if i < j then ‖p.coeff j‖ else 0 := by
    rw [Polynomial.coeff_divByMonic_X_sub_C]
    apply (norm_sum_le _ _).trans_eq
    simp only [norm_mul, norm_pow, hσ, one_pow, one_mul]
    exact noisy_tail_window p i D
  calc
    _ ≤ ∑ i ∈ Finset.range (D + 1), (i.choose s : ℝ) *
        (∑ j ∈ Finset.range (D + 1), if i < j then ‖p.coeff j‖ else 0) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hcoeff i) (Nat.cast_nonneg _)
    _ = ∑ j ∈ Finset.range (D + 1),
        (∑ i ∈ Finset.range (D + 1), if i < j then (i.choose s : ℝ) else 0) * ‖p.coeff j‖ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hij : i < j <;> simp [hij]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [noisy_lower_triangle_sum D j s (by have := Finset.mem_range.mp hj; omega)]

private theorem noisy_binomial_mass_nonneg (s : ℕ) (p : Polynomial ℂ) :
    0 ≤ noisyBinomialMass s p := by
  classical
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

private theorem noisy_binomial_mass_zero (s : ℕ) : noisyBinomialMass s 0 = 0 := by
  simp [noisyBinomialMass]

private theorem noisy_binomial_mass_order_zero (p : Polynomial ℂ) :
    noisyBinomialMass 0 p = noisyCoefficientMass p := by
  simp [noisyBinomialMass, noisyCoefficientMass]

private theorem noisy_binomial_mass_add (s : ℕ) (p q : Polynomial ℂ) :
    noisyBinomialMass s (p + q) ≤ noisyBinomialMass s p + noisyBinomialMass s q := by
  classical
  let S := p.support ∪ q.support
  have heq (f : Polynomial ℂ) (hf : f.support ⊆ S) :
      noisyBinomialMass s f = ∑ i ∈ S, (i.choose s : ℝ) * ‖f.coeff i‖ :=
    Polynomial.sum_eq_of_subset (fun i c => (i.choose s : ℝ) * ‖c‖) (by simp) hf
  rw [heq (p + q) Polynomial.support_add, heq p Finset.subset_union_left,
    heq q Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Polynomial.coeff_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)

private theorem noisy_binomial_mass_C_mul (s : ℕ) (p : Polynomial ℂ) (c : ℂ) :
    noisyBinomialMass s (C c * p) = ‖c‖ * noisyBinomialMass s p := by
  classical
  let D := p.natDegree
  rw [noisy_binomial_mass_range s D _ (Polynomial.natDegree_C_mul_le _ _),
    noisy_binomial_mass_range s D p (le_refl _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_C_mul, norm_mul]
  ring

private theorem noisy_binomial_mass_cap (s D : ℕ) (p : Polynomial ℂ) (hD : p.natDegree ≤ D) :
    noisyBinomialMass s p ≤ (D.choose s : ℝ) * noisyCoefficientMass p := by
  classical
  change (∑ i ∈ p.support, (i.choose s : ℝ) * ‖p.coeff i‖) ≤
    (D.choose s : ℝ) * (∑ i ∈ p.support, ‖p.coeff i‖)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hiD : i ≤ D := (Polynomial.le_natDegree_of_mem_supp i hi).trans hD
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose s hiD) (norm_nonneg _)

open Polynomial

/-- Analysis-side interpretation of one unconditional monic quotient. -/
noncomputable def noisyComplexDivide (a : ℂ) (P : Polynomial ℂ) : Polynomial ℂ :=
  P /ₘ (X - C a)

private theorem noisy_linear_division_identity (P : Polynomial ℂ) (a : ℂ) :
    P = (X - C a) * noisyComplexDivide a P + C (P.eval a) := by
  have h := Polynomial.modByMonic_add_div P (X - C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  simpa only [noisyComplexDivide,add_comm] using h.symm

private theorem noisy_complex_divide_add (a : ℂ) (P Q : Polynomial ℂ) :
    noisyComplexDivide a (P + Q) = noisyComplexDivide a P + noisyComplexDivide a Q := by
  have hid : P + Q = (X - C a) * (noisyComplexDivide a P + noisyComplexDivide a Q) +
      C (P.eval a + Q.eval a) := by
    calc
      _ = ((X - C a) * noisyComplexDivide a P + C (P.eval a)) +
          ((X - C a) * noisyComplexDivide a Q + C (Q.eval a)) :=
        congrArg₂ (fun f g : Polynomial ℂ => f + g)
          (noisy_linear_division_identity P a) (noisy_linear_division_identity Q a)
      _ = _ := by rw [Polynomial.C_add]; ring
  exact (Polynomial.div_modByMonic_unique _ (C (P.eval a + Q.eval a)) (monic_X_sub_C a)
    ⟨by simpa only [add_comm] using hid.symm, by rw [degree_X_sub_C]; exact degree_C_lt⟩).1

private theorem noisy_complex_divide_sub (a : ℂ) (P Q : Polynomial ℂ) :
    noisyComplexDivide a (P - Q) = noisyComplexDivide a P - noisyComplexDivide a Q := by
  have hid : P - Q = (X - C a) * (noisyComplexDivide a P - noisyComplexDivide a Q) +
      C (P.eval a - Q.eval a) := by
    calc
      _ = ((X - C a) * noisyComplexDivide a P + C (P.eval a)) -
          ((X - C a) * noisyComplexDivide a Q + C (Q.eval a)) :=
        congrArg₂ (fun f g : Polynomial ℂ => f - g)
          (noisy_linear_division_identity P a) (noisy_linear_division_identity Q a)
      _ = _ := by rw [Polynomial.C_sub]; ring
  exact (Polynomial.div_modByMonic_unique _ (C (P.eval a - Q.eval a)) (monic_X_sub_C a)
    ⟨by simpa only [add_comm] using hid.symm, by rw [degree_X_sub_C]; exact degree_C_lt⟩).1

private theorem noisy_complex_divide_C_mul (a c : ℂ) (P : Polynomial ℂ) :
    noisyComplexDivide a (C c * P) = C c * noisyComplexDivide a P := by
  have hid : C c * P = (X - C a) * (C c * noisyComplexDivide a P) + C (c * P.eval a) := by
    calc
      _ = C c * ((X - C a) * noisyComplexDivide a P + C (P.eval a)) :=
        congrArg (fun f : Polynomial ℂ => C c * f) (noisy_linear_division_identity P a)
      _ = _ := by rw [Polynomial.C_mul]; ring
  exact (Polynomial.div_modByMonic_unique _ (C (c * P.eval a)) (monic_X_sub_C a)
    ⟨by simpa only [add_comm] using hid.symm, by rw [degree_X_sub_C]; exact degree_C_lt⟩).1

private theorem noisy_division_resolvent (P : Polynomial ℂ) (σ τ : ℂ) :
    noisyComplexDivide σ P - noisyComplexDivide τ P =
      C (σ - τ) * noisyComplexDivide σ (noisyComplexDivide τ P) := by
  let Q := noisyComplexDivide τ P
  let R := noisyComplexDivide σ Q
  let δ := σ - τ
  have hp : P = (X - C τ) * Q + C (P.eval τ) := noisy_linear_division_identity P τ
  have hq : Q = (X - C σ) * R + C (Q.eval σ) := noisy_linear_division_identity Q σ
  have hid : P = (X - C σ) * (Q + C δ * R) + C (P.eval τ + δ * Q.eval σ) := by
    calc
      _ = (X - C τ) * Q + C (P.eval τ) := hp
      _ = (X - C σ) * Q + C δ * Q + C (P.eval τ) := by
        simp only [δ, Polynomial.C_sub]
        ring
      _ = (X - C σ) * Q + C δ * ((X - C σ) * R + C (Q.eval σ)) + C (P.eval τ) :=
        congrArg (fun A : Polynomial ℂ => (X - C σ) * Q + C δ * A + C (P.eval τ)) hq
      _ = _ := by rw [Polynomial.C_add, Polynomial.C_mul]; ring
  have hquot : noisyComplexDivide σ P = Q + C δ * R :=
    (Polynomial.div_modByMonic_unique _ (C (P.eval τ + δ * Q.eval σ)) (monic_X_sub_C σ)
      ⟨by simpa only [add_comm] using hid.symm, by rw [degree_X_sub_C]; exact degree_C_lt⟩).1
  change noisyComplexDivide σ P - Q = C δ * R
  rw [hquot]
  ring

private theorem noisy_complex_remainder_degree
    (v e : ℂ) (R : Polynomial ℂ) (k : ℕ) (hR : R.degree < (k : WithBot ℕ)) :
    ((X - C v) * R + C e).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).2
  have hc := (Polynomial.degree_lt_iff_coeff_zero R k).1 hR
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
      have h0 : R.coeff n = 0 := hc n (by omega)
      have h1 : R.coeff (n + 1) = 0 := hc (n + 1) (by omega)
      simp [sub_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, h0, h1]

private theorem noisy_complex_iter_reconstruct (a : ℂ) :
    ∀ (r : ℕ) (P : Polynomial ℂ), ∃ R : Polynomial ℂ,
      P = (X - C a) ^ r * ((noisyComplexDivide a)^[r] P) + R ∧ R.degree < (r : WithBot ℕ) := by
  intro r
  induction r with
  | zero => intro P; exact ⟨0, by simp, by simp⟩
  | succ r ih =>
      intro P
      let Q := noisyComplexDivide a P
      obtain ⟨R, hrec, hR⟩ := ih Q
      refine ⟨(X - C a) * R + C (P.eval a), ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        calc
          P = (X - C a) * Q + C (P.eval a) := noisy_linear_division_identity P a
          _ = (X - C a) * ((X - C a) ^ r * ((noisyComplexDivide a)^[r] Q) + R) + C (P.eval a) :=
            congrArg (fun T : Polynomial ℂ => (X - C a) * T + C (P.eval a)) hrec
          _ = _ := by rw [pow_succ]; ring
      · exact noisy_complex_remainder_degree a (P.eval a) R r hR

/-- Fixed-count repeated linear quotients are division by the power, even when
all intermediate remainders are nonzero. No exact root is assumed. -/
theorem noisy_complex_iter_eq_power_quotient (a : ℂ) (r : ℕ) (P : Polynomial ℂ) :
    (noisyComplexDivide a)^[r] P = P /ₘ ((X - C a) ^ r) := by
  obtain ⟨R, hrec, hR⟩ := noisy_complex_iter_reconstruct a r P
  have hmon : ((X - C a) ^ r : Polynomial ℂ).Monic := (monic_X_sub_C a).pow r
  have hdeg : ((X - C a) ^ r : Polynomial ℂ).degree = (r : WithBot ℕ) := by
    simp [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
  have hu := Polynomial.div_modByMonic_unique ((noisyComplexDivide a)^[r] P) R hmon
    ⟨by simpa only [add_comm] using hrec.symm, by simpa only [hdeg] using hR⟩
  exact hu.1.symm

private theorem noisy_binomial_mass_iter (s r : ℕ) (P : Polynomial ℂ) (a : ℂ)
    (ha : ‖a‖ = 1) :
    noisyBinomialMass s ((noisyComplexDivide a)^[r] P) ≤ noisyBinomialMass (s + r) P := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      calc
        _ ≤ noisyBinomialMass (s + 1) ((noisyComplexDivide a)^[r] P) :=
          noisy_binomial_mass_single s _ a ha
        _ ≤ noisyBinomialMass ((s + 1) + r) P := ih (s + 1)
        _ = _ := by congr 1; omega

private theorem noisy_binomial_mass_iter_lipschitz (s r : ℕ) (P : Polynomial ℂ) (σ τ : ℂ)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    noisyBinomialMass s ((noisyComplexDivide σ)^[r] P - (noisyComplexDivide τ)^[r] P) ≤
      (r : ℝ) * ‖σ - τ‖ * noisyBinomialMass (s + r + 1) P := by
  induction r generalizing s with
  | zero => simp [noisy_binomial_mass_zero]
  | succ r ih =>
      let A := (noisyComplexDivide σ)^[r] P
      let B := (noisyComplexDivide τ)^[r] P
      have hid : noisyComplexDivide σ A - noisyComplexDivide τ B =
          noisyComplexDivide σ (A - B) +
            C (σ - τ) * noisyComplexDivide σ (noisyComplexDivide τ B) := by
        rw [noisy_complex_divide_sub, ← noisy_division_resolvent B σ τ]
        ring
      have hfirst : noisyBinomialMass (s + 1) (A - B) ≤
          (r : ℝ) * ‖σ - τ‖ * noisyBinomialMass (s + (r + 1) + 1) P := by
        have h := ih (s + 1)
        have hidx : (s + 1) + r + 1 = s + (r + 1) + 1 := by omega
        rw [hidx] at h
        exact h
      have hsecond : noisyBinomialMass (s + 1) (noisyComplexDivide τ B) ≤
          noisyBinomialMass (s + (r + 1) + 1) P := by
        have h := noisy_binomial_mass_iter (s + 1) (r + 1) P τ hτ
        rw [Function.iterate_succ_apply'] at h
        have hidx : (s + 1) + (r + 1) = s + (r + 1) + 1 := by omega
        rw [hidx] at h
        exact h
      rw [Function.iterate_succ_apply' (noisyComplexDivide σ) r P,
        Function.iterate_succ_apply' (noisyComplexDivide τ) r P]
      change noisyBinomialMass s (noisyComplexDivide σ A - noisyComplexDivide τ B) ≤ _
      rw [hid]
      calc
        _ ≤ noisyBinomialMass s (noisyComplexDivide σ (A - B)) +
            noisyBinomialMass s (C (σ - τ) * noisyComplexDivide σ (noisyComplexDivide τ B)) :=
          noisy_binomial_mass_add s _ _
        _ ≤ noisyBinomialMass (s + 1) (A - B) +
            ‖σ - τ‖ * noisyBinomialMass (s + 1) (noisyComplexDivide τ B) := by
          apply add_le_add (noisy_binomial_mass_single s _ σ hσ)
          rw [noisy_binomial_mass_C_mul]
          exact mul_le_mul_of_nonneg_left (noisy_binomial_mass_single s _ σ hσ) (norm_nonneg _)
        _ ≤ (r : ℝ) * ‖σ - τ‖ * noisyBinomialMass (s + (r + 1) + 1) P +
            ‖σ - τ‖ * noisyBinomialMass (s + (r + 1) + 1) P :=
          add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond (norm_nonneg _))
        _ = _ := by push_cast; ring

/-- Sharp binomial coefficient-SUM bound for the actual power quotient, with no
root or remainder-zero hypothesis. Counts zero and above-degree divisors too. -/
theorem noisy_power_quotient_mass (P : Polynomial ℂ) (D r : ℕ) (a : ℂ)
    (hD : P.natDegree ≤ D) (ha : ‖a‖ = 1) :
    noisyCoefficientMass (P /ₘ ((X - C a) ^ r)) ≤
      (D.choose r : ℝ) * noisyCoefficientMass P := by
  rw [← noisy_complex_iter_eq_power_quotient, ← noisy_binomial_mass_order_zero]
  exact (noisy_binomial_mass_iter 0 r P a ha).trans (by
    simpa only [Nat.zero_add, noisy_binomial_mass_order_zero] using noisy_binomial_mass_cap r D P hD)

/-- Polynomial displacement with the original binomial budget; no division by
σ−τ, no distinct-root or exact-divisibility premise, and Nat D−r is retained. -/
theorem noisy_power_quotient_lipschitz (P : Polynomial ℂ) (D r : ℕ) (σ τ : ℂ)
    (hD : P.natDegree ≤ D) (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    noisyCoefficientMass (P /ₘ ((X - C σ) ^ r) - P /ₘ ((X - C τ) ^ r)) ≤
      (((D - r) * D.choose r : ℕ) : ℝ) * ‖σ - τ‖ * noisyCoefficientMass P := by
  have hNat : r * D.choose (r + 1) ≤ (D - r) * D.choose r := by
    calc
      _ ≤ (r + 1) * D.choose (r + 1) := Nat.mul_le_mul_right _ (Nat.le_succ r)
      _ = _ := by rw [Nat.mul_comm (r + 1), Nat.choose_succ_right_eq]; exact Nat.mul_comm _ _
  have hNatR : (r : ℝ) * (D.choose (r + 1) : ℝ) ≤ (((D - r) * D.choose r : ℕ) : ℝ) := by
    exact_mod_cast hNat
  have hmass : 0 ≤ noisyCoefficientMass P := by
    rw [← noisy_binomial_mass_order_zero]
    exact noisy_binomial_mass_nonneg 0 P
  rw [← noisy_complex_iter_eq_power_quotient σ, ← noisy_complex_iter_eq_power_quotient τ,
    ← noisy_binomial_mass_order_zero]
  calc
    _ ≤ (r : ℝ) * ‖σ - τ‖ * noisyBinomialMass (r + 1) P := by
      simpa only [Nat.zero_add] using noisy_binomial_mass_iter_lipschitz 0 r P σ τ hσ hτ
    _ ≤ (r : ℝ) * ‖σ - τ‖ * ((D.choose (r + 1) : ℝ) * noisyCoefficientMass P) :=
      mul_le_mul_of_nonneg_left (noisy_binomial_mass_cap (r + 1) D P hD)
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    _ = ((r : ℝ) * (D.choose (r + 1) : ℝ)) * ‖σ - τ‖ * noisyCoefficientMass P := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNatR (norm_nonneg _)) hmass

private theorem noisy_complex_iter_sub (r : ℕ) (a : ℂ) (P Q : Polynomial ℂ) :
    (noisyComplexDivide a)^[r] (P - Q) =
      (noisyComplexDivide a)^[r] P - (noisyComplexDivide a)^[r] Q := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih, noisy_complex_divide_sub,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem noisy_power_quotient_sub (r : ℕ) (a : ℂ) (P Q : Polynomial ℂ) :
    (P - Q) /ₘ ((X - C a) ^ r) = P /ₘ ((X - C a) ^ r) - Q /ₘ ((X - C a) ^ r) := by
  rw [← noisy_complex_iter_eq_power_quotient, noisy_complex_iter_sub,
    noisy_complex_iter_eq_power_quotient, noisy_complex_iter_eq_power_quotient]

/-- Simultaneous input noise and contact displacement, with the same binomial
budget. Repeated-root division is unconditional throughout. -/
theorem noisy_power_quotient_perturbation
    (A B : Polynomial ℂ) (D r : ℕ) (σ τ : ℂ) (ε ρ : ℝ)
    (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hnoise : noisyCoefficientMass (A - B) ≤ ε) (hnear : ‖σ - τ‖ ≤ ρ) :
    noisyCoefficientMass (A /ₘ ((X - C σ) ^ r) - B /ₘ ((X - C τ) ^ r)) ≤
      (D.choose r : ℝ) * (ε + ((D - r : ℕ) : ℝ) * noisyCoefficientMass B * ρ) := by
  have hE : (A - B).natDegree ≤ D := (Polynomial.natDegree_sub_le A B).trans (max_le hA hB)
  have hmassB : 0 ≤ noisyCoefficientMass B := by
    rw [← noisy_binomial_mass_order_zero]
    exact noisy_binomial_mass_nonneg 0 B
  have hinput : noisyCoefficientMass ((A - B) /ₘ ((X - C σ) ^ r)) ≤ (D.choose r : ℝ) * ε :=
    (noisy_power_quotient_mass (A - B) D r σ hE hσ).trans
      (mul_le_mul_of_nonneg_left hnoise (Nat.cast_nonneg _))
  have hmove : noisyCoefficientMass (B /ₘ ((X - C σ) ^ r) - B /ₘ ((X - C τ) ^ r)) ≤
      (((D - r) * D.choose r : ℕ) : ℝ) * ρ * noisyCoefficientMass B :=
    (noisy_power_quotient_lipschitz B D r σ τ hB hσ hτ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg _)) hmassB)
  have hid : A /ₘ ((X - C σ) ^ r) - B /ₘ ((X - C τ) ^ r) =
      (A - B) /ₘ ((X - C σ) ^ r) + (B /ₘ ((X - C σ) ^ r) - B /ₘ ((X - C τ) ^ r)) := by
    rw [noisy_power_quotient_sub]
    ring
  rw [hid, ← noisy_binomial_mass_order_zero]
  calc
    _ ≤ noisyBinomialMass 0 ((A - B) /ₘ ((X - C σ) ^ r)) +
        noisyBinomialMass 0 (B /ₘ ((X - C σ) ^ r) - B /ₘ ((X - C τ) ^ r)) := noisy_binomial_mass_add 0 _ _
    _ ≤ (D.choose r : ℝ) * ε + (((D - r) * D.choose r : ℕ) : ℝ) * ρ * noisyCoefficientMass B := by
      simpa only [noisy_binomial_mass_order_zero] using add_le_add hinput hmove
    _ = _ := by push_cast; ring

private theorem noisy_quotient_packet_degree (a : BoundaryReinsertionPacket) (D : ℕ)
    (hlen : a.coefficients.length = D + 1) : (boundaryReinsertionPolynomial a).natDegree ≤ D := by
  rw [← noisy_packet_data_decode a]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [dataPolynomial_coeff, List.getD_eq_default _ gzero (by simp only [noisyPacketData, List.length_map]; omega), complex_gzero]

/-- Original-input consumer: location is obtained from the actual noisy locator,
not assumed as an error oracle. The ideal quotient is an analysis comparison,
while the left side is the returned integer-packet quotient even with remainders. -/
theorem noisy_profile_quotient_source_error
    (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (H : ℂ → ℝ)
    (hlen : xs.length = d + 1) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hκ : 0 < κ) (hκB : κ ≤ B) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hdegree : P.natDegree ≤ d) (hτ : ‖τ‖ = 1)
    (hdist : (∑ i : Fin (d + 1),
      ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ))
    (hdef : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖z - τ‖ ^ (2 * m) * H z = 1)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) ≤ H z ∧ H z ≤ (B : ℝ))
    (hbudget : (2 * (noisyPacketMass d xs + δ) + δ) * δ ≤ κ * ρ ^ (2 * m) / 4) :
    let U := noisyPacketMass d xs + δ
    let ν := (2 * U + δ) * δ
    let out := noisyContactProfile xs d m κ B ρ
    let σ := gaussianRatComplex out.locator.selected
    let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
    ‖σ‖ = 1 ∧ ‖σ - τ‖ < (ρ : ℝ) ∧
    noisyCoefficientMass (boundaryReinsertionPolynomial out.quotient - F /ₘ ((X - C τ) ^ (2 * m))) ≤
      ((2 * d).choose (2 * m) : ℝ) * ((ν : ℝ) + ((2 * d - 2 * m : ℕ) : ℝ) *
        (1 + (U : ℝ) ^ 2) * (ρ : ℝ)) := by
  let out := noisyContactProfile xs d m κ B ρ
  let σ := gaussianRatComplex out.locator.selected
  let A := boundaryReinsertionPolynomial out.source
  let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
  let U := noisyPacketMass d xs + δ
  let ν := (2 * U + δ) * δ
  have hloc := counted_noisy_contact_locator_polynomial_correct d m xs κ B ρ δ P τ H
    hlen hm hmd hκ hκB hρ hρ1 hδ hdegree hτ hdist hdef hH hbudget
  have hσ : ‖σ‖ = 1 := hloc.2.2.2.1
  have hnear : ‖σ - τ‖ < (ρ : ℝ) := hloc.2.2.2.2
  obtain ⟨hlocid, hrpos, hrval, hsrcpos, hsrclen, hsrcval, hqpos, hqlen, hqval,
    hjslen, hjsval, hprofpos, hproflen, hprofval, hhalflen, hhalf, hDC⟩ :=
      noisy_contact_profile_algebra d m xs κ B ρ hlen hmd
  have hA : A.natDegree ≤ 2 * d := noisy_quotient_packet_degree out.source (2 * d) hsrclen
  have hreverse : ((P.map (starRingEnd ℂ)).reflect d).natDegree ≤ d :=
    Polynomial.natDegree_reflect_le.trans (max_le (le_refl d) (Polynomial.natDegree_map_le.trans hdegree))
  have hF : F.natDegree ≤ 2 * d := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simp only [Polynomial.natDegree_X_pow]
      omega
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  have hnoise : noisyCoefficientMass (A - F) ≤ (ν : ℝ) :=
    noisy_profile_source_coefficient_noise d m xs κ B ρ δ P hlen hdegree hδ hdist
  have hmassF : noisyCoefficientMass F ≤ 1 + (U : ℝ) ^ 2 :=
    noisy_original_defect_mass d xs δ P hlen hdegree hδ hdist
  have hq : boundaryReinsertionPolynomial out.quotient = A /ₘ ((X - C σ) ^ (2 * m)) := by
    change boundaryReinsertionPolynomial out.quotient =
      boundaryReinsertionPolynomial out.source /ₘ ((X - C σ) ^ (2 * m))
    rw [hsrcval]
    exact hqval
  refine ⟨hσ, hnear, ?_⟩
  change noisyCoefficientMass (boundaryReinsertionPolynomial out.quotient - F /ₘ ((X - C τ) ^ (2 * m))) ≤ _
  rw [hq]
  apply (noisy_power_quotient_perturbation A F (2 * d) (2 * m) σ τ (ν : ℝ) (ρ : ℝ)
    hA hF hσ hτ hnoise hnear.le).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast hρ.le : (0 : ℝ) ≤ ρ)
  exact mul_le_mul_of_nonneg_left hmassF (Nat.cast_nonneg _)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
