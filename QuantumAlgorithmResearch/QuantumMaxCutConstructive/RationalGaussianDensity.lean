import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
# Certified positive rational Gaussian density weights

The actual midpoint table used in R05 evaluates a positive Taylor polynomial
over `ℚ` and takes its reciprocal. Its error against the unnormalized Gaussian
density is proved here from the exponential series remainder. In particular,
the density error is not supplied as an input hypothesis.

The degree condition is the existing R05 condition `K + 1 ≥ 6 T²`. The result
is the same pointwise error `(1 / 2)^K`. This module does not assert a continuous
versus discrete total-variation estimate or implement the later Gram projection.
-/

set_option autoImplicit false

open scoped BigOperators

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGaussianDensity

/-- The Taylor polynomial including the constant term and the term of degree `K`. -/
noncomputable def realTaylorSum (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), t ^ k / (Nat.factorial k : ℝ)

theorem one_le_realTaylorSum (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ realTaylorSum K t := by
  calc
    1 = t ^ 0 / (Nat.factorial 0 : ℝ) := by simp
    _ ≤ realTaylorSum K t :=
      Finset.single_le_sum (f := fun k : ℕ => t ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) (by simp)

theorem realTaylorSum_le_exp (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    realTaylorSum K t ≤ Real.exp t :=
  Real.sum_le_exp_of_nonneg ht (K + 1)

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x := 1) (n := 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- A factorial lower bound obtained from a single positive exponential term.
No asymptotic Stirling estimate is needed. -/
private theorem self_pow_le_three_pow_mul_factorial (n : ℕ) :
    (n : ℝ) ^ n ≤ (3 : ℝ) ^ n * (Nat.factorial n : ℝ) := by
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have he : Real.exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
    calc
      Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
        rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (3 : ℝ) ^ n :=
        pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three n
  exact (div_le_iff₀ hf).mp
    ((Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n).trans he)

private theorem taylor_term_le_half_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hn : 6 * t ≤ (n : ℝ)) :
    t ^ n / (Nat.factorial n : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hp : (6 * t) ^ n ≤ (3 : ℝ) ^ n * (Nat.factorial n : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hn n).trans (self_pow_le_three_pow_mul_factorial n)
  have hp' : (3 : ℝ) ^ n * (2 * t) ^ n ≤
      (3 : ℝ) ^ n * (Nat.factorial n : ℝ) := by
    calc
      (3 : ℝ) ^ n * (2 * t) ^ n = (6 * t) ^ n := by
        rw [← mul_pow]
        congr 1
        ring
      _ ≤ _ := hp
  have hterm : (2 * t) ^ n ≤ (Nat.factorial n : ℝ) :=
    (mul_le_mul_iff_right₀ (show (0 : ℝ) < 3 ^ n by positivity)).mp hp'
  apply (div_le_iff₀ hf).mpr
  calc
    t ^ n = (1 / 2 : ℝ) ^ n * (2 * t) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)

/-- The exponential tail for the same finite polynomial as the rational table.
The auxiliary condition is weaker than the stated R05 degree condition. -/
theorem exponential_tail_bound (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hK : 6 * t ≤ ((K + 1 : ℕ) : ℝ)) :
    0 ≤ Real.exp t - realTaylorSum K t ∧
      Real.exp t - realTaylorSum K t ≤ (1 / 2 : ℝ) ^ K := by
  have hratio : t / ((K + 1 : ℕ).succ : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((K + 1 : ℕ).succ : ℝ))).mpr
    push_cast at hK ⊢
    linarith
  have hc := Complex.exp_bound' (x := (t : ℂ)) (n := K + 1) (by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] using hratio)
  have heq : Complex.exp (t : ℂ) -
      (∑ k ∈ Finset.range (K + 1), (t : ℂ) ^ k / (Nat.factorial k : ℂ)) =
      ((Real.exp t - realTaylorSum K t : ℝ) : ℂ) := by
    simp [realTaylorSum]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht] at hc
  refine ⟨sub_nonneg.mpr (realTaylorSum_le_exp K ht), ?_⟩
  calc
    Real.exp t - realTaylorSum K t ≤ |Real.exp t - realTaylorSum K t| := le_abs_self _
    _ ≤ t ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) * 2 := hc
    _ ≤ (1 / 2 : ℝ) ^ (K + 1) * 2 :=
      mul_le_mul_of_nonneg_right (taylor_term_le_half_pow ht (K + 1) hK) (by norm_num)
    _ = (1 / 2 : ℝ) ^ K := by rw [pow_succ]; ring

/-- The positive Taylor reciprocal has the required signed pointwise error. -/
theorem reciprocal_taylor_error (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hK : 6 * t ≤ ((K + 1 : ℕ) : ℝ)) :
    0 ≤ 1 / realTaylorSum K t - Real.exp (-t) ∧
      1 / realTaylorSum K t - Real.exp (-t) ≤ (1 / 2 : ℝ) ^ K := by
  have hs : 1 ≤ realTaylorSum K t := one_le_realTaylorSum K ht
  have hsp : 0 < realTaylorSum K t := lt_of_lt_of_le zero_lt_one hs
  have he : 1 ≤ Real.exp t := hs.trans (realTaylorSum_le_exp K ht)
  have hep : 0 < Real.exp t := Real.exp_pos t
  have htail := exponential_tail_bound K ht hK
  simp only [Real.exp_neg, ← one_div]
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hsp (realTaylorSum_le_exp K ht)), ?_⟩
  calc
    1 / realTaylorSum K t - 1 / Real.exp t =
        (Real.exp t - realTaylorSum K t) / (realTaylorSum K t * Real.exp t) := by
      field_simp [ne_of_gt hsp, ne_of_gt hep]
    _ ≤ Real.exp t - realTaylorSum K t := by
      apply div_le_self htail.1
      exact one_le_mul_of_one_le_of_one_le hs he
    _ ≤ (1 / 2 : ℝ) ^ K := htail.2

/-- R05's unchanged `K+1 >= 6*T^2` rule implies the density error bound. -/
theorem reciprocal_taylor_error_r05 (K : ℕ) {T t : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T ^ 2 / 2)
    (hK : 6 * T ^ 2 ≤ ((K + 1 : ℕ) : ℝ)) :
    0 ≤ 1 / realTaylorSum K t - Real.exp (-t) ∧
      1 / realTaylorSum K t - Real.exp (-t) ≤ (1 / 2 : ℝ) ^ K := by
  apply reciprocal_taylor_error K ht
  nlinarith [sq_nonneg T]

/-- Exact rational arithmetic performed by the table constructor. -/
def rationalTaylorSum (K : ℕ) (t : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (K + 1), t ^ k / (Nat.factorial k : ℚ)

@[simp] theorem rationalTaylorSum_cast (K : ℕ) (t : ℚ) :
    (rationalTaylorSum K t : ℝ) = realTaylorSum K (t : ℝ) := by
  simp [rationalTaylorSum, realTaylorSum]

theorem one_le_rationalTaylorSum (K : ℕ) {t : ℚ} (ht : 0 ≤ t) :
    1 ≤ rationalTaylorSum K t := by
  have h := one_le_realTaylorSum K (t := (t : ℝ)) (by exact_mod_cast ht)
  rw [← rationalTaylorSum_cast] at h
  exact_mod_cast h

/-- The actual uniform midpoint grid in `[-T,T]`, with no real-number oracle. -/
def midpoint (T : ℚ) (N : ℕ) (j : Fin N) : ℚ :=
  T * (2 * (j.val : ℚ) + 1 - (N : ℚ)) / (N : ℚ)

theorem midpoint_mem_Icc (T : ℚ) (hT : 0 ≤ T) {N : ℕ} (j : Fin N) :
    -T ≤ midpoint T N j ∧ midpoint T N j ≤ T := by
  have hN : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  have hj : (j.val : ℚ) + 1 ≤ (N : ℚ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hj0 : (0 : ℚ) ≤ (j.val : ℚ) := by positivity
  unfold midpoint
  constructor
  · apply (le_div_iff₀ hN).mpr
    have hp := mul_nonneg hT hj0
    nlinarith
  · apply (div_le_iff₀ hN).mpr
    have hp := mul_le_mul_of_nonneg_left (show 2 * (j.val : ℚ) + 1 ≤ 2 * (N : ℚ) by linarith) hT
    nlinarith

/-- The positive rational value `1/S_K(z_j^2/2)` that is actually normalized. -/
def tableWeight (T : ℚ) (N K : ℕ) (j : Fin N) : ℚ :=
  1 / rationalTaylorSum K ((midpoint T N j) ^ 2 / 2)

theorem tableWeight_pos (T : ℚ) (N K : ℕ) (j : Fin N) :
    0 < tableWeight T N K j := by
  apply one_div_pos.mpr
  exact lt_of_lt_of_le zero_lt_one (one_le_rationalTaylorSum K (by positivity))

@[simp] theorem tableWeight_cast (T : ℚ) (N K : ℕ) (j : Fin N) :
    (tableWeight T N K j : ℝ) =
      1 / realTaylorSum K ((midpoint T N j : ℝ) ^ 2 / 2) := by
  simp [tableWeight]

/-- The actual rational midpoint weight satisfies the R05 Gaussian density bound. -/
theorem tableWeight_error (T : ℚ) (hT : 0 ≤ T) (N K : ℕ)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ)) (j : Fin N) :
    0 ≤ (tableWeight T N K j : ℝ) - Real.exp (-((midpoint T N j : ℝ) ^ 2 / 2)) ∧
      (tableWeight T N K j : ℝ) - Real.exp (-((midpoint T N j : ℝ) ^ 2 / 2)) ≤
        (1 / 2 : ℝ) ^ K := by
  simp only [tableWeight_cast]
  have hm := midpoint_mem_Icc T hT j
  have hl : -(T : ℝ) ≤ (midpoint T N j : ℝ) := by exact_mod_cast hm.1
  have hu : (midpoint T N j : ℝ) ≤ (T : ℝ) := by exact_mod_cast hm.2
  apply reciprocal_taylor_error_r05 K (T := (T : ℝ)) (by positivity) _ hK
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

/-- A purely rational dyadic comparison selects the desired density precision.
The hypothesis contains no exponential or approximation-error expression. -/
theorem tableWeight_error_le (T : ℚ) (hT : 0 ≤ T) (N K : ℕ)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (δ : ℚ) (hδ : (1 / 2 : ℚ) ^ K ≤ δ) (j : Fin N) :
    |(tableWeight T N K j : ℝ) - Real.exp (-((midpoint T N j : ℝ) ^ 2 / 2))| ≤
      (δ : ℝ) := by
  have h := tableWeight_error T hT N K hK j
  rw [abs_of_nonneg h.1]
  apply h.2.trans
  have hc : (((1 / 2 : ℚ) ^ K : ℚ) : ℝ) ≤ (δ : ℝ) := Rat.cast_le.mpr hδ
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc

theorem tableWeight_total_pos (T : ℚ) (N K : ℕ) (hN : 0 < N) :
    0 < ∑ j : Fin N, tableWeight T N K j := by
  exact Finset.sum_pos (fun j _ => tableWeight_pos T N K j)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Feed these actual rational density weights to the existing cumulative-floor sampler. -/
def tableCDF (T : ℚ) (N K : ℕ) (hN : 0 < N) :
    Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N :=
  Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights (tableWeight T N K)
    (fun j => (tableWeight_pos T N K j).le) (tableWeight_total_pos T N K hN)

/-- Every actual input tape decodes without rejection for this Gaussian table. -/
theorem tableCDF_no_rejection (T : ℚ) (N K : ℕ) (hN : 0 < N)
    (b : ℕ) (bits : Qatlib.Foundations.PureStateMath.Reg b) :
    (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF T N K hN) b bits).1 ≠ none :=
  Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_no_rejection (tableCDF T N K hN) b bits

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGaussianDensity
