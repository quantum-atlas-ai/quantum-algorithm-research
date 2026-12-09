module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTModel
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Actual normalized DFT interpolation transport

A non-strict error bound on every supplied grid sample passes unchanged to
every actual normalized FFT coefficient.  Truncation to the declared degree
then multiplies the whole-circle error by at most the number of coefficients.
The comparison polynomial is a proof object, not an input to the FFT program.
This transport does not derive its grid-error premise from an analytic profile
and does not assert finite-bit accuracy.  Zero error and zero bandwidth/grid
exponent are included.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial
open scoped BigOperators

private theorem polynomial_sample_dft_error_le
    (R : Polynomial ℂ) (N : ℕ) (hN : 0 < N) (hR : R.natDegree < N)
    (ω : ℂ) (hω : IsPrimitiveRoot ω N) (samples : Fin N → ℂ) (δ : ℝ)
    (herror : ∀ j : Fin N, ‖samples j - R.eval (ω ^ j.val)‖ ≤ δ)
    (l : Fin N) :
    ‖(N : ℂ)⁻¹ * (∑ j : Fin N, samples j * ω ^ (-(l.val * j.val : ℤ))) -
      R.coeff l.val‖ ≤ δ := by
  have hωnorm : ‖ω‖ = 1 := hω.norm'_eq_one hN.ne'
  rw [← canonicalComplement_polynomial_dft_exact R N hN hR ω hω l.val l.isLt]
  have hid :
      (N : ℂ)⁻¹ * (∑ j : Fin N, samples j * ω ^ (-(l.val * j.val : ℤ))) -
      (N : ℂ)⁻¹ * (∑ j : Fin N, R.eval (ω ^ j.val) * ω ^ (-(l.val * j.val : ℤ))) =
      (N : ℂ)⁻¹ * ∑ j : Fin N,
        (samples j - R.eval (ω ^ j.val)) * ω ^ (-(l.val * j.val : ℤ)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (sub_mul _ _ _).symm
  rw [hid, norm_mul, norm_inv, Complex.norm_natCast]
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (∑ j : Fin N, ‖samples j - R.eval (ω ^ j.val)‖) ≤ (N : ℝ) * δ := by
    calc
      _ ≤ ∑ _j : Fin N, δ := Finset.sum_le_sum (fun j _ => herror j)
      _ = (N : ℝ) * δ := by simp
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖samples j - R.eval (ω ^ j.val)‖ := by
      apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
      simpa only [norm_mul, norm_zpow, hωnorm, one_zpow, mul_one] using
        norm_sum_le (Finset.univ : Finset (Fin N))
          (fun j => (samples j - R.eval (ω ^ j.val)) * ω ^ (-(l.val * j.val : ℤ)))
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private theorem finite_truncation_circle_error
    (n : ℕ) (R : Polynomial ℂ) (a : Fin (n + 1) → ℂ) (δ : ℝ)
    (hR : R.natDegree ≤ n)
    (hcoeff : ∀ l : Fin (n + 1), ‖a l - R.coeff l.val‖ ≤ δ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(∑ l : Fin (n + 1), C (a l) * X ^ l.val).eval z - R.eval z‖ ≤
      ((n + 1 : ℕ) : ℝ) * δ := by
  have heval : (∑ l : Fin (n + 1), C (a l) * X ^ l.val).eval z =
      ∑ l : Fin (n + 1), a l * z ^ l.val := by
    simp only [Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hReval : R.eval z = ∑ l : Fin (n + 1), R.coeff l.val * z ^ l.val := by
    rw [Polynomial.eval_eq_sum_range' (show R.natDegree < n + 1 by omega)]
    exact (Fin.sum_univ_eq_sum_range (fun l : ℕ => R.coeff l * z ^ l) (n + 1)).symm
  rw [heval, hReval, ← Finset.sum_sub_distrib]
  calc
    _ = ‖∑ l : Fin (n + 1), (a l - R.coeff l.val) * z ^ l.val‖ := by
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      exact (sub_mul _ _ _).symm
    _ ≤ ∑ l : Fin (n + 1), ‖(a l - R.coeff l.val) * z ^ l.val‖ := norm_sum_le _ _
    _ = ∑ l : Fin (n + 1), ‖a l - R.coeff l.val‖ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [norm_mul, norm_pow, hz, one_pow, mul_one]
    _ ≤ ∑ _l : Fin (n + 1), δ := Finset.sum_le_sum (fun l _ => hcoeff l)
    _ = ((n + 1 : ℕ) : ℝ) * δ := by simp

/-- G30: non-strict grid error passes to all actual normalized FFT coefficients
and then to the same finite-degree polynomial on the whole circle.  The grid
premise must be derived separately for algorithm-accuracy consumers. -/
theorem actual_dft_polynomial_grid_error
    (n k : ℕ) (R : Polynomial ℂ) (samples : Fin (2 ^ k) → ℂ) (δ : ℝ)
    (_hδ : 0 ≤ δ) (hR : R.natDegree ≤ n) (hgrid : n + 1 ≤ 2 ^ k) :
    let ω := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
    (∀ j : Fin (2 ^ k), ‖samples j - R.eval (ω ^ j.val)‖ ≤ δ) →
    let q := (radixTwoNormalisedFourier k samples).1
    let Qhat : Polynomial ℂ := ∑ l : Fin (n + 1),
      C (q (Fin.ofNat (2 ^ k) l.val)) * X ^ l.val
    (∀ l : Fin (2 ^ k), ‖q l - R.coeff l.val‖ ≤ δ) ∧
    Qhat.natDegree ≤ n ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖Qhat.eval z - R.eval z‖ ≤ ((n + 1 : ℕ) : ℝ) * δ) := by
  dsimp only
  intro herror
  let N : ℕ := 2 ^ k
  let ω : ℂ := Complex.exp ((2 * Real.pi / (N : ℕ) : ℝ) * Complex.I)
  let q := (radixTwoNormalisedFourier k samples).1
  let Qhat : Polynomial ℂ := ∑ l : Fin (n + 1),
    C (q (Fin.ofNat N l.val)) * X ^ l.val
  have hN : 0 < N := by dsimp only [N]; positivity
  have hRN : R.natDegree < N := by dsimp only [N]; omega
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp only [ω]
    congr 1
    push_cast
    ring
  have hq (l : Fin N) :
      q l = (N : ℂ)⁻¹ * ∑ j : Fin N, samples j * ω ^ (-(l.val * j.val : ℤ)) := by
    change (2 ^ k : ℂ)⁻¹ * (radixTwoFourier k samples).1 l = _
    rw [radixTwoFourier_root_semantics]
    dsimp only [ω, N]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hcoeff (l : Fin N) : ‖q l - R.coeff l.val‖ ≤ δ := by
    rw [hq]
    exact polynomial_sample_dft_error_le R N hN hRN ω hω samples δ herror l
  change (∀ l : Fin N, ‖q l - R.coeff l.val‖ ≤ δ) ∧ Qhat.natDegree ≤ n ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖Qhat.eval z - R.eval z‖ ≤ ((n + 1 : ℕ) : ℝ) * δ)
  refine ⟨hcoeff, ?_, ?_⟩
  · dsimp only [Qhat]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro l _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ l.val).trans (by omega)
  · intro z hz
    have hslot (l : Fin (n + 1)) : (Fin.ofNat N l.val).val = l.val := by
      change l.val % N = l.val
      apply Nat.mod_eq_of_lt
      dsimp only [N]
      have hl := l.isLt
      omega
    have hsmall (l : Fin (n + 1)) : ‖q (Fin.ofNat N l.val) - R.coeff l.val‖ ≤ δ := by
      simpa only [hslot] using hcoeff (Fin.ofNat N l.val)
    exact finite_truncation_circle_error n R (fun l => q (Fin.ofNat N l.val)) δ hR hsmall z hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
