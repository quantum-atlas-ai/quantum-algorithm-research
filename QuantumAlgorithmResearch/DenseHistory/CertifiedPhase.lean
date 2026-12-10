import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.Floor
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-! Computable Gaussian-rational Taylor evaluation followed by rounded squaring.
All generated data use rational arithmetic and integer floor. Complex exponentials
occur only in the correctness statements. Bit-cost bounds are separate. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def dyadicFloor (p : ℕ) (x : ℚ) : ℚ :=
  (⌊x * (2 : ℚ) ^ p⌋ : ℚ) / (2 : ℚ) ^ p

def dyadicRound (p : ℕ) (z : GaussianRat) : GaussianRat :=
  (dyadicFloor p z.1, dyadicFloor p z.2)

def rationalPhasePower (x : ℚ) : ℕ → GaussianRat
  | 0 => (1, 0)
  | n + 1 =>
    let z := rationalPhasePower x n
    (-z.2 * x, z.1 * x)

def rationalPhaseTaylor (x : ℚ) (N : ℕ) : GaussianRat :=
  (∑ m ∈ Finset.range N, (rationalPhasePower x m).1 / (m.factorial : ℚ),
   ∑ m ∈ Finset.range N, (rationalPhasePower x m).2 / (m.factorial : ℚ))

def dyadicPhaseSquares (p : ℕ) (z : GaussianRat) : ℕ → GaussianRat
  | 0 => dyadicRound p z
  | n + 1 => dyadicRound p (squareGaussianRat (dyadicPhaseSquares p z n))

def rationalPhaseApprox (θ : ℚ) (k p : ℕ) : GaussianRat :=
  dyadicPhaseSquares p (rationalPhaseTaylor (θ / (2 : ℚ) ^ k) p) k

theorem dyadicFloor_error_rat (p : ℕ) (x : ℚ) :
    |dyadicFloor p x - x| ≤ 1 / (2 : ℚ) ^ p := by
  have hD : (0 : ℚ) < 2 ^ p := by positivity
  have hlo := Int.floor_le (x * (2 : ℚ) ^ p)
  have hhi := Int.lt_floor_add_one (x * (2 : ℚ) ^ p)
  have hnonneg : 0 ≤ x - dyadicFloor p x := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hD).mpr hlo
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  apply (le_div_iff₀ hD).mpr
  have heq : (x - dyadicFloor p x) * (2 : ℚ) ^ p =
      x * (2 : ℚ) ^ p - (⌊x * (2 : ℚ) ^ p⌋ : ℚ) := by
    simp only [dyadicFloor]
    field_simp
  rw [heq]
  linarith

theorem dyadicFloor_error (p : ℕ) (x : ℚ) :
    |(dyadicFloor p x : ℝ) - (x : ℝ)| ≤ 1 / (2 : ℝ) ^ p := by
  have hc := (Rat.cast_le (K := ℝ)).mpr (dyadicFloor_error_rat p x)
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one] using hc

theorem dyadicRound_error (p : ℕ) (z : GaussianRat) :
    ‖gaussianRatComplex (dyadicRound p z) - gaussianRatComplex z‖ ≤
      2 / (2 : ℝ) ^ p := by
  have hre : |(gaussianRatComplex (dyadicRound p z) - gaussianRatComplex z).re| ≤
      1 / (2 : ℝ) ^ p := by
    simpa [gaussianRatComplex, dyadicRound] using dyadicFloor_error p z.1
  have him : |(gaussianRatComplex (dyadicRound p z) - gaussianRatComplex z).im| ≤
      1 / (2 : ℝ) ^ p := by
    simpa [gaussianRatComplex, dyadicRound] using dyadicFloor_error p z.2
  calc
    ‖gaussianRatComplex (dyadicRound p z) - gaussianRatComplex z‖ ≤
        |(gaussianRatComplex (dyadicRound p z) - gaussianRatComplex z).re| +
          |(gaussianRatComplex (dyadicRound p z) - gaussianRatComplex z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / (2 : ℝ) ^ p + 1 / (2 : ℝ) ^ p := add_le_add hre him
    _ = 2 / (2 : ℝ) ^ p := by ring

theorem gaussianRatComplex_rationalPhasePower (x : ℚ) (n : ℕ) :
    gaussianRatComplex (rationalPhasePower x n) = (Complex.I * (x : ℂ)) ^ n := by
  induction n with
  | zero => simp [rationalPhasePower, gaussianRatComplex]
  | succ n ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;>
      simp [rationalPhasePower, gaussianRatComplex, Complex.mul_re, Complex.mul_im] <;> ring

theorem gaussianRatComplex_rationalPhaseTaylor (x : ℚ) (N : ℕ) :
    gaussianRatComplex (rationalPhaseTaylor x N) =
      ∑ m ∈ Finset.range N, (Complex.I * (x : ℂ)) ^ m / (m.factorial : ℂ) := by
  simp only [rationalPhaseTaylor, gaussianRatComplex]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← gaussianRatComplex_rationalPhasePower]
  simp only [gaussianRatComplex, add_div]
  ring

private theorem square_phase_error (z u : ℂ) (hu : ‖u‖ = 1)
    (hsmall : ‖z-u‖ ≤ 1) : ‖z^2-u^2‖ ≤ 3*‖z-u‖ := by
  have hz : ‖z‖ ≤ 2 := by
    have ht := norm_add_le (z-u) u
    rw [sub_add_cancel, hu] at ht
    linarith
  have hsum : ‖z+u‖ ≤ 3 := by
    have ht := norm_add_le z u
    rw [hu] at ht
    linarith
  rw [show z^2-u^2 = (z-u)*(z+u) by ring, norm_mul]
  calc
    ‖z-u‖*‖z+u‖ ≤ ‖z-u‖*3 :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = 3*‖z-u‖ := mul_comm _ _

/-- A finite, actually computed rational Taylor polynomial has a certified
geometric error bound on the scaled interval. -/
theorem rational_phase_taylor_error (x : ℚ) (p : ℕ) (hx : |(x : ℝ)| ≤ 1 / 2) :
    ‖gaussianRatComplex (rationalPhaseTaylor x p) -
      Complex.exp (Complex.I * (x : ℂ))‖ ≤ 2 / (2 : ℝ) ^ p := by
  have hn : ‖Complex.I * (x : ℂ)‖ ≤ (1 : ℝ) / 2 := by
    simpa only [norm_mul, Complex.norm_I, Complex.norm_ratCast, one_mul] using hx
  have hsucc : (1 : ℝ) ≤ (p.succ : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)
  have hratio : ‖Complex.I * (x : ℂ)‖ / (p.succ : ℝ) ≤ 1 / 2 :=
    (div_le_self (norm_nonneg _) hsucc).trans hn
  have htail := Complex.exp_bound' (x := Complex.I * (x : ℂ)) (n := p) hratio
  have hfactorial : (1 : ℝ) ≤ (p.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos p)
  have hpower : ‖Complex.I * (x : ℂ)‖ ^ p ≤ ((1 : ℝ) / 2) ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) hn p
  rw [gaussianRatComplex_rationalPhaseTaylor, norm_sub_rev]
  calc
    ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ n ∈ Finset.range p, (Complex.I * (x : ℂ)) ^ n / (n.factorial : ℂ)‖ ≤
        ‖Complex.I * (x : ℂ)‖ ^ p / (p.factorial : ℝ) * 2 := htail
    _ ≤ ‖Complex.I * (x : ℂ)‖ ^ p * 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_self (pow_nonneg (norm_nonneg _) _) hfactorial) (by norm_num)
    _ ≤ ((1 : ℝ) / 2) ^ p * 2 :=
      mul_le_mul_of_nonneg_right hpower (by norm_num)
    _ = 2 / (2 : ℝ) ^ p := by rw [div_pow, one_pow]; ring

/-- Each physical squaring step is rounded back to the fixed dyadic precision.
The budget supplies the small-error condition at every intermediate step. -/
theorem dyadic_phase_squares_error (z : GaussianRat) (u : ℂ) (p k : ℕ)
    (hu : ‖u‖ = 1)
    (hinitial : ‖gaussianRatComplex z - u‖ ≤ 2 / (2 : ℝ) ^ p)
    (hbudget : (4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ p ≤ 1) :
    ‖gaussianRatComplex (dyadicPhaseSquares p z k) - u ^ (2 ^ k)‖ ≤
      (4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ p := by
  revert hbudget
  induction k with
  | zero =>
    intro hbudget
    simp only [dyadicPhaseSquares, pow_zero, pow_one, Nat.zero_add]
    calc
      ‖gaussianRatComplex (dyadicRound p z) - u‖ ≤
          ‖gaussianRatComplex (dyadicRound p z) - gaussianRatComplex z‖ +
            ‖gaussianRatComplex z - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 / (2 : ℝ) ^ p + 2 / (2 : ℝ) ^ p :=
        add_le_add (dyadicRound_error p z) hinitial
      _ = 4 / (2 : ℝ) ^ p := by ring
  | succ k ih =>
    intro hbudget
    have hD : (0 : ℝ) < 2 ^ p := by positivity
    have hprevbudget : (4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ p ≤ 1 := by
      apply le_trans _ hbudget
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_succ (k + 1))) hD.le
    have hprev := ih hprevbudget
    have hunit : ‖u ^ (2 ^ k)‖ = 1 := by rw [norm_pow, hu, one_pow]
    have hsmall : ‖gaussianRatComplex (dyadicPhaseSquares p z k) - u ^ (2 ^ k)‖ ≤ 1 :=
      hprev.trans hprevbudget
    have hsquare := square_phase_error
      (gaussianRatComplex (dyadicPhaseSquares p z k)) (u ^ (2 ^ k)) hunit hsmall
    have hfour : (4 : ℝ) ≤ 4 ^ (k + 1) := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
          (Nat.succ_le_succ (Nat.zero_le k)))
    rw [dyadicPhaseSquares, Nat.pow_succ, pow_mul]
    calc
      ‖gaussianRatComplex (dyadicRound p (squareGaussianRat (dyadicPhaseSquares p z k))) -
          (u ^ (2 ^ k)) ^ 2‖ ≤
          ‖gaussianRatComplex (dyadicRound p (squareGaussianRat (dyadicPhaseSquares p z k))) -
            gaussianRatComplex (squareGaussianRat (dyadicPhaseSquares p z k))‖ +
          ‖gaussianRatComplex (squareGaussianRat (dyadicPhaseSquares p z k)) -
            (u ^ (2 ^ k)) ^ 2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 / (2 : ℝ) ^ p +
          3 * ‖gaussianRatComplex (dyadicPhaseSquares p z k) - u ^ (2 ^ k)‖ := by
        apply add_le_add (dyadicRound_error p _) _
        rwa [gaussianRatComplex_squareGaussianRat]
      _ ≤ 2 / (2 : ℝ) ^ p + 3 * ((4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ p) :=
        add_le_add (le_refl (2 / (2 : ℝ) ^ p))
          (mul_le_mul_of_nonneg_left hprev (by norm_num : (0 : ℝ) ≤ 3))
      _ = (2 + 3 * (4 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ p := by ring
      _ ≤ (4 : ℝ) ^ (k + 1 + 1) / (2 : ℝ) ^ p := by
        have hsucc : (4 : ℝ) ^ (k + 1 + 1) = 4 ^ (k + 1) * 4 := pow_succ _ _
        rw [hsucc]
        apply div_le_div_of_nonneg_right _ hD.le
        nlinarith

/-- The generated finite Gaussian-rational value approximates the requested
physical phase. The only certificates are exact rational scale/budget checks. -/
theorem rational_phase_approx_error (θ : ℚ) (k p : ℕ) (hp : 0 < p)
    (hscale : |θ| ≤ (2 : ℚ) ^ k / 2)
    (hbudget : (4 : ℚ) ^ (k + 1) / (2 : ℚ) ^ p ≤ 1) :
    ‖gaussianRatComplex (rationalPhaseApprox θ k p) -
      Complex.exp (Complex.I * (θ : ℂ))‖ ≤ (4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ p := by
  let x : ℚ := θ / (2 : ℚ) ^ k
  let u : ℂ := Complex.exp (Complex.I * (x : ℂ))
  have hD : (0 : ℚ) < 2 ^ k := by positivity
  have hxrat : |x| ≤ (1 : ℚ) / 2 := by
    dsimp [x]
    rw [abs_div, abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    linarith
  have hx : |(x : ℝ)| ≤ (1 : ℝ) / 2 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hxrat
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hc
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [mul_comm Complex.I, ← Complex.ofReal_ratCast]
    exact Complex.norm_exp_ofReal_mul_I (x : ℝ)
  have hb : (4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ p ≤ 1 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hbudget
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hc
  have herror := dyadic_phase_squares_error (rationalPhaseTaylor x p) u p k hu
    (rational_phase_taylor_error x p hx) hb
  have hphase : u ^ (2 ^ k) = Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp [u]
    rw [← Complex.exp_nat_mul]
    apply congrArg Complex.exp
    dsimp [x]
    push_cast
    have hne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [hne] <;> ring
  rw [hphase] at herror
  exact herror

end QuantumAlgorithmResearch.DenseHistory
