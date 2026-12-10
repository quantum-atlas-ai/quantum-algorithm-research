import QuantumAlgorithmResearch.DenseHistory.CertifiedPhase
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-! An integer Horner program computes the existing finite phase Taylor polynomial.
The counters record its arithmetic payload: denominator multiplications, signed
numerator multiplications and subtraction. Recursive control, representation
operations and bookkeeping are separate; these counts are not bit-time claims.
The bounds below use the actual `Nat.size` of unnormalized integer data. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

structure IntegerHornerRecord where
  re : ℤ
  im : ℤ
  den : ℕ
  steps : ℕ
  natMultiplies : ℕ
  intMultiplies : ℕ
  intSubtracts : ℕ
  deriving Repr

/-- Recursion descends to the largest divisor before unwinding. The shared
subresult is evaluated once; each layer forms `d*D*den`, two signed products,
and one signed subtraction. -/
def integerHornerTail (N : ℤ) (D d : ℕ) : ℕ → IntegerHornerRecord
  | 0 => ⟨1, 0, 1, 0, 0, 0, 0⟩
  | m + 1 =>
    let z := integerHornerTail N D (d + 1) m
    let q := d * D * z.den
    ⟨(q : ℤ) - N * z.im, N * z.re, q, z.steps + 1,
      z.natMultiplies + 2, z.intMultiplies + 2, z.intSubtracts + 1⟩

def integerHornerValue (z : IntegerHornerRecord) : GaussianRat :=
  ((z.re : ℚ) / (z.den : ℚ), (z.im : ℚ) / (z.den : ℚ))

/-- The zero-term polynomial has a separate zero branch. Every positive term
count uses the same integer Horner tail with initial divisor one. -/
def integerTaylor (N : ℤ) (D : ℕ) : ℕ → GaussianRat
  | 0 => (0, 0)
  | p + 1 => integerHornerValue (integerHornerTail N D 1 p)

private theorem asc_factorial_shift (d m : ℕ) :
    d.ascFactorial (m + 1) = d * (d + 1).ascFactorial m := by
  rw [Nat.ascFactorial_succ]
  exact (Nat.succ_ascFactorial d m).symm

private theorem asc_factorial_pos (d m : ℕ) (hd : 0 < d) :
    0 < d.ascFactorial m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  exact Nat.ascFactorial_pos a m

theorem integer_horner_den (N : ℤ) (D d m : ℕ) :
    (integerHornerTail N D d m).den = D ^ m * d.ascFactorial m := by
  induction m generalizing d with
  | zero => simp [integerHornerTail]
  | succ m ih =>
    simp only [integerHornerTail]
    rw [ih, pow_succ, asc_factorial_shift]
    ring

theorem integer_horner_den_pos (N : ℤ) (D d m : ℕ) (hD : 0 < D) (hd : 0 < d) :
    0 < (integerHornerTail N D d m).den := by
  rw [integer_horner_den]
  exact Nat.mul_pos (Nat.pow_pos hD) (asc_factorial_pos d m hd)

theorem integer_horner_counts (N : ℤ) (D d m : ℕ) :
    let z := integerHornerTail N D d m
    z.steps = m ∧ z.natMultiplies = 2 * m ∧ z.intMultiplies = 2 * m ∧
      z.intSubtracts = m := by
  induction m generalizing d with
  | zero => simp [integerHornerTail]
  | succ m ih =>
    have h := ih (d + 1)
    simp only [integerHornerTail]
    change (integerHornerTail N D (d + 1) m).steps + 1 = m + 1 ∧
      (integerHornerTail N D (d + 1) m).natMultiplies + 2 = 2 * (m + 1) ∧
      (integerHornerTail N D (d + 1) m).intMultiplies + 2 = 2 * (m + 1) ∧
      (integerHornerTail N D (d + 1) m).intSubtracts + 1 = m + 1
    omega

private theorem horner_product_bound (N : ℤ) (D d Q : ℕ) (A : ℤ)
    (hd : 0 < d) (hscale : 2 * N.natAbs ≤ D) (hA : A.natAbs ≤ 2 * Q) :
    (N * A).natAbs ≤ d * D * Q := by
  rw [Int.natAbs_mul]
  have hdD : D ≤ d * D := by
    have h := Nat.mul_le_mul_right D (Nat.one_le_of_lt hd)
    simpa using h
  calc
    N.natAbs * A.natAbs ≤ N.natAbs * (2 * Q) := Nat.mul_le_mul_left _ hA
    _ = (2 * N.natAbs) * Q := by ring
    _ ≤ D * Q := Nat.mul_le_mul_right _ hscale
    _ ≤ d * D * Q := Nat.mul_le_mul_right _ hdD

theorem integer_horner_numerator_bound (N : ℤ) (D d m : ℕ)
    (hD : 0 < D) (hd : 0 < d) (hscale : 2 * N.natAbs ≤ D) :
    let z := integerHornerTail N D d m
    z.re.natAbs ≤ 2 * z.den ∧ z.im.natAbs ≤ 2 * z.den := by
  induction m generalizing d with
  | zero => simp [integerHornerTail]
  | succ m ih =>
    let z := integerHornerTail N D (d + 1) m
    let q := d * D * z.den
    have hz := ih (d + 1) (by omega)
    have hre : (N * z.re).natAbs ≤ q :=
      horner_product_bound N D d z.den z.re hd hscale hz.1
    have him : (N * z.im).natAbs ≤ q :=
      horner_product_bound N D d z.den z.im hd hscale hz.2
    change ((q : ℤ) - N * z.im).natAbs ≤ 2 * q ∧ (N * z.re).natAbs ≤ 2 * q
    constructor
    · calc
        ((q : ℤ) - N * z.im).natAbs ≤ (q : ℤ).natAbs + (N * z.im).natAbs :=
          Int.natAbs_sub_le _ _
        _ ≤ 2 * q := by simp only [Int.natAbs_natCast]; omega
    · omega

private theorem horner_den_pow_bound (N : ℤ) (D d m : ℕ) (hd : 0 < d) :
    (integerHornerTail N D d m).den ≤
      2 ^ (m * (D.size + (d + m).size)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have hfact : (a + 1).ascFactorial m ≤ (a + 1 + m) ^ m := by
    exact (Nat.ascFactorial_le_pow_add a m).trans
      (Nat.pow_le_pow_left (by omega) m)
  have hbase : D * (a + 1 + m) ≤ 2 ^ (D.size + (a + 1 + m).size) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self D).le (Nat.lt_size_self (a + 1 + m)).le
  rw [integer_horner_den]
  calc
    D ^ m * (a + 1).ascFactorial m ≤ D ^ m * (a + 1 + m) ^ m :=
      Nat.mul_le_mul_left _ hfact
    _ = (D * (a + 1 + m)) ^ m := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (D.size + (a + 1 + m).size)) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ (m * (D.size + (a + 1 + m).size)) := by rw [← pow_mul, Nat.mul_comm]

theorem integer_horner_size_bound (N : ℤ) (D d m : ℕ)
    (hD : 0 < D) (hd : 0 < d) (hscale : 2 * N.natAbs ≤ D) :
    let z := integerHornerTail N D d m
    let W := (m + 1) * (D.size + (d + m).size) + 2
    z.re.natAbs.size ≤ W ∧ z.im.natAbs.size ≤ W ∧ z.den.size ≤ W := by
  let z := integerHornerTail N D d m
  let b := D.size + (d + m).size
  have hden : z.den ≤ 2 ^ (m * b) := horner_den_pow_bound N D d m hd
  have hn := integer_horner_numerator_bound N D d m hD hd hscale
  have htwo : 2 * z.den ≤ 2 ^ (m * b + 1) := by
    rw [pow_succ]
    nlinarith
  have hre : z.re.natAbs.size ≤ m * b + 2 := by
    have h := Nat.size_le_size (hn.1.trans htwo)
    simpa only [Nat.size_pow, Nat.add_assoc] using h
  have him : z.im.natAbs.size ≤ m * b + 2 := by
    have h := Nat.size_le_size (hn.2.trans htwo)
    simpa only [Nat.size_pow, Nat.add_assoc] using h
  have hdsize : z.den.size ≤ m * b + 1 := by
    have h := Nat.size_le_size hden
    simpa only [Nat.size_pow] using h
  change z.re.natAbs.size ≤ (m + 1) * b + 2 ∧
    z.im.natAbs.size ≤ (m + 1) * b + 2 ∧ z.den.size ≤ (m + 1) * b + 2
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Every recursive subcall is bounded by the initial caller's bit budget. -/
theorem integer_horner_subcall_size_bound (N : ℤ) (D d m s : ℕ)
    (hD : 0 < D) (hd : 0 < d) (hscale : 2 * N.natAbs ≤ D) (hs : s ≤ m) :
    let z := integerHornerTail N D (d + s) (m - s)
    let W := (m + 1) * (D.size + (d + m).size) + 2
    z.re.natAbs.size ≤ W ∧ z.im.natAbs.size ≤ W ∧ z.den.size ≤ W := by
  have h := integer_horner_size_bound N D (d + s) (m - s) hD (by omega) hscale
  have heq : d + s + (m - s) = d + m := by omega
  rw [heq] at h
  have hW : (m - s + 1) * (D.size + (d + m).size) + 2 ≤
      (m + 1) * (D.size + (d + m).size) + 2 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  exact ⟨h.1.trans hW, h.2.1.trans hW, h.2.2.trans hW⟩

/-- The exact intermediate denominator products and signed numerator products
are bounded before any rational normalization is performed. -/
theorem integer_horner_step_size_bound (N : ℤ) (D d m : ℕ)
    (hD : 0 < D) (hd : 0 < d) (hscale : 2 * N.natAbs ≤ D) :
    let z := integerHornerTail N D (d + 1) m
    let q := d * D * z.den
    let W := (m + 2) * (D.size + (d + m + 1).size) + 2
    (d * D).size ≤ W ∧ q.size ≤ W ∧ (N * z.re).natAbs.size ≤ W ∧
      (N * z.im).natAbs.size ≤ W ∧ ((q : ℤ) - N * z.im).natAbs.size ≤ W := by
  let z := integerHornerTail N D (d + 1) m
  let q := d * D * z.den
  let W := (m + 2) * (D.size + (d + m + 1).size) + 2
  have hzpos : 0 < z.den := integer_horner_den_pos N D (d + 1) m hD (by omega)
  have hz := integer_horner_numerator_bound N D (d + 1) m hD (by omega) hscale
  have hparent := integer_horner_size_bound N D d (m + 1) hD hd hscale
  have hq : q.size ≤ W := by
    simpa [z, q, W, integerHornerTail, Nat.add_assoc] using hparent.2.2
  have hr : (N * z.re).natAbs.size ≤ W := by
    simpa [z, q, W, integerHornerTail, Nat.add_assoc] using hparent.2.1
  have hdiff : ((q : ℤ) - N * z.im).natAbs.size ≤ W := by
    simpa [z, q, W, integerHornerTail, Nat.add_assoc] using hparent.1
  have hdD : d * D ≤ q := by
    change d * D ≤ d * D * z.den
    have h := Nat.mul_le_mul_left (d * D) (Nat.one_le_of_lt hzpos)
    simpa using h
  have him : (N * z.im).natAbs ≤ q :=
    horner_product_bound N D d z.den z.im hd hscale hz.2
  exact ⟨(Nat.size_le_size hdD).trans hq, hq, hr,
    (Nat.size_le_size him).trans hq, hdiff⟩

private def risingTaylor (x : ℚ) (d m : ℕ) : GaussianRat :=
  (∑ j ∈ Finset.range (m + 1), (rationalPhasePower x j).1 / (d.ascFactorial j : ℚ),
   ∑ j ∈ Finset.range (m + 1), (rationalPhasePower x j).2 / (d.ascFactorial j : ℚ))

private theorem rising_taylor_succ (x : ℚ) (d m : ℕ) (hd : 0 < d) :
    risingTaylor x d (m + 1) =
      (1 - x / (d : ℚ) * (risingTaylor x (d + 1) m).2,
        x / (d : ℚ) * (risingTaylor x (d + 1) m).1) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hre (j : ℕ) :
      (rationalPhasePower x (j + 1)).1 / (d.ascFactorial (j + 1) : ℚ) =
        -(x / (d : ℚ)) *
          ((rationalPhasePower x j).2 / ((d + 1).ascFactorial j : ℚ)) := by
    have haj : ((d + 1).ascFactorial j : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.ascFactorial_pos d j)
    rw [asc_factorial_shift]
    simp only [rationalPhasePower, Nat.cast_mul]
    field_simp [hdq, haj]
  have him (j : ℕ) :
      (rationalPhasePower x (j + 1)).2 / (d.ascFactorial (j + 1) : ℚ) =
        (x / (d : ℚ)) *
          ((rationalPhasePower x j).1 / ((d + 1).ascFactorial j : ℚ)) := by
    have haj : ((d + 1).ascFactorial j : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.ascFactorial_pos d j)
    rw [asc_factorial_shift]
    simp only [rationalPhasePower, Nat.cast_mul]
    field_simp [hdq, haj]
  apply Prod.ext
  · change (∑ j ∈ Finset.range (m + 1 + 1),
        (rationalPhasePower x j).1 / (d.ascFactorial j : ℚ)) =
      1 - x / (d : ℚ) * ∑ j ∈ Finset.range (m + 1),
        (rationalPhasePower x j).2 / ((d + 1).ascFactorial j : ℚ)
    rw [Finset.sum_range_succ']
    simp only [show (rationalPhasePower x 0).1 = 1 from rfl,
      Nat.ascFactorial_zero, Nat.cast_one, div_one]
    simp_rw [hre]
    rw [← Finset.mul_sum]
    ring
  · change (∑ j ∈ Finset.range (m + 1 + 1),
        (rationalPhasePower x j).2 / (d.ascFactorial j : ℚ)) =
      x / (d : ℚ) * ∑ j ∈ Finset.range (m + 1),
        (rationalPhasePower x j).1 / ((d + 1).ascFactorial j : ℚ)
    rw [Finset.sum_range_succ']
    simp only [show (rationalPhasePower x 0).2 = 0 from rfl,
      Nat.ascFactorial_zero, Nat.cast_one, div_one, add_zero]
    simp_rw [him]
    rw [← Finset.mul_sum]

private theorem integer_horner_rising_eq (N : ℤ) (D d m : ℕ) (hD : 0 < D)
    (hd : 0 < d) :
    integerHornerValue (integerHornerTail N D d m) =
      risingTaylor ((N : ℚ) / (D : ℚ)) d m := by
  induction m generalizing d with
  | zero => simp [integerHornerTail, integerHornerValue, risingTaylor, rationalPhasePower]
  | succ m ih =>
    let z := integerHornerTail N D (d + 1) m
    have hz := ih (d + 1) (by omega)
    have hzden : (z.den : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (integer_horner_den_pos N D (d + 1) m hD (by omega))
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
    rw [rising_taylor_succ _ _ _ hd, ← hz]
    apply Prod.ext
    · change ((((d * D * z.den : ℕ) : ℤ) - N * z.im : ℤ) : ℚ) / ((d * D * z.den : ℕ) : ℚ) =
        1 - ((N : ℚ) / (D : ℚ)) / (d : ℚ) * ((z.im : ℚ) / (z.den : ℚ))
      push_cast
      field_simp [hDq, hdq, hzden] <;> ring
    · change ((N * z.re : ℤ) : ℚ) / ((d * D * z.den : ℕ) : ℚ) =
        ((N : ℚ) / (D : ℚ)) / (d : ℚ) * ((z.re : ℚ) / (z.den : ℚ))
      push_cast
      field_simp [hDq, hdq, hzden] <;> ring

theorem integer_taylor_eq (N : ℤ) (D p : ℕ) (hD : 0 < D) :
    integerTaylor N D p = rationalPhaseTaylor ((N : ℚ) / (D : ℚ)) p := by
  cases p with
  | zero => simp [integerTaylor, rationalPhaseTaylor]
  | succ p =>
    rw [integerTaylor, integer_horner_rising_eq N D 1 p hD (by decide)]
    simp only [risingTaylor, rationalPhaseTaylor, Nat.one_ascFactorial]

end QuantumAlgorithmResearch.DenseHistory
