import QuantumAlgorithmResearch.DenseHistory.IntegerPhase
import QuantumAlgorithmResearch.DenseHistory.DigitalIsingTable
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-! The complete rounded phase loop is evaluated with signed integers.
The Horner denominator and the shared dyadic denominator need no intermediate
rational normalization. Rational casts occur only in semantic decoders.
Payload counters leave parameter generation, control, representation and
primitive bit time as separate costs. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def integerHornerRound (F : ℕ) (z : IntegerHornerRecord) : ℤ × ℤ :=
  (z.re * (F : ℤ) / (z.den : ℤ), z.im * (F : ℤ) / (z.den : ℤ))

def integerDyadicSquare (F : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  let aa := z.1 * z.1
  let bb := z.2 * z.2
  let ab := z.1 * z.2
  ((aa - bb) / (F : ℤ), (ab + ab) / (F : ℤ))

def integerDyadicSquares (F : ℕ) (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => z
  | n + 1 => integerDyadicSquare F (integerDyadicSquares F z n)

def integerTaylorRecord (N : ℤ) (D : ℕ) : ℕ → IntegerHornerRecord
  | 0 => ⟨0, 0, 1, 0, 0, 0, 0⟩
  | p + 1 => integerHornerTail N D 1 p

def integerPhase (θ : ℚ) (k p : ℕ) : ℤ × ℤ :=
  let F := 2 ^ p
  let D := θ.den * 2 ^ k
  integerDyadicSquares F (integerHornerRound F (integerTaylorRecord θ.num D p)) k

def integerDyadicValue (p : ℕ) (z : ℤ × ℤ) : GaussianRat :=
  ((z.1 : ℚ) / (2 : ℚ) ^ p, (z.2 : ℚ) / (2 : ℚ) ^ p)

structure IntegerDyadicRecord where
  value : ℤ × ℤ
  steps : ℕ
  multiplies : ℕ
  adds : ℕ
  subtracts : ℕ
  divides : ℕ
  deriving Repr

/-- The same initial products and Euclidean divisions, with their payload
counters. Counter manipulation is bookkeeping, not an integer bit-time model. -/
def integerHornerRoundCounted (F : ℕ) (z : IntegerHornerRecord) : IntegerDyadicRecord :=
  let a := z.re * (F : ℤ)
  let b := z.im * (F : ℤ)
  ⟨(a / (z.den : ℤ), b / (z.den : ℤ)), 0, 2, 0, 0, 2⟩

/-- The shared `ab` is formed once at each real iteration. -/
def integerDyadicSquaresCounted (F : ℕ) (z : ℤ × ℤ) : ℕ → IntegerDyadicRecord
  | 0 => ⟨z, 0, 0, 0, 0, 0⟩
  | n + 1 =>
    let t := integerDyadicSquaresCounted F z n
    let aa := t.value.1 * t.value.1
    let bb := t.value.2 * t.value.2
    let ab := t.value.1 * t.value.2
    ⟨((aa - bb) / (F : ℤ), (ab + ab) / (F : ℤ)), t.steps + 1,
      t.multiplies + 3, t.adds + 1, t.subtracts + 1, t.divides + 2⟩

theorem integer_horner_round_counted (F : ℕ) (z : IntegerHornerRecord) :
    (integerHornerRoundCounted F z).value = integerHornerRound F z ∧
      (integerHornerRoundCounted F z).multiplies = 2 ∧
      (integerHornerRoundCounted F z).divides = 2 := by
  simp [integerHornerRoundCounted, integerHornerRound]

theorem integer_dyadic_squares_counted (F : ℕ) (z : ℤ × ℤ) (n : ℕ) :
    let t := integerDyadicSquaresCounted F z n
    t.value = integerDyadicSquares F z n ∧ t.steps = n ∧
      t.multiplies = 3 * n ∧ t.adds = n ∧ t.subtracts = n ∧ t.divides = 2 * n := by
  induction n with
  | zero => simp [integerDyadicSquaresCounted, integerDyadicSquares]
  | succ n ih =>
    obtain ⟨hv, hs, hm, ha, hsub, hd⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [integerDyadicSquaresCounted, integerDyadicSquares, integerDyadicSquare, hv]
    · change (integerDyadicSquaresCounted F z n).steps + 1 = n + 1
      rw [hs]
    · change (integerDyadicSquaresCounted F z n).multiplies + 3 = 3 * (n + 1)
      rw [hm]
      omega
    · change (integerDyadicSquaresCounted F z n).adds + 1 = n + 1
      rw [ha]
    · change (integerDyadicSquaresCounted F z n).subtracts + 1 = n + 1
      rw [hsub]
    · change (integerDyadicSquaresCounted F z n).divides + 2 = 2 * (n + 1)
      rw [hd]
      omega

private theorem dyadic_floor_ratio (p : ℕ) (a : ℤ) (D : ℕ) :
    dyadicFloor p ((a : ℚ) / (D : ℚ)) =
      ((a * (2 ^ p : ℕ) / (D : ℤ) : ℤ) : ℚ) / (2 : ℚ) ^ p := by
  unfold dyadicFloor
  have heq : (a : ℚ) / (D : ℚ) * (2 : ℚ) ^ p =
      ((a * (2 ^ p : ℕ) : ℤ) : ℚ) / (D : ℚ) := by
    push_cast
    ring
  rw [heq, Rat.floor_intCast_div_natCast]

theorem integer_horner_round_eq (p : ℕ) (z : IntegerHornerRecord) :
    integerDyadicValue p (integerHornerRound (2 ^ p) z) =
      dyadicRound p (integerHornerValue z) := by
  apply Prod.ext <;>
    simp only [integerDyadicValue, integerHornerRound, dyadicRound, integerHornerValue,
      dyadic_floor_ratio]

theorem integer_dyadic_square_eq (p : ℕ) (z : ℤ × ℤ) :
    integerDyadicValue p (integerDyadicSquare (2 ^ p) z) =
      dyadicRound p (squareGaussianRat (integerDyadicValue p z)) := by
  obtain ⟨a, b⟩ := z
  have hF : (2 : ℚ) ^ p ≠ 0 := pow_ne_zero _ (by norm_num)
  have hre : ((a : ℚ) / (2 : ℚ) ^ p * ((a : ℚ) / (2 : ℚ) ^ p) -
      (b : ℚ) / (2 : ℚ) ^ p * ((b : ℚ) / (2 : ℚ) ^ p)) * (2 : ℚ) ^ p =
        ((a * a - b * b : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ) := by
    push_cast
    field_simp [hF] <;> ring
  have him : ((a : ℚ) / (2 : ℚ) ^ p * ((b : ℚ) / (2 : ℚ) ^ p) +
      (a : ℚ) / (2 : ℚ) ^ p * ((b : ℚ) / (2 : ℚ) ^ p)) * (2 : ℚ) ^ p =
        ((a * b + a * b : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ) := by
    push_cast
    field_simp [hF] <;> ring
  apply Prod.ext
  · simp only [integerDyadicValue, integerDyadicSquare, dyadicRound, squareGaussianRat,
      dyadicFloor]
    rw [hre, Rat.floor_intCast_div_natCast]
  · simp only [integerDyadicValue, integerDyadicSquare, dyadicRound, squareGaussianRat,
      dyadicFloor]
    rw [him, Rat.floor_intCast_div_natCast]

theorem integer_dyadic_squares_eq (p : ℕ) (z : IntegerHornerRecord) (n : ℕ) :
    integerDyadicValue p
        (integerDyadicSquares (2 ^ p) (integerHornerRound (2 ^ p) z) n) =
      dyadicPhaseSquares p (integerHornerValue z) n := by
  induction n with
  | zero => exact integer_horner_round_eq p z
  | succ n ih =>
    rw [integerDyadicSquares, integer_dyadic_square_eq, ih, dyadicPhaseSquares]

theorem integer_taylor_record_eq (N : ℤ) (D p : ℕ) :
    integerHornerValue (integerTaylorRecord N D p) = integerTaylor N D p := by
  cases p <;> simp [integerTaylorRecord, integerHornerValue, integerTaylor]

theorem integer_phase_prefix_eq (θ : ℚ) (k p n : ℕ) :
    integerDyadicValue p
        (integerDyadicSquares (2 ^ p)
          (integerHornerRound (2 ^ p) (integerTaylorRecord θ.num (θ.den * 2 ^ k) p)) n) =
      dyadicPhaseSquares p (rationalPhaseTaylor (θ / (2 : ℚ) ^ k) p) n := by
  rw [integer_dyadic_squares_eq, integer_taylor_record_eq,
    integer_taylor_eq θ.num (θ.den * 2 ^ k) p
      (Nat.mul_pos θ.den_pos (Nat.pow_pos (by decide)))]
  have hx : (θ.num : ℚ) / ((θ.den * 2 ^ k : ℕ) : ℚ) = θ / (2 : ℚ) ^ k := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div, Rat.num_div_den]
  rw [hx]

theorem integer_phase_eq (θ : ℚ) (k p : ℕ) :
    integerDyadicValue p (integerPhase θ k p) = rationalPhaseApprox θ k p := by
  exact integer_phase_prefix_eq θ k p k

theorem integer_phase_automatic_error (θ : ℚ) (r : ℕ) :
    ‖gaussianRatComplex (integerDyadicValue (phasePrecision θ r)
        (integerPhase θ (phaseScale θ) (phasePrecision θ r))) -
      Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 / (2 : ℝ) ^ r := by
  rw [integer_phase_eq]
  exact automatic_phase_error θ r

private theorem automatic_prefix_norm (θ : ℚ) (r n : ℕ) (hn : n ≤ phaseScale θ) :
    ‖gaussianRatComplex (dyadicPhaseSquares (phasePrecision θ r)
      (rationalPhaseTaylor (θ / (2 : ℚ) ^ (phaseScale θ)) (phasePrecision θ r)) n)‖ ≤ 2 := by
  let k := phaseScale θ
  let p := phasePrecision θ r
  let x : ℚ := θ / (2 : ℚ) ^ k
  let u : ℂ := Complex.exp (Complex.I * (x : ℂ))
  have hscale := phase_scale_valid θ
  have hxrat : |x| ≤ (1 : ℚ) / 2 := by
    dsimp [x]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ k)]
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ k)).mpr
    change |θ| ≤ (2 : ℚ) ^ k / 2 at hscale
    linarith
  have hx : |(x : ℝ)| ≤ (1 : ℝ) / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hxrat
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [mul_comm Complex.I, ← Complex.ofReal_ratCast]
    exact Complex.norm_exp_ofReal_mul_I (x : ℝ)
  have hfull : (4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ p = 1 / (2 : ℝ) ^ r := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (phase_precision_budget θ r)
    push_cast at h
    exact h
  have hbudget : (4 : ℝ) ^ (n + 1) / (2 : ℝ) ^ p ≤ 1 := by
    calc
      _ ≤ (4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ p :=
        div_le_div_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.add_le_add_right hn 1))
          (by positivity)
      _ = 1 / (2 : ℝ) ^ r := hfull
      _ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have he := dyadic_phase_squares_error (rationalPhaseTaylor x p) u p n hu
    (rational_phase_taylor_error x p hx) hbudget
  have hunit : ‖u ^ (2 ^ n)‖ = 1 := by rw [norm_pow, hu, one_pow]
  have ht := norm_add_le
    (gaussianRatComplex (dyadicPhaseSquares p (rationalPhaseTaylor x p) n) - u ^ (2 ^ n))
    (u ^ (2 ^ n))
  rw [sub_add_cancel, hunit] at ht
  change ‖gaussianRatComplex (dyadicPhaseSquares p (rationalPhaseTaylor x p) n)‖ ≤ 2
  linarith

private theorem integer_gaussian_re (z : GaussianRat) :
    (gaussianRatComplex z).re = (z.1 : ℝ) := by
  simp only [gaussianRatComplex, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem integer_gaussian_im (z : GaussianRat) :
    (gaussianRatComplex z).im = (z.2 : ℝ) := by
  simp only [gaussianRatComplex, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, zero_add, add_zero]

theorem integer_phase_prefix_numerator_bound (θ : ℚ) (r n : ℕ)
    (hn : n ≤ phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2 ^ p)
      (integerHornerRound (2 ^ p)
        (integerTaylorRecord θ.num (θ.den * 2 ^ (phaseScale θ)) p)) n
    z.1.natAbs ≤ 2 ^ (p + 1) ∧ z.2.natAbs ≤ 2 ^ (p + 1) := by
  let p := phasePrecision θ r
  let z := integerDyadicSquares (2 ^ p)
    (integerHornerRound (2 ^ p)
      (integerTaylorRecord θ.num (θ.den * 2 ^ (phaseScale θ)) p)) n
  have hz : ‖gaussianRatComplex (integerDyadicValue p z)‖ ≤ 2 := by
    rw [integer_phase_prefix_eq]
    exact automatic_prefix_norm θ r n hn
  have hre : |(z.1 : ℝ) / (2 : ℝ) ^ p| ≤ 2 := by
    have h := (Complex.abs_re_le_norm (gaussianRatComplex (integerDyadicValue p z))).trans hz
    rw [integer_gaussian_re] at h
    simpa only [integerDyadicValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat] using h
  have him : |(z.2 : ℝ) / (2 : ℝ) ^ p| ≤ 2 := by
    have h := (Complex.abs_im_le_norm (gaussianRatComplex (integerDyadicValue p z))).trans hz
    rw [integer_gaussian_im] at h
    simpa only [integerDyadicValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat] using h
  have hre' : |(z.1 : ℝ)| ≤ 2 * (2 : ℝ) ^ p := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)] at hre
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p)).mp hre
  have him' : |(z.2 : ℝ)| ≤ 2 * (2 : ℝ) ^ p := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)] at him
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p)).mp him
  have ha : z.1.natAbs ≤ 2 * (2 : ℕ) ^ p := by
    have h : |z.1| ≤ ((2 * (2 : ℕ) ^ p : ℕ) : ℤ) := by exact_mod_cast hre'
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using h
  have hb : z.2.natAbs ≤ 2 * (2 : ℕ) ^ p := by
    have h : |z.2| ≤ ((2 * (2 : ℕ) ^ p : ℕ) : ℤ) := by exact_mod_cast him'
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using h
  change z.1.natAbs ≤ 2 ^ (p + 1) ∧ z.2.natAbs ≤ 2 ^ (p + 1)
  simpa only [pow_succ, Nat.mul_comm] using And.intro ha hb

/-- Bounds on every raw product, sum and difference in an actual squaring
iteration, before the two Euclidean divisions take place. -/
theorem integer_phase_square_raw_bound (θ : ℚ) (r n : ℕ)
    (hn : n ≤ phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2 ^ p)
      (integerHornerRound (2 ^ p)
        (integerTaylorRecord θ.num (θ.den * 2 ^ (phaseScale θ)) p)) n
    (z.1 * z.1).natAbs ≤ 2 ^ (2 * p + 3) ∧
      (z.2 * z.2).natAbs ≤ 2 ^ (2 * p + 3) ∧
      (z.1 * z.2).natAbs ≤ 2 ^ (2 * p + 3) ∧
      (z.1 * z.1 - z.2 * z.2).natAbs ≤ 2 ^ (2 * p + 3) ∧
      (z.1 * z.2 + z.1 * z.2).natAbs ≤ 2 ^ (2 * p + 3) := by
  let p := phasePrecision θ r
  let z := integerDyadicSquares (2 ^ p)
    (integerHornerRound (2 ^ p)
      (integerTaylorRecord θ.num (θ.den * 2 ^ (phaseScale θ)) p)) n
  obtain ⟨ha, hb⟩ := integer_phase_prefix_numerator_bound θ r n hn
  have hs : (2 ^ (p + 1) : ℕ) * 2 ^ (p + 1) = 2 ^ (2 * p + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have haa : (z.1 * z.1).natAbs ≤ 2 ^ (2 * p + 2) := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul ha ha).trans_eq hs
  have hbb : (z.2 * z.2).natAbs ≤ 2 ^ (2 * p + 2) := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul hb hb).trans_eq hs
  have hab : (z.1 * z.2).natAbs ≤ 2 ^ (2 * p + 2) := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul ha hb).trans_eq hs
  have hdouble : (2 ^ (2 * p + 2) : ℕ) + 2 ^ (2 * p + 2) = 2 ^ (2 * p + 3) := by
    change (2 ^ (2 * p + 2) : ℕ) + 2 ^ (2 * p + 2) = 2 ^ ((2 * p + 2) + 1)
    rw [pow_succ 2 (2 * p + 2)]
    omega
  have hle : (2 ^ (2 * p + 2) : ℕ) ≤ 2 ^ (2 * p + 3) := by
    rw [← hdouble]
    omega
  change (z.1 * z.1).natAbs ≤ 2 ^ (2 * p + 3) ∧
    (z.2 * z.2).natAbs ≤ 2 ^ (2 * p + 3) ∧
    (z.1 * z.2).natAbs ≤ 2 ^ (2 * p + 3) ∧
    (z.1 * z.1 - z.2 * z.2).natAbs ≤ 2 ^ (2 * p + 3) ∧
    (z.1 * z.2 + z.1 * z.2).natAbs ≤ 2 ^ (2 * p + 3)
  refine ⟨haa.trans hle, hbb.trans hle, hab.trans hle, ?_, ?_⟩
  · exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add haa hbb).trans_eq hdouble)
  · exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hab hab).trans_eq hdouble)

private theorem size_of_power_bound {a l : ℕ} (h : a ≤ 2 ^ l) : a.size ≤ l + 1 := by
  simpa only [Nat.size_pow] using Nat.size_le_size h

theorem integer_phase_prefix_size_bound (θ : ℚ) (r n : ℕ)
    (hn : n ≤ phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2 ^ p)
      (integerHornerRound (2 ^ p)
        (integerTaylorRecord θ.num (θ.den * 2 ^ (phaseScale θ)) p)) n
    z.1.natAbs.size ≤ p + 2 ∧ z.2.natAbs.size ≤ p + 2 := by
  obtain ⟨ha, hb⟩ := integer_phase_prefix_numerator_bound θ r n hn
  exact ⟨size_of_power_bound ha, size_of_power_bound hb⟩

theorem integer_phase_square_size_bound (θ : ℚ) (r n : ℕ)
    (hn : n ≤ phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2 ^ p)
      (integerHornerRound (2 ^ p)
        (integerTaylorRecord θ.num (θ.den * 2 ^ (phaseScale θ)) p)) n
    (z.1 * z.1).natAbs.size ≤ 2 * p + 4 ∧
      (z.2 * z.2).natAbs.size ≤ 2 * p + 4 ∧
      (z.1 * z.2).natAbs.size ≤ 2 * p + 4 ∧
      (z.1 * z.1 - z.2 * z.2).natAbs.size ≤ 2 * p + 4 ∧
      (z.1 * z.2 + z.1 * z.2).natAbs.size ≤ 2 * p + 4 := by
  obtain ⟨haa, hbb, hab, hdiff, hadd⟩ := integer_phase_square_raw_bound θ r n hn
  exact ⟨size_of_power_bound haa, size_of_power_bound hbb, size_of_power_bound hab,
    size_of_power_bound hdiff, size_of_power_bound hadd⟩

end QuantumAlgorithmResearch.DenseHistory
