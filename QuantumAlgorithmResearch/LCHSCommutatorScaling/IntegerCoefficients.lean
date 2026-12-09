import QuantumAlgorithmResearch.LCHSCommutatorScaling.PhaseSchedule
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! # Integer implementation and widths of the generated phase data

The integer Horner and rounded-squaring program computes the same rational
phase data as the existing parameter model. Bounds include the first rounding
products and every squaring prefix, under this task's actual scale schedule.
These are data-width statements, not primitive bit-time bounds.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

private theorem generated_prefix_norm (θ : ℚ) (s h n : ℕ)
    (hscale : |θ| ≤ (2 : ℚ) ^ s / 2) (hn : n ≤ s) :
    let p := 2 * s + 2 + h
    ‖gaussianRatComplex (dyadicPhaseSquares p
      (rationalPhaseTaylor (θ / (2 : ℚ) ^ s) p) n)‖ ≤ 2 := by
  let p := 2 * s + 2 + h
  let x : ℚ := θ / (2 : ℚ) ^ s
  let u : ℂ := Complex.exp (Complex.I * (x : ℂ))
  have hxrat : |x| ≤ (1 : ℚ) / 2 := by
    dsimp [x]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ s)]
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ s)).mpr
    linarith
  have hx : |(x : ℝ)| ≤ (1 : ℝ) / 2 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hxrat
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hh
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [mul_comm Complex.I, ← Complex.ofReal_ratCast]
    exact Complex.norm_exp_ofReal_mul_I (x : ℝ)
  have hfull : (4 : ℝ) ^ (s + 1) / (2 : ℝ) ^ p = 1 / (2 : ℝ) ^ h := by
    dsimp [p]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
    field_simp
    simp only [pow_add]
  have hbudget : (4 : ℝ) ^ (n + 1) / (2 : ℝ) ^ p ≤ 1 := by
    calc
      _ ≤ (4 : ℝ) ^ (s + 1) / (2 : ℝ) ^ p :=
        div_le_div_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.add_le_add_right hn 1))
          (by positivity)
      _ = 1 / (2 : ℝ) ^ h := hfull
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

private theorem generated_gaussian_re (z : GaussianRat) :
    (gaussianRatComplex z).re = (z.1 : ℝ) := by
  simp only [gaussianRatComplex, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem generated_gaussian_im (z : GaussianRat) :
    (gaussianRatComplex z).im = (z.2 : ℝ) := by
  simp only [gaussianRatComplex, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, zero_add, add_zero]

private theorem generated_integer_prefix_bound (θ : ℚ) (s h n : ℕ)
    (hscale : |θ| ≤ (2 : ℚ) ^ s / 2) (hn : n ≤ s) :
    let p := 2 * s + 2 + h
    let z := integerDyadicSquares (2 ^ p)
      (integerHornerRound (2 ^ p) (integerTaylorRecord θ.num (θ.den * 2 ^ s) p)) n
    z.1.natAbs ≤ 2 ^ (p + 1) ∧ z.2.natAbs ≤ 2 ^ (p + 1) := by
  let p := 2 * s + 2 + h
  let z := integerDyadicSquares (2 ^ p)
    (integerHornerRound (2 ^ p) (integerTaylorRecord θ.num (θ.den * 2 ^ s) p)) n
  have hz : ‖gaussianRatComplex (integerDyadicValue p z)‖ ≤ 2 := by
    rw [integer_phase_prefix_eq]
    exact generated_prefix_norm θ s h n hscale hn
  have hre : |(z.1 : ℝ) / (2 : ℝ) ^ p| ≤ 2 := by
    have hh := (Complex.abs_re_le_norm (gaussianRatComplex (integerDyadicValue p z))).trans hz
    rw [generated_gaussian_re] at hh
    simpa only [integerDyadicValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat] using hh
  have him : |(z.2 : ℝ) / (2 : ℝ) ^ p| ≤ 2 := by
    have hh := (Complex.abs_im_le_norm (gaussianRatComplex (integerDyadicValue p z))).trans hz
    rw [generated_gaussian_im] at hh
    simpa only [integerDyadicValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat] using hh
  have hre' : |(z.1 : ℝ)| ≤ 2 * (2 : ℝ) ^ p := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)] at hre
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p)).mp hre
  have him' : |(z.2 : ℝ)| ≤ 2 * (2 : ℝ) ^ p := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)] at him
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p)).mp him
  have ha : z.1.natAbs ≤ 2 * (2 : ℕ) ^ p := by
    have hh : |z.1| ≤ ((2 * (2 : ℕ) ^ p : ℕ) : ℤ) := by exact_mod_cast hre'
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using hh
  have hb : z.2.natAbs ≤ 2 * (2 : ℕ) ^ p := by
    have hh : |z.2| ≤ ((2 * (2 : ℕ) ^ p : ℕ) : ℤ) := by exact_mod_cast him'
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using hh
  change z.1.natAbs ≤ 2 ^ (p + 1) ∧ z.2.natAbs ≤ 2 ^ (p + 1)
  simpa only [pow_succ, Nat.mul_comm] using And.intro ha hb

private theorem generated_size_of_power_bound {a l : ℕ} (h : a ≤ 2 ^ l) :
    a.size ≤ l + 1 := by
  simpa only [Nat.size_pow] using Nat.size_le_size h

private theorem generated_square_widths (p : ℕ) (z : ℤ × ℤ)
    (ha : z.1.natAbs ≤ 2 ^ (p + 1)) (hb : z.2.natAbs ≤ 2 ^ (p + 1)) :
    z.1.natAbs.size ≤ p + 2 ∧ z.2.natAbs.size ≤ p + 2 ∧
    (z.1 * z.1).natAbs.size ≤ 2 * p + 4 ∧
    (z.2 * z.2).natAbs.size ≤ 2 * p + 4 ∧
    (z.1 * z.2).natAbs.size ≤ 2 * p + 4 ∧
    (z.1 * z.1 - z.2 * z.2).natAbs.size ≤ 2 * p + 4 ∧
    (z.1 * z.2 + z.1 * z.2).natAbs.size ≤ 2 * p + 4 := by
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
  have hdiff : (z.1 * z.1 - z.2 * z.2).natAbs ≤ 2 ^ (2 * p + 3) :=
    (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add haa hbb).trans_eq hdouble)
  have hadd : (z.1 * z.2 + z.1 * z.2).natAbs ≤ 2 ^ (2 * p + 3) :=
    (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hab hab).trans_eq hdouble)
  exact ⟨generated_size_of_power_bound ha, generated_size_of_power_bound hb,
    generated_size_of_power_bound (haa.trans hle), generated_size_of_power_bound (hbb.trans hle),
    generated_size_of_power_bound (hab.trans hle), generated_size_of_power_bound hdiff,
    generated_size_of_power_bound hadd⟩

private theorem generated_horner_widths (θ : ℚ) (s p : ℕ) (hp : 0 < p)
    (hscale : |θ| ≤ (2 : ℚ) ^ s / 2) :
    let D := θ.den * 2 ^ s
    let W := (p + 1) * (D.size + (p + 1).size) + 2
    let H := integerTaylorRecord θ.num D p
    H.re.natAbs.size ≤ W ∧ H.im.natAbs.size ≤ W ∧ H.den.size ≤ W := by
  let D := θ.den * 2 ^ s
  let W := (p + 1) * (D.size + (p + 1).size) + 2
  have hden : (0 : ℚ) < θ.den := by exact_mod_cast θ.den_pos
  have habsnum : (θ.num.natAbs : ℚ) = |(θ.num : ℚ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs θ.num)
  have hrepr : |θ| = (θ.num.natAbs : ℚ) / (θ.den : ℚ) := by
    calc
      |θ| = |(θ.num : ℚ) / (θ.den : ℚ)| := congrArg abs (Rat.num_div_den θ).symm
      _ = _ := by rw [abs_div, abs_of_pos hden, ← habsnum]
  have hscaled : 2 * θ.num.natAbs ≤ D := by
    rw [hrepr] at hscale
    have hh := (div_le_iff₀ hden).mp hscale
    have hh' : (2 : ℚ) * θ.num.natAbs ≤ (θ.den : ℚ) * 2 ^ s := by linarith
    exact_mod_cast hh'
  have hD : 0 < D := Nat.mul_pos θ.den_pos (Nat.pow_pos (by decide))
  have heq : integerTaylorRecord θ.num D p = integerHornerTail θ.num D 1 (p - 1) := by
    cases p with
    | zero => omega
    | succ p => rfl
  have hh := integer_horner_size_bound θ.num D 1 (p - 1) hD (by decide) hscaled
  have hbound : (p - 1 + 1) * (D.size + (1 + (p - 1)).size) + 2 ≤ W := by
    rw [show p - 1 + 1 = p by omega, show 1 + (p - 1) = p by omega]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.le_succ p)
        (Nat.add_le_add_left (Nat.size_le_size (Nat.le_succ p)) D.size)) 2
  dsimp only
  rw [heq]
  exact ⟨hh.1.trans hbound, hh.2.1.trans hbound, hh.2.2.trans hbound⟩

private theorem generated_round_product_width (z : ℤ) (W p : ℕ)
    (hz : z.natAbs.size ≤ W) :
    (z * (2 ^ p : ℕ)).natAbs.size ≤ W + p + 1 := by
  apply generated_size_of_power_bound
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  calc
    z.natAbs * 2 ^ p ≤ 2 ^ W * 2 ^ p :=
      Nat.mul_le_mul_right _ (Nat.size_le.mp hz).le
    _ = 2 ^ (W + p) := (pow_add _ _ _).symm

/-- G28: same generated phase, bounded Taylor output and first-round products,
and bounded raw data at every scheduled squaring prefix. -/
theorem rational_integer_phase_data_widths :
  (∀ (θ : ℚ) (s h : ℕ), |θ| ≤ (2 : ℚ) ^ s / 2 →
    let p := 2 * s + 2 + h
    let D := θ.den * 2 ^ s
    let W := (p + 1) * (D.size + (p + 1).size) + 2
    let H := integerTaylorRecord θ.num D p
    let Z := fun n => integerDyadicSquares
      (2 ^ p) (integerHornerRound (2 ^ p) H) n
    integerDyadicValue p (integerPhase θ s p) = rationalPhaseApprox θ s p ∧
    H.re.natAbs.size ≤ W ∧ H.im.natAbs.size ≤ W ∧ H.den.size ≤ W ∧
    (H.re * (2 ^ p : ℕ)).natAbs.size ≤ W + p + 1 ∧
    (H.im * (2 ^ p : ℕ)).natAbs.size ≤ W + p + 1 ∧
    (∀ n : ℕ, n ≤ s →
      (Z n).1.natAbs.size ≤ p + 2 ∧ (Z n).2.natAbs.size ≤ p + 2 ∧
      ((Z n).1 * (Z n).1).natAbs.size ≤ 2 * p + 4 ∧
      ((Z n).2 * (Z n).2).natAbs.size ≤ 2 * p + 4 ∧
      ((Z n).1 * (Z n).2).natAbs.size ≤ 2 * p + 4 ∧
      ((Z n).1 * (Z n).1 - (Z n).2 * (Z n).2).natAbs.size ≤ 2 * p + 4 ∧
      ((Z n).1 * (Z n).2 + (Z n).1 * (Z n).2).natAbs.size ≤ 2 * p + 4)) ∧
  (∀ a ω t ε : ℚ,
    let θ := rationalCoefficientFrequency a ω t ε * t
    let s := rationalCoefficientPhaseScale a ω t ε
    let p := rationalCoefficientPhasePrecision a ω t ε
    integerDyadicValue p (integerPhase θ s p) = rationalGeneratedPhase a ω t ε) := by
  constructor
  · intro θ s h hscale
    let p := 2 * s + 2 + h
    let D := θ.den * 2 ^ s
    let W := (p + 1) * (D.size + (p + 1).size) + 2
    let H := integerTaylorRecord θ.num D p
    let Z := fun n => integerDyadicSquares (2 ^ p) (integerHornerRound (2 ^ p) H) n
    have hp : 0 < p := by dsimp [p]; omega
    obtain ⟨hr, hi, hd⟩ := generated_horner_widths θ s p hp hscale
    refine ⟨integer_phase_eq θ s p, hr, hi, hd,
      generated_round_product_width H.re W p hr,
      generated_round_product_width H.im W p hi, ?_⟩
    intro n hn
    obtain ⟨ha, hb⟩ := generated_integer_prefix_bound θ s h n hscale hn
    exact generated_square_widths p (Z n) ha hb
  · intro a ω t ε
    exact integer_phase_eq _ _ _

end QuantumAlgorithmResearch.LCHSCommutatorScaling
