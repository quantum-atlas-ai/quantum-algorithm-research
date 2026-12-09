import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameterData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngle
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ParameterStability
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NumericalStability
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
/-!
# Actual integer coarse-parameter rounding and protected ratios

These are value/error certificates for the same integer cosine and binary
quotient programs. They do not provide a complete arithmetic or circuit ledger.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Exact erasure of the actual binary square and signed rounding quotient. -/
theorem q1_dyadic_t_value (z : ℤ) (b d : ℕ) :
    q1DyadicTNumerator z b d =
      ((2:ℤ)^d * (3*((2:ℤ)^(2*b)-z*z))) /
        (((((2:ℤ)^(2*b)+2*(z*z)).natAbs : ℕ)) : ℤ) := by
  simp only [q1DyadicTNumerator, (gaussian_signed_mul_certificate _ _).1,
    (gaussian_charged_signed_certificate _ _).1,
    (gaussian_signed_division_correct _ _).1]

private theorem q1_dyadic_square_le (z : ℤ) (b : ℕ) (hz : z.natAbs ≤ 2^b) :
    z*z ≤ (2:ℤ)^(2*b) := by
  have h := Int.mul_le_mul_of_natAbs_le hz hz
  simpa only [Nat.cast_pow,Nat.cast_ofNat, ← pow_add,
    show b+b=2*b by omega] using h

/-- The bounded integer cosine produces a nonnegative actual rounded t. -/
theorem q1_dyadic_t_nonneg (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2^b) :
    0 ≤ q1DyadicTNumerator z b d := by
  rw [q1_dyadic_t_value]
  apply Int.ediv_nonneg
  · exact mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (q1_dyadic_square_le z b hz)))
  · positivity

private theorem q1_t_integer_den_positive (z : ℤ) (b : ℕ) :
    0 < (2:ℤ)^(2*b)+2*(z*z) := by
  have hs := mul_self_nonneg z
  positivity

/-- Actual downward integer rounding has at most one output ulp of error. -/
theorem q1_dyadic_t_error (z : ℤ) (b d : ℕ) (_hz : z.natAbs ≤ 2^b) :
    |(q1DyadicTNumerator z b d : ℝ)/(2:ℝ)^d -
      3*(1-((z:ℝ)/(2:ℝ)^b)^2)/(1+2*((z:ℝ)/(2:ℝ)^b)^2)| ≤ 1/(2:ℝ)^d := by
  -- The rounding estimate itself holds for every integer; retain the frozen domain.
  let n : ℤ := 3*((2:ℤ)^(2*b)-z*z)
  let D : ℕ := ((2:ℤ)^(2*b)+2*(z*z)).natAbs
  have hv : q1DyadicTNumerator z b d = gaussianRationalRound d ((n:ℚ)/D) := by
    rw [q1_dyadic_t_value]
    exact gaussian_unreduced_round_eq n D d
  have hD : (D:ℝ) = (2:ℝ)^(2*b)+2*((z:ℝ)*(z:ℝ)) := by
    have hi : (D:ℤ) = (2:ℤ)^(2*b)+2*(z*z) := by
      dsimp [D]
      rw [Int.natCast_natAbs,abs_of_pos (q1_t_integer_den_positive z b)]
    exact_mod_cast hi
  have hpow : (0:ℝ) < (2:ℝ)^b := by positivity
  have hden : (0:ℝ) < (2:ℝ)^(2*b)+2*((z:ℝ)*(z:ℝ)) := by
    have hs := mul_self_nonneg (z:ℝ)
    positivity
  have hunit : (0:ℝ) < 1+2*((z:ℝ)/(2:ℝ)^b)^2 := by positivity
  have hp : (2:ℝ)^(2*b)=((2:ℝ)^b)^2 := by
    rw [show 2*b=b*2 by omega,pow_mul]
  have hf : (((n:ℚ)/D):ℝ) =
      3*(1-((z:ℝ)/(2:ℝ)^b)^2)/(1+2*((z:ℝ)/(2:ℝ)^b)^2) := by
    push_cast
    rw [hD]
    dsimp only [n]
    push_cast
    rw [hp]
    field_simp [hpow.ne',hden.ne',hunit.ne']
  rw [hv,←hf]
  simpa only [Rat.cast_div, Rat.cast_natCast] using gaussian_rational_round_error d ((n:ℚ)/D)

private theorem q1_cosine_numerator_bound
    (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    (q1AngleCosineNumerator N k a p b).natAbs ≤ 2^b := by
  by_cases hk : k=0
  · subst k
    rw [q1_angle_cosine_zero]
    simp [Int.natAbs_pow]
  · rw [q1AngleCosineNumerator,if_neg hk]
    exact (gaussian_reduced_phase_error a b
      (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient).2.1

/-- Nonnegativity is derived from the actual bounded integer cosine. -/
theorem q1_angle_t_nonneg (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    0 ≤ q1AngleTNumerator N k a p b d := by
  exact q1_dyadic_t_nonneg _ _ _ (q1_cosine_numerator_bound N k a p b)

/-- Same-run t rounding plus signed cosine transport, with no input error promise. -/
theorem q1_angle_t_error (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    |(q1AngleTNumerator N k a p b d : ℝ)/(2:ℝ)^d -
      3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)| ≤
      (9/2:ℝ)*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2))+1/(2:ℝ)^d := by
  let c : ℝ := (q1AngleCosineNumerator N k a p b:ℝ)/(2:ℝ)^b
  have hr := q1_dyadic_t_error _ b d (q1_cosine_numerator_bound N k a p b)
  have ht := (q1_t_lipschitz c (q1AliasCos N k)).trans
    (mul_le_mul_of_nonneg_left (q1_angle_cosine_error N k a p b)
      (by norm_num : (0:ℝ)≤9/2))
  calc
    _ ≤ |(q1AngleTNumerator N k a p b d:ℝ)/(2:ℝ)^d-
        3*(1-c^2)/(1+2*c^2)| +
        |3*(1-c^2)/(1+2*c^2)-3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)| :=
      abs_sub_le _ _ _
    _ ≤ 1/(2:ℝ)^d + (9/2:ℝ)*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2)) :=
      add_le_add hr ht
    _ = _ := add_comm _ _

/-- The exact constant label retains exact zero t at every precision. -/
theorem q1_angle_t_zero (N : ℕ) [NeZero N] (a p b d : ℕ) :
    q1AngleTNumerator N (0 : Fin N) a p b d = 0 := by
  unfold q1AngleTNumerator
  rw [q1_angle_cosine_zero,q1_dyadic_t_value]
  rw [show 2*b=b+b by omega,pow_add]
  simp

/-- The specified guard bits make actual rounded ratios safe at all nonzero labels. -/
theorem q1_angle_coarse_ratio_precision (N : ℕ) [NeZero N] (k l : Fin N)
    (hne : (k,l) ≠ (0,0)) (B : ℕ) :
    let q := 2*N.size+B+7
    let t₁ := 3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)
    let t₂ := 3*(1-(q1AliasCos N l)^2)/(1+2*(q1AliasCos N l)^2)
    let u := (q1AngleTNumerator N k q q q q : ℝ)/(2:ℝ)^q
    let v := (q1AngleTNumerator N l q q q q : ℝ)/(2:ℝ)^q
    2/(N:ℝ)^2 ≤ u+v ∧
      |t₁/(t₁+t₂)-u/(u+v)| ≤ 3/(32*(2:ℝ)^B) ∧
      |t₂/(t₁+t₂)-v/(u+v)| ≤ 3/(32*(2:ℝ)^B) := by
  dsimp only
  let q := 2*N.size+B+7
  let A : ℝ := (2:ℝ)^N.size
  let D : ℝ := (2:ℝ)^B
  let η : ℝ := 1/(8*(N:ℝ)^2*D)
  let u : ℝ := (q1AngleTNumerator N k q q q q:ℝ)/(2:ℝ)^q
  let v : ℝ := (q1AngleTNumerator N l q q q q:ℝ)/(2:ℝ)^q
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hA : 0<A := by dsimp [A]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hD₁ : 1≤D := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hNA : (N:ℝ)≤A := by
    exact (show (N:ℝ)<(2:ℝ)^N.size by exact_mod_cast Nat.lt_size_self N).le
  have hNsq : (N:ℝ)^2≤A^2 := (sq_le_sq₀ hN.le hA.le).mpr hNA
  have hq : (2:ℝ)^q = 128*A^2*D := by
    dsimp [q,A,D]
    rw [show 2*N.size+B+7=N.size+N.size+B+7 by omega]
    simp only [pow_add]
    norm_num
    ring
  have hq₂ : (2:ℝ)^(q+2)=4*((2:ℝ)^q) := by
    rw [pow_add]
    norm_num
    ring
  have heq : (9/2:ℝ)*(2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2))+1/(2:ℝ)^q =
      125/(1024*A^2*D) := by
    rw [hq₂,hq]
    field_simp [hA.ne',hD.ne']
    ring
  have hη : 0≤η := by dsimp [η]; positivity
  have herr : (9/2:ℝ)*(2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2))+1/(2:ℝ)^q ≤ η := by
    rw [heq]
    calc
      _ ≤ 125/(1024*(N:ℝ)^2*D) :=
        div_le_div_of_nonneg_left (by norm_num)
          (by positivity) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNsq (by norm_num)) hD.le)
      _ ≤ 128/(1024*(N:ℝ)^2*D) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ = η := by dsimp [η]; field_simp [hN.ne',hD.ne']; ring
  have hsmall : η≤1/(N:ℝ)^2 := by
    dsimp [η]
    apply one_div_le_one_div_of_le (by positivity : (0:ℝ)<(N:ℝ)^2)
    have hm := mul_le_mul_of_nonneg_left hD₁ (sq_nonneg (N:ℝ))
    nlinarith only [hm,sq_nonneg (N:ℝ)]
  have hu : 0≤u := div_nonneg
    (by exact_mod_cast q1_angle_t_nonneg N k q q q q) (by positivity)
  have hv : 0≤v := div_nonneg
    (by exact_mod_cast q1_angle_t_nonneg N l q q q q) (by positivity)
  have huk := (q1_angle_t_error N k q q q q).trans herr
  have hvl := (q1_angle_t_error N l q q q q).trans herr
  have hs := q1_frequency_coarse_ratio_stability N k l hne u v η hu hv hη hsmall huk hvl
  have hbound : (3/4:ℝ)*(N:ℝ)^2*η = 3/(32*(2:ℝ)^B) := by
    dsimp [η,D]
    field_simp [hN.ne']
    norm_num
  rw [hbound] at hs
  exact hs

end QuantumAlgorithmResearch.RitzQuantumAccess
