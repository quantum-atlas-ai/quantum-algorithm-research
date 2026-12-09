module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailRecognize
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Explicit scalar identities and a source-only strict affine-tail gap.
All statements permit a zero beta and hence a constant tail. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Integral positive source parameters are at least one as real numbers. -/
theorem boundary_cayley_tail_real_bounds (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    (1:ℝ) ≤ a.denominator ∧ (1:ℝ) ≤ boundaryCayleyTailSum a ∧
      (1:ℝ) ≤ boundaryCayleyTailDelta a := by
  obtain ⟨hD, _, _, hU, hdelta⟩ := boundary_cayley_tail_valid_pos a h
  have hUi : (1:ℤ) ≤ boundaryCayleyTailSum a := by omega
  have hdi : (1:ℤ) ≤ boundaryCayleyTailDelta a := by omega
  exact ⟨by exact_mod_cast hD, by exact_mod_cast hUi, by exact_mod_cast hdi⟩

/-- The discriminant identity, without a validity hypothesis. -/
theorem boundary_cayley_tail_delta_identity (a : BoundaryCayleyTailPacket) :
    (boundaryCayleyTailSum a : ℝ)^2-(boundaryCayleyTailDelta a : ℝ) =
      (boundaryCayleyTailDiff a : ℝ)^2+(a.linear : ℝ)^2 := by
  dsimp [boundaryCayleyTailSum, boundaryCayleyTailDiff, boundaryCayleyTailDelta]
  push_cast
  ring

/-- The source discriminant has a positive real square root. -/
theorem boundary_cayley_tail_delta_sqrt_pos (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) : 0 < Real.sqrt (boundaryCayleyTailDelta a : ℝ) := by
  exact Real.sqrt_pos.mpr (by exact_mod_cast (boundary_cayley_tail_valid_pos a h).2.2.2.2)

/-- Its real square root is at least one because the discriminant is integral. -/
theorem boundary_cayley_tail_delta_sqrt_one_le (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) : 1 ≤ Real.sqrt (boundaryCayleyTailDelta a : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [one_pow] using (boundary_cayley_tail_real_bounds a h).2.2

/-- The source sum dominates the square root of the discriminant. -/
theorem boundary_cayley_tail_delta_sqrt_le (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    Real.sqrt (boundaryCayleyTailDelta a : ℝ) ≤ (boundaryCayleyTailSum a : ℝ) := by
  have hU : (0:ℝ) < boundaryCayleyTailSum a := by
    exact_mod_cast (boundary_cayley_tail_valid_pos a h).2.2.2.1
  apply Real.sqrt_le_iff.mpr ⟨hU.le, ?_⟩
  have hi := boundary_cayley_tail_delta_identity a
  nlinarith only [hi, sq_nonneg (boundaryCayleyTailDiff a : ℝ), sq_nonneg (a.linear : ℝ)]

/-- Alpha is the positive explicit square root of the actual source expression. -/
theorem boundary_cayley_tail_alpha_pos (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) : 0 < boundaryCayleyTailAlpha a := by
  have hD : (0:ℝ) < a.denominator := by exact_mod_cast h.1
  have hU : (0:ℝ) < boundaryCayleyTailSum a := by
    exact_mod_cast (boundary_cayley_tail_valid_pos a h).2.2.2.1
  unfold boundaryCayleyTailAlpha
  apply Real.sqrt_pos.mpr
  positivity

/-- The complete squared-alpha formula, usable by both finite square-root calls. -/
theorem boundary_cayley_tail_alpha_sq (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    boundaryCayleyTailAlpha a^2 =
      ((boundaryCayleyTailSum a : ℝ)+Real.sqrt (boundaryCayleyTailDelta a : ℝ)) /
        (16*(a.denominator : ℝ)^2) := by
  have hD : (0:ℝ) < a.denominator := by exact_mod_cast h.1
  have hU : (0:ℝ) < boundaryCayleyTailSum a := by
    exact_mod_cast (boundary_cayley_tail_valid_pos a h).2.2.2.1
  exact Real.sq_sqrt (by positivity)

/-- Source-only lower bound for the positive tail origin. -/
theorem boundary_cayley_tail_alpha_lower (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    1/(4*(a.denominator : ℝ)) ≤ boundaryCayleyTailAlpha a := by
  have hD : (0:ℝ) < a.denominator := by exact_mod_cast h.1
  have hU1 := (boundary_cayley_tail_real_bounds a h).2.1
  unfold boundaryCayleyTailAlpha
  apply Real.le_sqrt_of_sq_le
  calc
    (1/(4*(a.denominator : ℝ)))^2 = 1/(16*(a.denominator : ℝ)^2) := by
      field_simp
      ring
    _ ≤ ((boundaryCayleyTailSum a : ℝ)+Real.sqrt (boundaryCayleyTailDelta a : ℝ)) /
        (16*(a.denominator : ℝ)^2) :=
      div_le_div_of_nonneg_right (by linarith only [hU1, Real.sqrt_nonneg (boundaryCayleyTailDelta a : ℝ)])
        (by positivity)

/-- A deliberately coarse but entirely source-derived upper bound. -/
theorem boundary_cayley_tail_alpha_upper (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    boundaryCayleyTailAlpha a ≤ (boundaryCayleyTailSum a : ℝ) := by
  obtain ⟨hD1, hU1, _⟩ := boundary_cayley_tail_real_bounds a h
  have hD : (0:ℝ) < a.denominator := by linarith only [hD1]
  have hU : (0:ℝ) < boundaryCayleyTailSum a := by linarith only [hU1]
  have hD2 : 2 ≤ 16*(a.denominator : ℝ)^2 := by
    nlinarith only [hD1, sq_nonneg ((a.denominator : ℝ)-1)]
  have hUU : (boundaryCayleyTailSum a : ℝ) ≤ (boundaryCayleyTailSum a : ℝ)^2 := by
    simpa only [pow_two] using (le_mul_of_one_le_right hU.le hU1)
  unfold boundaryCayleyTailAlpha
  apply Real.sqrt_le_iff.mpr ⟨hU.le, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 16*(a.denominator : ℝ)^2)).2
  calc
    (boundaryCayleyTailSum a : ℝ)+Real.sqrt (boundaryCayleyTailDelta a : ℝ) ≤
        2*(boundaryCayleyTailSum a : ℝ) := by
      linarith only [boundary_cayley_tail_delta_sqrt_le a h]
    _ ≤ 2*(boundaryCayleyTailSum a : ℝ)^2 := mul_le_mul_of_nonneg_left hUU (by norm_num)
    _ ≤ (boundaryCayleyTailSum a : ℝ)^2*(16*(a.denominator : ℝ)^2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hD2 (sq_nonneg (boundaryCayleyTailSum a : ℝ))]

/-- The beta norm is the other branch of the explicit scalar quadratic. -/
theorem boundary_cayley_tail_beta_norm_sq (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    ‖boundaryCayleyTailBeta a‖^2 =
      ((boundaryCayleyTailSum a : ℝ)-Real.sqrt (boundaryCayleyTailDelta a : ℝ)) /
        (16*(a.denominator : ℝ)^2) := by
  have hD : (0:ℝ) < a.denominator := by exact_mod_cast h.1
  have hU : (0:ℝ) < boundaryCayleyTailSum a := by
    exact_mod_cast (boundary_cayley_tail_valid_pos a h).2.2.2.1
  have hx := boundary_cayley_tail_delta_sqrt_pos a h
  have hxs : Real.sqrt (boundaryCayleyTailDelta a : ℝ)^2 = (boundaryCayleyTailDelta a : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast (boundary_cayley_tail_valid_pos a h).2.2.2.2.le)
  have hM : 16*(a.denominator : ℝ)^2 ≠ 0 := by positivity
  have ha : boundaryCayleyTailAlpha a^2*(16*(a.denominator : ℝ)^2) =
      (boundaryCayleyTailSum a : ℝ)+Real.sqrt (boundaryCayleyTailDelta a : ℝ) :=
    (eq_div_iff hM).1 (boundary_cayley_tail_alpha_sq a h)
  have hnum : (boundaryCayleyTailDiff a : ℝ)^2+(a.linear : ℝ)^2 =
      ((boundaryCayleyTailSum a : ℝ)-Real.sqrt (boundaryCayleyTailDelta a : ℝ))*
        ((boundaryCayleyTailSum a : ℝ)+Real.sqrt (boundaryCayleyTailDelta a : ℝ)) := by
    have hi := boundary_cayley_tail_delta_identity a
    nlinarith only [hi, hxs]
  have hden : (16*(a.denominator : ℝ)^2)^2*boundaryCayleyTailAlpha a^2 =
      (16*(a.denominator : ℝ)^2)*
        ((boundaryCayleyTailSum a : ℝ)+Real.sqrt (boundaryCayleyTailDelta a : ℝ)) := by
    linear_combination (16*(a.denominator : ℝ)^2)*ha
  calc
    ‖boundaryCayleyTailBeta a‖^2 =
        ((boundaryCayleyTailDiff a : ℝ)^2+(a.linear : ℝ)^2) /
          ((16*(a.denominator : ℝ)^2)^2*boundaryCayleyTailAlpha a^2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [boundaryCayleyTailBeta]
      rw [← pow_two, ← pow_two, div_pow, div_pow, ← add_div, mul_pow]
    _ = _ := by
      rw [hnum, hden]
      field_simp

/-- The sum of the squared scalar coefficients reconstructs the source sum. -/
theorem boundary_cayley_tail_alpha_beta_sum_sq (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    boundaryCayleyTailAlpha a^2+‖boundaryCayleyTailBeta a‖^2 =
      (boundaryCayleyTailSum a : ℝ)/(8*(a.denominator : ℝ)^2) := by
  rw [boundary_cayley_tail_alpha_sq a h, boundary_cayley_tail_beta_norm_sq a h]
  ring

/-- A strictly positive difference of squares supplies the actual gap. -/
theorem boundary_cayley_tail_alpha_beta_diff_sq (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    boundaryCayleyTailAlpha a^2-‖boundaryCayleyTailBeta a‖^2 =
      Real.sqrt (boundaryCayleyTailDelta a : ℝ)/(8*(a.denominator : ℝ)^2) := by
  rw [boundary_cayley_tail_alpha_sq a h, boundary_cayley_tail_beta_norm_sq a h]
  ring

/-- The real beta coordinate has the sign of the source difference. -/
theorem boundary_cayley_tail_alpha_beta_re (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    (16*(a.denominator : ℝ)^2*boundaryCayleyTailAlpha a)*(boundaryCayleyTailBeta a).re =
      (boundaryCayleyTailDiff a : ℝ) := by
  have hD : (0:ℝ) < a.denominator := by exact_mod_cast h.1
  have ha := boundary_cayley_tail_alpha_pos a h
  dsimp [boundaryCayleyTailBeta]
  field_simp

/-- The imaginary coordinate uses the source's positive-i-L convention. -/
theorem boundary_cayley_tail_alpha_beta_im (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    (16*(a.denominator : ℝ)^2*boundaryCayleyTailAlpha a)*(boundaryCayleyTailBeta a).im =
      (a.linear : ℝ) := by
  have hD : (0:ℝ) < a.denominator := by exact_mod_cast h.1
  have ha := boundary_cayley_tail_alpha_pos a h
  dsimp [boundaryCayleyTailBeta]
  field_simp

/-- Strictness includes beta=0 and uses no external gap hypothesis. -/
theorem boundary_cayley_tail_beta_norm_lt (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    ‖boundaryCayleyTailBeta a‖ < boundaryCayleyTailAlpha a := by
  have hd := boundary_cayley_tail_alpha_beta_diff_sq a h
  have hp : 0 < Real.sqrt (boundaryCayleyTailDelta a : ℝ)/(8*(a.denominator : ℝ)^2) := by
    have hD : (0:ℝ) < a.denominator := by exact_mod_cast h.1
    have hx := boundary_cayley_tail_delta_sqrt_pos a h
    positivity
  have hs : ‖boundaryCayleyTailBeta a‖^2 < boundaryCayleyTailAlpha a^2 := by linarith only [hd, hp]
  exact (sq_lt_sq₀ (norm_nonneg _) (boundary_cayley_tail_alpha_pos a h).le).1 hs

/-- Explicit integral-source lower bound for alpha minus the beta norm. -/
theorem boundary_cayley_tail_gap_lower (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    boundaryCayleyTailGap a ≤ boundaryCayleyTailAlpha a-‖boundaryCayleyTailBeta a‖ := by
  have hD : (0:ℝ) < a.denominator := by exact_mod_cast h.1
  have hU : (0:ℝ) < boundaryCayleyTailSum a := by
    exact_mod_cast (boundary_cayley_tail_valid_pos a h).2.2.2.1
  have hg : 0 < boundaryCayleyTailAlpha a-‖boundaryCayleyTailBeta a‖ :=
    sub_pos.mpr (boundary_cayley_tail_beta_norm_lt a h)
  have hsum : boundaryCayleyTailAlpha a+‖boundaryCayleyTailBeta a‖ ≤
      2*(boundaryCayleyTailSum a : ℝ) := by
    linarith only [boundary_cayley_tail_alpha_upper a h, boundary_cayley_tail_beta_norm_lt a h]
  have he : (8*(a.denominator : ℝ)^2)*
      (boundaryCayleyTailAlpha a-‖boundaryCayleyTailBeta a‖)*
      (boundaryCayleyTailAlpha a+‖boundaryCayleyTailBeta a‖) =
        Real.sqrt (boundaryCayleyTailDelta a : ℝ) := by
    calc
      _ = (8*(a.denominator : ℝ)^2)*
          (boundaryCayleyTailAlpha a^2-‖boundaryCayleyTailBeta a‖^2) := by ring
      _ = _ := by rw [boundary_cayley_tail_alpha_beta_diff_sq a h]; field_simp
  unfold boundaryCayleyTailGap
  apply (div_le_iff₀ (by positivity : 0 < 16*(a.denominator : ℝ)^2*(boundaryCayleyTailSum a : ℝ))).2
  calc
    1 ≤ Real.sqrt (boundaryCayleyTailDelta a : ℝ) := boundary_cayley_tail_delta_sqrt_one_le a h
    _ = (8*(a.denominator : ℝ)^2)*
        (boundaryCayleyTailAlpha a-‖boundaryCayleyTailBeta a‖)*
        (boundaryCayleyTailAlpha a+‖boundaryCayleyTailBeta a‖) := he.symm
    _ ≤ (8*(a.denominator : ℝ)^2)*
        (boundaryCayleyTailAlpha a-‖boundaryCayleyTailBeta a‖)*(2*(boundaryCayleyTailSum a : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The actual exact affine tail is nonzero on the entire closed disk. -/
theorem boundary_cayley_tail_strict_nonzero (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (boundaryCayleyStrictTail a).eval z ≠ 0 := by
  intro he
  simp only [boundaryCayleyStrictTail, eval_add, eval_C, eval_mul, eval_X] at he
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (boundary_cayley_tail_alpha_pos a h)] at hn
  have hm := mul_le_mul_of_nonneg_left hz (norm_nonneg (boundaryCayleyTailBeta a))
  have ht := boundary_cayley_tail_beta_norm_lt a h
  nlinarith only [hn, hm, ht]

/-- Complete local tail G2, with the explicit source-only gap. -/
theorem boundary_cayley_tail_exact_certificate :
    ∀ a : BoundaryCayleyTailPacket, boundaryCayleyTailValid a →
      0 < boundaryCayleyTailAlpha a ∧
      1/(4*(a.denominator:ℝ)) ≤ boundaryCayleyTailAlpha a ∧
      boundaryCayleyTailAlpha a ≤ (boundaryCayleyTailSum a:ℝ) ∧
      ‖boundaryCayleyTailBeta a‖ < boundaryCayleyTailAlpha a ∧
      boundaryCayleyTailGap a ≤ boundaryCayleyTailAlpha a-‖boundaryCayleyTailBeta a‖ ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → (boundaryCayleyStrictTail a).eval z ≠ 0) := by
  intro a h
  exact ⟨boundary_cayley_tail_alpha_pos a h, boundary_cayley_tail_alpha_lower a h,
    boundary_cayley_tail_alpha_upper a h, boundary_cayley_tail_beta_norm_lt a h,
    boundary_cayley_tail_gap_lower a h, boundary_cayley_tail_strict_nonzero a h⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
