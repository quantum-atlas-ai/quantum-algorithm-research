module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-! # Exact profiles cannot use a displaced boundary root

For the actual degree-one input at parameter zero, the defect vanishes only at
one.  An exact all-circle profile with a different boundary factor would force
that input to saturate at the displaced root.  No positivity, continuity, or
regularity of the hypothetical profile is assumed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial

private theorem linear_input_defect (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(sharpInput 0).eval z‖ ^ 2 + ‖z - 1‖ ^ 2 / 4 = 1 := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hh := Complex.sq_norm z
    rw [hz] at hh
    simp only [Complex.normSq_apply, one_pow] at hh
    nlinarith
  have ha0 : sharpA 0 = 1 := by norm_num [sharpA]
  simp only [sharpInput, ha0, eval_mul, eval_C, eval_add, eval_one, eval_X,
    Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, zero_mul, zero_add, add_zero,
    sub_zero]
  linear_combination (1 / 2 : ℝ) * hz2

/-- The complete frozen G6 contract, independently of the exact-completion
sharpness theorem: even an arbitrary real-valued profile cannot compensate
for moving the exact boundary factor to another unit-circle point. -/
theorem wrong_root_exact_profile_impossible :
    ∀ s : ℂ, ‖s‖ = 1 → s ≠ 1 →
      ¬ ∃ H : ℂ → ℝ, ∀ z : ℂ, ‖z‖ = 1 →
        ‖(sharpInput 0).eval z‖ ^ 2 + ‖z - s‖ ^ 2 * H z = 1 := by
  rintro s hs hne ⟨H, hH⟩
  have hsat : ‖(sharpInput 0).eval s‖ ^ 2 = 1 := by
    simpa using hH s hs
  have hdef := linear_input_defect s hs
  have hnorm : ‖s - 1‖ = 0 := by
    nlinarith [norm_nonneg (s - 1)]
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
