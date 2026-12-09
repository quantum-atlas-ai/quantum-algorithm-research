module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

@[expose] public section

/-!
# Even remainder and Gaussian frame moments

Two scalar estimates for a physical time error at a Gaussian frame node.
The first comparison is pointwise for every real time; the second bounds
the resulting Gaussian exponential moments for the sharpened local rate.
No integral or model identification is assumed in either scalar estimate.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The positive exponential Taylor remainder is at most half the square
of the first exponential increment on the positive half-line. -/
private theorem gaussianFrame_exp_remainder (u : ℝ) (hu : 0 ≤ u) :
    Real.exp u - 1 - u ≤ (Real.exp u - 1)^2 / 2 := by
  let f : ℝ → ℝ := fun t => (Real.exp t - 1)^2 / 2 - (Real.exp t - 1 - t)
  have hf (t : ℝ) : HasDerivAt f ((Real.exp t - 1)^2) t := by
    have h := ((((Real.hasDerivAt_exp t).sub_const 1).pow 2).div_const 2).sub
      (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t))
    convert h using 1
    · funext x
      simp [f]
    · ring
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun t => (hf t).differentiableAt)
    (fun t => by rw [(hf t).deriv]; exact sq_nonneg _)
  have h := hm hu
  dsimp [f] at h
  rw [Real.exp_zero] at h
  linarith

private theorem gaussianFrame_exp_le_cosh_two (u : ℝ) :
    Real.exp u ≤ (5 / 4 : ℝ) * Real.cosh (2 * u) := by
  rw [← Real.cosh_add_sinh, Real.cosh_two_mul]
  nlinarith [Real.cosh_sq_sub_sinh_sq u, sq_nonneg (Real.cosh u - 1),
    sq_nonneg (Real.sinh u - 1 / 2), sq_nonneg (Real.sinh u)]

private theorem gaussianFrame_cosh_difference (x : ℝ) :
    Real.cosh (3*x) + Real.cosh x - 2*Real.cosh (2*x) =
      2 * Real.cosh (2*x) * (Real.cosh x - 1) := by
  have hp := Real.cosh_add (2*x) x
  have hm := Real.cosh_sub (2*x) x
  rw [show 2*x+x=3*x by ring] at hp
  rw [show 2*x-x=x by ring] at hm
  linarith

private theorem gaussianFrame_exp_square (x : ℝ) :
    (Real.exp |x| - 1)^2 ≤ (5/4 : ℝ) *
      (Real.cosh (3*x) + Real.cosh x - 2*Real.cosh (2*x)) := by
  have hid : (Real.exp |x| - 1)^2 =
      2 * Real.exp |x| * (Real.cosh |x| - 1) := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    ring
  have h2 : Real.cosh (2*|x|) = Real.cosh (2*x) := by
    calc
      _ = Real.cosh |2*x| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ = _ := Real.cosh_abs _
  have he := gaussianFrame_exp_le_cosh_two |x|
  rw [h2] at he
  rw [hid, Real.cosh_abs, gaussianFrame_cosh_difference]
  have h := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (Real.one_le_cosh x))
  linarith

/-- The physical even-time error is dominated by a signed combination of
coshes with nonnegative value; this form has exact centered Gaussian moments. -/
theorem gaussianFrame_even_le_coshMajorant (B x : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 21/10) :
    B^2*(Real.exp |x| - 1)^2 + 2*Real.sqrt 2*B*(Real.exp |x| - 1 - |x|) ≤
      (369/40 : ℝ) *
        (Real.cosh (3*x) + Real.cosh x - 2*Real.cosh (2*x)) := by
  have hs : Real.sqrt 2 ≤ (99/70 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  have h2 : B^2 ≤ (21/10 : ℝ)^2 := pow_le_pow_left₀ hB0 hB 2
  have hb := mul_le_mul hs hB hB0 (by norm_num : (0:ℝ) ≤ 99/70)
  have hc : (B^2 + Real.sqrt 2*B) * (5/4) ≤ (369/40 : ℝ) := by nlinarith
  have hdiff : 0 ≤ Real.cosh (3*x) + Real.cosh x - 2*Real.cosh (2*x) := by
    rw [gaussianFrame_cosh_difference]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
      (sub_nonneg.mpr (Real.one_le_cosh _))
  have hrem := mul_le_mul_of_nonneg_left (gaussianFrame_exp_remainder |x| (abs_nonneg x))
    (show 0 ≤ 2*Real.sqrt 2*B by positivity)
  calc
    _ ≤ (B^2 + Real.sqrt 2*B) * (Real.exp |x| - 1)^2 := by linarith
    _ ≤ (B^2 + Real.sqrt 2*B) * ((5/4 : ℝ) *
        (Real.cosh (3*x) + Real.cosh x - 2*Real.cosh (2*x))) :=
      mul_le_mul_of_nonneg_left (gaussianFrame_exp_square x) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hdiff

/-- Half the exponential argument before applying the geometric-series
upper bound. This retains enough quadratic accuracy near zero. -/
private theorem gaussianFrame_exp_small (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/16) :
    Real.exp t ≤ 1 + t + 4/5*t^2 := by
  have hd : 0 < 1-t/2 := by linarith
  have he := Real.exp_bound_div_one_sub_of_interval
    (by linarith : 0 ≤ t/2) (by linarith : t/2 < 1)
  have he2 := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  have hid : Real.exp t = (Real.exp (t/2))^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [hid]
  apply he2.trans
  rw [div_pow, one_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
  have hpoly := mul_nonneg (show 0 ≤ 1-11*t by linarith) (sq_nonneg t)
  nlinarith [sq_nonneg (t^2)]

/-- The entire MGF remainder, including its coefficient, is strictly
bounded away from one eighth on the closed scaled-rate window. -/
theorem gaussianFrame_mgf_le_eighth (z : ℝ) (hz : 0 ≤ z) (hcap : z ≤ 9/1600) :
    (369/40 : ℝ)*(Real.exp (9*z) + Real.exp z - 2*Real.exp (4*z)) ≤ 1/8 := by
  have h9 := gaussianFrame_exp_small (9*z) (by linarith) (by linarith)
  have h1 := gaussianFrame_exp_small z hz (by linarith)
  have h4 := Real.add_one_le_exp (4*z)
  have hs := pow_le_pow_left₀ hz hcap 2
  nlinarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
