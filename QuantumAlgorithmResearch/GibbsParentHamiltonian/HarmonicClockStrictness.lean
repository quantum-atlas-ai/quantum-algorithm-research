module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PairedShellClock

@[expose] public section

/-! # Strict two-harmonic moments of the physical Gaussian-sech clock

The second symbol dominates the fourth power of the first. Consequently
the cosine variable has strictly positive variance, with an explicit lower
bound that does not use a small-temperature estimate. -/
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem fullClockSymbol_lt_one_of_ne {β d : ℝ} (hb : β ≠ 0) (hd : d ≠ 0) :
    fullClockSymbol β d < 1 := by
  unfold fullClockSymbol
  apply (div_lt_one (Real.cosh_pos _)).mpr
  apply lt_of_lt_of_le _ (Real.one_le_cosh _)
  exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero hd))) (by norm_num))

/-- The Gaussian contributes equality to numerator scaling; the sech factor
contributes the inequality cosh(2u) ≤ cosh(u)^4. -/
theorem fullClockSymbol_pow_four_le_double (β d : ℝ) :
    (fullClockSymbol β d)^4 ≤ fullClockSymbol β (2*d) := by
  let u := β*d/4
  have hc := Real.cosh_pos u
  have hc2 := Real.cosh_pos (2*u)
  have hcos : Real.cosh (2*u) ≤ (Real.cosh u)^4 := by
    rw [Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq u, sq_nonneg ((Real.cosh u)^2-1)]
  have hnum : (Real.exp (-(β^2*d^2)/16))^4 = Real.exp (-(β^2*(2*d)^2)/16) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold fullClockSymbol
  rw [div_pow,hnum,show β*(2*d)/4=2*u by dsimp [u]; ring]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc2 hcos

/-- Physical moment data for the symmetric Radau rule. All three weights
will be strictly positive even when beta times the frequency is tiny. -/
theorem fullClockSymbol_two_harmonic_moments {β ω : ℝ} (hb : 0 < β) (hw : 0 < ω) :
    let m := fullClockSymbol β ω
    let s := (1 + fullClockSymbol β (2*ω))/2
    0 < m ∧ m < 1 ∧ m^2 < s ∧ s < 1 := by
  dsimp only
  have h₁ := fullClockSymbol_lt_one_of_ne hb.ne' hw.ne'
  have h₂ := fullClockSymbol_lt_one_of_ne hb.ne' (show (2:ℝ)*ω ≠ 0 by positivity)
  have hm := (fullClockSymbol_pos_le_one β ω).1
  have ht := mul_pos (sub_pos.mpr h₁) (show 0 < 1+fullClockSymbol β ω by linarith)
  have hsq : (fullClockSymbol β ω)^2 < 1 := by nlinarith only [ht]
  have hg := fullClockSymbol_pow_four_le_double β ω
  refine ⟨hm,h₁,?_,by linarith⟩
  nlinarith only [hg,sq_pos_of_pos (sub_pos.mpr hsq)]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
