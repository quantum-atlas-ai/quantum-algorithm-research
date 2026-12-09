import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechConvolutionBounds

/-! Exact density-factor consumers; no integrated Gaussian parent theorem is asserted. -/
open QuantumAlgorithmResearch.GibbsParentHamiltonian

example (x y : ℝ) :
    Real.cosh (x-y) * Real.cosh (x+y) = Real.cosh x ^ 2 + Real.sinh y ^ 2 :=
  cosh_sub_mul_cosh_add x y

example (x y : ℝ) :
    Real.cosh x * (1 / Real.cosh (x-y) + 1 / Real.cosh (x+y)) / 2 =
      Real.cosh y * Real.cosh x ^ 2 / (Real.cosh x ^ 2 + Real.sinh y ^ 2) :=
  sechPair_eq x y

example (x y : ℝ) :
    0 < Real.cosh x * (1 / Real.cosh (x-y) + 1 / Real.cosh (x+y)) / 2 :=
  sechPair_pos x y

example (y : ℝ) :
    Real.cosh 0 * (1 / Real.cosh (0-y) + 1 / Real.cosh (0+y)) / 2 =
      1 / Real.cosh y := sechPair_eq_sech_at_zero y

example (x y : ℝ) :
    1 / Real.cosh y ≤
      Real.cosh x * (1 / Real.cosh (x-y) + 1 / Real.cosh (x+y)) / 2 :=
  sech_le_sechPair x y

example (x y : ℝ) :
    Real.cosh x * (1 / Real.cosh (x-y) + 1 / Real.cosh (x+y)) / 2 ≤ Real.cosh y :=
  sechPair_le_cosh x y

example (x : ℝ) :
    Real.cosh x * (1 / Real.cosh (x-0) + 1 / Real.cosh (x+0)) / 2 = 1 := by
  have h := Real.cosh_pos x
  field_simp
  simp only [sub_zero, add_zero]
  ring

example {β : ℝ} (hβ : 0 < β) (t s : ℝ) :
    (sechTimeDensity β (t-s) + sechTimeDensity β (t+s)) / 2 =
      sechTimeDensity β t *
        (Real.cosh (2 * Real.pi * s / β) * Real.cosh (2 * Real.pi * t / β) ^ 2 /
          (Real.cosh (2 * Real.pi * t / β) ^ 2 + Real.sinh (2 * Real.pi * s / β) ^ 2)) :=
  sechTimeDensity_pair_eq hβ t s

example {β : ℝ} (hβ : 0 < β) (t s : ℝ) :
    0 < (sechTimeDensity β (t-s) + sechTimeDensity β (t+s)) / 2 :=
  sechTimeDensity_pair_pos hβ t s

example (β t : ℝ) :
    (sechTimeDensity β (t-0) + sechTimeDensity β (t+0)) / 2 = sechTimeDensity β t :=
  sechTimeDensity_pair_eq_at_zero t

example {β : ℝ} (hβ : 0 < β) (t s : ℝ) :
    sechTimeDensity β t * (1 / Real.cosh (2 * Real.pi * s / β)) ≤
      (sechTimeDensity β (t-s) + sechTimeDensity β (t+s)) / 2 :=
  sech_le_sechTimeDensity_pair hβ t s

example {β : ℝ} (hβ : 0 < β) (t s : ℝ) :
    (sechTimeDensity β (t-s) + sechTimeDensity β (t+s)) / 2 ≤
      sechTimeDensity β t * Real.cosh (2 * Real.pi * s / β) :=
  sechTimeDensity_pair_le hβ t s

-- The probability density is 2g, whereas g itself has physical mass one half.
example {β : ℝ} (hβ : 0 < β) (t s : ℝ) :
    (2 * sechTimeDensity β (t-s) + 2 * sechTimeDensity β (t+s)) / 2 ≤
      (2 * sechTimeDensity β t) * Real.cosh (2 * Real.pi * s / β) := by
  have h := sechTimeDensity_pair_le hβ t s
  nlinarith

example {β : ℝ} (hβ : 0 < β) (t s : ℝ) :
    (2 * sechTimeDensity β t) * (1 / Real.cosh (2 * Real.pi * s / β)) ≤
      (2 * sechTimeDensity β (t-s) + 2 * sechTimeDensity β (t+s)) / 2 := by
  have h := sech_le_sechTimeDensity_pair hβ t s
  nlinarith

-- beta=0 is outside the positive-density theorem, not an inferred positive measure.
example (t : ℝ) : sechTimeDensity 0 t = 0 := by simp [sechTimeDensity]
example (t : ℝ) : ¬ 0 < sechTimeDensity 0 t := by simp [sechTimeDensity]

#print axioms cosh_sub_mul_cosh_add
#print axioms sechPair_eq
#print axioms sechPair_pos
#print axioms sechPair_eq_sech_at_zero
#print axioms sech_le_sechPair
#print axioms sechPair_le_cosh
#print axioms sechTimeDensity_pair_eq
#print axioms sechTimeDensity_pair_pos
#print axioms sechTimeDensity_pair_eq_at_zero
#print axioms sech_le_sechTimeDensity_pair
#print axioms sechTimeDensity_pair_le
