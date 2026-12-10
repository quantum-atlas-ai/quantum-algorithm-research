import QuantumAlgorithmResearch.NonlinearFourierBaxter.Outer
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Margin
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Moments

/-!

The weighted pinned solution identifies the inverse layers.
-/

open scoped Polynomial BigOperators

namespace L19

noncomputable section

/-- Each cut of the constructed Wiener outer data realizes the same
inverse layer as the weighted pinned solution. -/
theorem normalized_outer_inverse (w : Weight) (r : ℤ → ℂ)
    (hr : WienerSummable w r) (hm : wienerNorm w r < 1) :
    ∃ o : WienerOuter w r, ∀ n : ℤ, ∃ c : WienerCut w r o n,
      c.BL n / c.AL 0 = inverseWord r n := by
  obtain ⟨o⟩ := wienerOuter_exists w r hr hm
  refine ⟨o, fun n => ?_⟩
  obtain ⟨c⟩ := wienerCut_exists w r hr hm o n
  exact ⟨c, inverseWord_of_wiener_outer_cut w r hr hm o n c⟩

/-- The diagonal spectral factor of unitary outer data evaluates to
the reciprocal of (1+|r|^2). -/
theorem outer_spectral_reciprocal (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r)
    (o : WienerOuter w r) (z : Boundary) :
    circleSeries (convolve o.A (reflect o.A)) z =
      ((1 + ‖circleSeries r z‖ ^ 2)⁻¹ : ℝ) := by
  rw [circleSeries_convolve w _ _ o.summable_A (reflect_mass w _ o.summable_A).1,
    ContinuousMap.mul_apply, circleSeries_reflect w _ o.summable_A, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hu := o.unitary_at z
  rw [circleSeries_convolve w r o.A hr o.summable_A, ContinuousMap.mul_apply,
    norm_mul, mul_pow] at hu
  apply congrArg Complex.ofReal
  rw [← one_div]
  apply (eq_div_iff (show 1 + ‖circleSeries r z‖ ^ 2 ≠ 0 by positivity)).mpr
  nlinarith

/-- The unitary outer off-diagonal inherits any upper bound for the
pointwise norm of the reflection symbol. -/
theorem outer_off_diagonal_le_symbol (w : Weight) (r : ℤ → ℂ)
    (hr : WienerSummable w r) (o : WienerOuter w r) (z : Boundary) :
    ‖circleSeries (convolve r o.A) z‖ ≤ ‖circleSeries r z‖ := by
  have hA : ‖circleSeries o.A z‖ ≤ 1 := by
    nlinarith [o.unitary_at z, norm_nonneg (circleSeries o.A z),
      sq_nonneg ‖circleSeries (convolve r o.A) z‖]
  rw [circleSeries_convolve w r o.A hr o.summable_A, ContinuousMap.mul_apply, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hA

/-- The same analytic polynomial attains the prescribed Wiener radius,
has the fixed off-diagonal margin, and witnesses the zeroth spectral
moment to arbitrary accuracy. -/
theorem spectral_moment_zero_witness (η M ε : ℝ) (hη : η < 1)
    (hM : 0 ≤ M) (hM1 : M < 1) (hε : 0 < ε) :
    ∃ p : ℂ[X], WienerSummable Weight.unweighted (polynomialCoeffs p) ∧
      wienerNorm Weight.unweighted (polynomialCoeffs p) = M ∧
      ∃ o : WienerOuter Weight.unweighted (polynomialCoeffs p),
        (∀ z : Boundary, ‖circleSeries (convolve (polynomialCoeffs p) o.A) z‖ ≤ 1 - η) ∧
        1 ≤ wienerNorm Weight.unweighted (convolve o.A (reflect o.A)) + ε := by
  let σ := min (1 - η) (min 1 ε)
  have hσ : 0 < σ := lt_min (sub_pos.mpr hη) (lt_min zero_lt_one hε)
  have hsη : σ ≤ 1 - η := min_le_left _ _
  have hs1 : σ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsε : σ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨p, hp, hmass, hsmall'⟩ := polynomial_wiener_fixed_margin (1 - σ) M
    (by linarith) hM
  have hsmall (z : Boundary) : ‖circleSeries (polynomialCoeffs p) z‖ ≤ σ := by linarith [hsmall' z]
  have hsub : wienerNorm Weight.unweighted (polynomialCoeffs p) < 1 := hmass.trans_lt hM1
  obtain ⟨o⟩ := wienerOuter_exists Weight.unweighted (polynomialCoeffs p) hp hsub
  refine ⟨p, hp, hmass, o, fun z => (outer_off_diagonal_le_symbol _ _ hp o z).trans
    ((hsmall z).trans hsη), ?_⟩
  let a := convolve o.A (reflect o.A)
  have ha : Summable (fun j => ‖a j‖) := by
    have h := (convolve_bound Weight.unweighted o.A (reflect o.A) o.summable_A
      (reflect_mass _ _ o.summable_A).1).1
    exact h.congr fun j => by simp [a, inputMass, Weight.unweighted]
  let J : ℕ → Finset ℤ := fun _ => {0}
  have hdis : ((Finset.range (0 + 1)) : Set ℕ).PairwiseDisjoint J := by
    intro i hi j hj hne
    have hi' : i = 0 := by simpa using hi
    have hj' : j = 0 := by simpa using hj
    exact (hne (hi'.trans hj'.symm)).elim
  have h := spectral_moment_lower_of_separation (circleSeries (polynomialCoeffs p)) a ha
    (outer_spectral_reciprocal _ _ hp o) σ hσ.le hsmall 0 J hdis
    (fun k hk j hj l hl => (by omega : False).elim)
  have hfour : fourierCoeff (1 : C(Boundary, ℂ)) 0 = 1 := by
    have he : (1 : C(Boundary, ℂ)) = fourier 0 := by ext z; simp
    rw [he, fourierCoeff_fourier]
    simp
  have hfour' : fourierCoeff (1 : Boundary → ℂ) 0 = 1 := hfour
  have hlo : 1 - σ ^ 2 ≤ ∑' j, ‖a j‖ := by simpa [J, hfour'] using h
  have hs2 : σ ^ 2 ≤ ε := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hσ.le hs1).trans hsε
  have hma : (∑' j, ‖a j‖) = wienerNorm Weight.unweighted a := by
    simp [wienerNorm, inputMass, Weight.unweighted]
  rw [hma] at hlo
  change 1 ≤ wienerNorm Weight.unweighted a + ε
  linarith

end

end L19
