import QuantumAlgorithmResearch.NonlinearFourierBaxter.CircleSeries

open scoped BigOperators
open Finset

namespace L19

noncomputable section

/-- On a finite spectral window, a uniformly small boundary function has
absolute coefficient mass at most its uniform bound times the square root
of the window cardinality. -/
theorem finite_spectral_error (f : C(Boundary, ℂ)) (J : Finset ℤ) (σ : ℝ)
    (hσ : 0 ≤ σ) (hf : ∀ z, ‖f z‖ ≤ σ) :
    (∑ j ∈ J, ‖fourierCoeff f j‖) ≤ Real.sqrt (J.card : ℝ) * σ := by
  have h := sum_mul_sq_le_sq_mul_sq J (fun j => ‖fourierCoeff f j‖) (fun _ => (1 : ℝ))
  have h' : (∑ j ∈ J, ‖fourierCoeff f j‖) ^ 2 ≤ σ ^ 2 * (J.card : ℝ) := by
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (finite_bessel f J σ hf) (by positivity))
  have hs : (Real.sqrt (J.card : ℝ) * σ) ^ 2 = σ ^ 2 * (J.card : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  rw [← hs] at h'
  exact le_of_not_gt fun hg => (not_lt_of_ge h')
    (pow_lt_pow_left₀ hg (mul_nonneg (Real.sqrt_nonneg _) hσ) (by decide))

/-- Disjoint frequency windows retain their leading coefficient masses up
to the sum of their boundary remainder estimates. -/
theorem spectral_window_lower_bound (a : ℤ → ℂ) (ha : Summable fun j => ‖a j‖)
    (K : ℕ) (J : ℕ → Finset ℤ) (leading : ℕ → ℤ → ℂ) (R : ℕ → C(Boundary, ℂ))
    (σ : ℕ → ℝ)
    (hdis : ((range (K + 1)) : Set ℕ).PairwiseDisjoint J)
    (hσ : ∀ k ≤ K, 0 ≤ σ k)
    (hR : ∀ k ≤ K, ∀ z, ‖R k z‖ ≤ σ k)
    (hcoeff : ∀ k ≤ K, ∀ j ∈ J k, a j = leading k j + fourierCoeff (R k) j) :
    (∑ k ∈ range (K + 1),
      ((∑ j ∈ J k, ‖leading k j‖) - Real.sqrt ((J k).card : ℝ) * σ k))
      ≤ ∑' j, ‖a j‖ := by
  classical
  calc
    _ ≤ ∑ k ∈ range (K + 1), ∑ j ∈ J k, ‖a j‖ := by
      apply sum_le_sum
      intro k hk
      have hK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have he := finite_spectral_error (R k) (J k) (σ k) (hσ k hK) (hR k hK)
      have htri : ∑ j ∈ J k, ‖leading k j‖ ≤
          ∑ j ∈ J k, (‖a j‖ + ‖fourierCoeff (R k) j‖) := by
        apply sum_le_sum
        intro j hj
        have h : leading k j = a j - fourierCoeff (R k) j :=
          eq_sub_iff_add_eq.mpr (hcoeff k hK j hj).symm
        rw [h]
        exact norm_sub_le _ _
      rw [sum_add_distrib] at htri
      linarith
    _ = ∑ j ∈ (range (K + 1)).biUnion J, ‖a j‖ := (sum_biUnion hdis).symm
    _ ≤ _ := ha.sum_le_tsum _ (fun j _ => norm_nonneg (a j))

/-- The spectral mass of the reciprocal of (1+|r|^2) is bounded below
by its separated leading layers, with the geometric remainder charged to
each finite frequency window. The vanishing hypothesis concerns only
lower-degree polynomial terms on the chosen window. -/
theorem spectral_moment_lower_of_separation (r : C(Boundary, ℂ)) (a : ℤ → ℂ)
    (ha : Summable fun j => ‖a j‖)
    (hrec : ∀ z, circleSeries a z = ((1 + ‖r z‖ ^ 2)⁻¹ : ℝ))
    (σ : ℝ) (hσ : 0 ≤ σ) (hr : ∀ z, ‖r z‖ ≤ σ)
    (K : ℕ) (J : ℕ → Finset ℤ) (hdis : ((range (K + 1)) : Set ℕ).PairwiseDisjoint J)
    (hvanish : ∀ k ≤ K, ∀ j ∈ J k, ∀ l < k, fourierCoeff ((-(r * star r)) ^ l) j = 0) :
    (∑ k ∈ range (K + 1),
      ((∑ j ∈ J k, ‖fourierCoeff ((-(r * star r)) ^ k) j‖) -
        Real.sqrt ((J k).card : ℝ) * σ ^ (2 * k + 2)))
      ≤ ∑' j, ‖a j‖ := by
  let u := -(r * star r)
  let W := circleSeries a
  have hstep : W = 1 + u * W := by
    ext z
    change W z = 1 + u z * W z
    have hu : u z = -((‖r z‖ ^ 2 : ℝ) : ℂ) := by
      simp [u, ContinuousMap.star_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hu, show W z = _ from hrec z]
    have hne : ((1 + ‖r z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [Complex.ofReal_inv]
    field_simp
    push_cast
    ring
  have hgeom (k : ℕ) : W = (∑ l ∈ range (k + 1), u ^ l) + u ^ (k + 1) * W := by
    induction k with
    | zero => simpa using hstep
    | succ k hk =>
      rw [sum_range_succ]
      calc
        W = (∑ l ∈ range (k + 1), u ^ l) + u ^ (k + 1) * W := hk
        _ = (∑ l ∈ range (k + 1), u ^ l) + u ^ (k + 1) * (1 + u * W) :=
          congrArg (fun V => (∑ l ∈ range (k + 1), u ^ l) + u ^ (k + 1) * V) hstep
        _ = _ := by rw [pow_succ]; ring
  have hR (k : ℕ) (z : Boundary) : ‖(u ^ (k + 1) * W) z‖ ≤ σ ^ (2 * k + 2) := by
    have hW : ‖W z‖ ≤ 1 := by
      change ‖circleSeries a z‖ ≤ 1
      rw [hrec, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖r z‖])
    have hu : ‖u z‖ = ‖r z‖ ^ 2 := by
      simp [u, ContinuousMap.star_apply, pow_two]
    change ‖u z ^ (k + 1) * W z‖ ≤ _
    rw [norm_mul, norm_pow, hu, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
    calc
      _ ≤ ‖r z‖ ^ (2 * k + 2) * 1 := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) (hr z) _
  refine spectral_window_lower_bound a ha K J (fun k j => fourierCoeff (u ^ k) j)
    (fun k => u ^ (k + 1) * W) (fun k => σ ^ (2 * k + 2)) hdis
    (fun k _ => pow_nonneg hσ _) (fun k _ => hR k) ?_
  intro k hk j hj
  rw [← fourierCoeff_circleSeries a ha]
  change boundaryCoeff j W = boundaryCoeff j (u ^ k) + boundaryCoeff j (u ^ (k + 1) * W)
  rw (occs := .pos [1]) [hgeom k]
  rw [map_add, map_sum, sum_range_succ, sum_eq_zero]
  · simp
  · intro l hl
    exact hvanish k hk j hj l (mem_range.mp hl)

end

end L19
