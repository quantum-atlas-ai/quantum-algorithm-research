import QuantumAlgorithmResearch.DenseHistory.NormalizedClockAccuracy
set_option backward.isDefEq.respectTransparency false
/-! Literal consumers of the actual all-line sinc kernel, its tail and the original integral.
No kernel-mass, quadrature or derivative conclusion is accepted as an input. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace QuantumAlgorithmResearchTests.DenseHistorySincKernelRegression

example : ¬Integrable (Clock.sincPower 0) := by
  change ¬Integrable (fun _ : ℝ => (1 : ℝ))
  simp [integrable_const_iff, isFiniteMeasure_iff]

example (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun u : ℝ => Real.sinc u^(2*m)) ∧
      4/(3*Real.sqrt m) ≤ (∫ u : ℝ, Real.sinc u^(2*m)) :=
  ⟨Clock.sincPower_integrable m hm, Clock.sincMass_lower m hm⟩

example (m : ℕ) (hm : 1 ≤ m) (S : ℝ) (hS : 0 < S) :
    (∫ s : ℝ, ((4/(∫ u : ℝ, Real.sinc u^(2*m)))/(2*S))*Real.sinc (2*s/S)^(2*m)) = 1 :=
  Clock.normalizedSincKernel_integral m hm S hS

example (m : ℕ) (hm : 1 ≤ m) (S : ℝ) (hS : 0 < S) :
    1-(∫ s in -S..S, ((4/(∫ u : ℝ, Real.sinc u^(2*m)))/(2*S))*Real.sinc (2*s/S)^(2*m)) ≤
      3/(4 : ℝ)^m := Clock.normalizedSincKernel_tail m hm S hS

example : 4/3 ≤ Clock.sincMass 1 ∧ 0 < Clock.sincNormalizer 1 ∧ Clock.sincNormalizer 1 ≤ 3 := by
  refine ⟨?_, Clock.sincNormalizer_pos 1 (by decide), ?_⟩
  · simpa using Clock.sincMass_lower 1 (by decide)
  · simpa [Clock.sincNormalizer] using Clock.sincMass_normalizer_bound 1 (by decide)

variable {I : Type} [Fintype I] [DecidableEq I]

example (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (g T S α ζ : ℝ)
    (hg : 4/(∫ u : ℝ, Real.sinc u^(2*m)) ≤ g) (hT : 0 ≤ T) (hS : 0 < S)
    (hα : ‖K‖ ≤ α) (hζ : 0 ≤ ζ)
    (hD : ∀ t, (hamiltonianDynamics H hH).flow t
      (∫ s : ℝ, (((4/(∫ u : ℝ, Real.sinc u^(2*m)))/(2*S))*Real.sinc (2*s/S)^(2*m)) •
        (hamiltonianDynamics H hH).flow s O) =
      ∫ s : ℝ, (((4/(∫ u : ℝ, Real.sinc u^(2*m)))/(2*S))*Real.sinc (2*s/S)^(2*m)) •
        (hamiltonianDynamics H hH).flow s O)
    (hcut : ∀ t, |t| ≤ T+S →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O*ρ)).re| ≤
        (9*T/(4 : ℝ)^m)*‖O‖ + (T+2*S)*ζ +
          ((g-4/(∫ u : ℝ, Real.sinc u^(2*m)))+g*((m+1+2*α*S)/N+(2*m : ℕ)*
            ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖O‖ :=
  hamiltonian_normalized_polynomial_clock_budget H K hH hK O ρ hρ ht N m d hN hm hd
    g T S α ζ hg hT hS hα hζ hD hcut

/-- A nonempty genuine mixed state supplies a normalized stationary-mode consumer. -/
def halfMixed : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ => (1/2 : ℂ))

example :
    |1-(Matrix.trace (Clock.polynomialClock
      (hamiltonianDynamics (0 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.isHermitian_zero)
        1024 4 5 (Clock.sincNormalizer 4) 1 1 1*halfMixed)).re| ≤ 1/4 := by
  have hρ : halfMixed.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    norm_num [Complex.nonneg_iff]
  have ht : Matrix.trace halfMixed = 1 := by
    norm_num [halfMixed, Matrix.trace, Fin.sum_univ_succ]
  have hD (t : ℝ) : (hamiltonianDynamics (0 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.isHermitian_zero).flow t
      ((hamiltonianDynamics 0 Matrix.isHermitian_zero).fullFilter
        (Clock.scaledSincKernel 4 (Clock.sincNormalizer 4) 1) 1) =
      (hamiltonianDynamics 0 Matrix.isHermitian_zero).fullFilter
        (Clock.scaledSincKernel 4 (Clock.sincNormalizer 4) 1) 1 := by
    rw [hamiltonian_normalized_filter_identity 0 Matrix.isHermitian_zero 4 (by decide) 1 (by norm_num),
      hamiltonian_identity_stationary]
  have h := hamiltonian_normalized_polynomial_clock_budget
    (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 Matrix.isHermitian_zero Matrix.isHermitian_zero
    1 halfMixed hρ ht 1024 4 5 (by norm_num) (by decide) (by decide)
    (Clock.sincNormalizer 4) 1 1 0 0 (le_refl _) (by norm_num) (by norm_num)
    (by simp) (by norm_num) hD (by intro t _; simp)
  simp only [hamiltonian_identity_stationary, Matrix.one_mul, ht, Complex.one_re,
    intervalIntegral.integral_const, smul_eq_mul, norm_one] at h
  have hg : Clock.sincNormalizer 4 ≤ 6 := by
    have h := Clock.sincMass_normalizer_bound 4 (by decide)
    norm_num at h
    exact h
  norm_num at h
  linarith

#print axioms Clock.sincMass_lower
#print axioms Clock.normalizedSincKernel_integral
#print axioms Clock.normalizedSincKernel_tail
#print axioms hamiltonian_normalized_polynomial_clock_budget

end QuantumAlgorithmResearchTests.DenseHistorySincKernelRegression
