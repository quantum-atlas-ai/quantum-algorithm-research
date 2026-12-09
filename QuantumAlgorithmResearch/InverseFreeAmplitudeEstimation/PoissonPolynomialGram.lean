import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonTensorSource
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! # Exact coherent polynomial Gram transport for one hidden table

Both amplitude polynomials use the same sampled table. Arbitrary complex
coefficients preserve off-diagonal interference. No polynomial representation
of an arbitrary adaptive program is silently assumed by this algebraic lemma.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

/-- Finite sesquilinear expansion; no positivity or independence is assumed here. -/
theorem finite_weighted_polynomial_gram {X A : Type} [Fintype X] [Fintype A]
    (p : FinDist X) (f : A → X → ℂ) (K : A → A → ℂ)
    (hK : ∀ i j, ∑ x, (p.prob x : ℂ)*star (f i x)*f j x=K i j)
    (c d : A → ℂ) :
    (∑ x, (p.prob x : ℂ)*star (∑ i, c i*f i x)*(∑ j, d j*f j x)) =
      ∑ i, ∑ j, star (c i)*d j*K i j := by
  calc
    _ = ∑ i, ∑ j, ∑ x,
        (star (c i)*d j)*((p.prob x : ℂ)*star (f i x)*f j x) := by
      conv_rhs => rw [Finset.sum_comm]
      simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, hK]

/-- The produced source preserves all interference terms of bounded multivariate
amplitude polynomials, not merely separate monomial averages. -/
theorem poisson_finite_polynomial_gram (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      ∀ (n m : ℕ) (a : Fin m → Fin n → ℕ),
        (∀ i k, a i k ≤ N+1) → ∀ c d : Fin m → ℂ,
        (∑ ω : Fin n → Fin (N+2), (p.probOf ω : ℂ)*
          star (∑ i, c i*(∏ k, z (ω k)^(a i k)))*
          (∑ j, d j*(∏ k, z (ω k)^(a j k)))) =
          ∑ i, ∑ j, star (c i)*d j*
            (∏ k, (s:ℂ)^(a i k-a j k+(a j k-a i k))) := by
  obtain ⟨p,z,hz,hm⟩ := poisson_finite_table N s hs
  refine ⟨p,z,hz,?_⟩
  intro n m a ha c d
  let q : FinDist (Fin n → Fin (N+2)) :=
    ⟨p.probOf, fun ω => Finset.prod_nonneg (fun k _ => p.nonneg (ω k)), p.sum_probOf n⟩
  exact finite_weighted_polynomial_gram q
    (fun i ω => ∏ k, z (ω k)^(a i k))
    (fun i j => ∏ k, (s:ℂ)^(a i k-a j k+(a j k-a i k)))
    (fun i j => hm n (a i) (a j) (ha i) (ha j)) c d

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
