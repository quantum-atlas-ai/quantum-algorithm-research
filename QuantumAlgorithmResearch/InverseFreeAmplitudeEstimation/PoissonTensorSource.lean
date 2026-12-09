import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonFiniteSource
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! # One fixed finite table of hidden phases

Independent coordinates are sampled once. Both monomials below read the same
whole table, so repeated visits to a coordinate remain coherent. The identity
is a finite Gram calculation, not a claimed compilation of adaptive programs.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

/-- Complex product expectation from the existing real finite product law. -/
theorem finite_phase_product_expectation {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (n : ℕ) (g : Fin n → X → ℂ) :
    (∑ ω : Fin n → X, (p.probOf ω : ℂ)*∏ k, g k (ω k)) =
      ∏ k, ∑ j, (p.prob j : ℂ)*g k j := by
  have he (ω : Fin n → X) :
      (p.probOf ω : ℂ)*∏ k, g k (ω k) =
      ∏ k, (p.prob (ω k) : ℂ)*g k (ω k) := by
    simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf, Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [he]
  exact (Finset.prod_univ_sum
    (t := fun _ : Fin n => (Finset.univ : Finset X))
    (f := fun k j => (p.prob j : ℂ)*g k j)).symm

/-- The same finite one-coordinate source works for every number of coordinates. -/
theorem poisson_finite_table (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      ∀ (n : ℕ) (a b : Fin n → ℕ),
        (∀ k, a k ≤ N+1) → (∀ k, b k ≤ N+1) →
        (∑ ω : Fin n → Fin (N+2), (p.probOf ω : ℂ)*
          star (∏ k, z (ω k)^a k)*(∏ k, z (ω k)^b k)) =
          ∏ k, (s:ℂ)^(a k-b k+(b k-a k)) := by
  obtain ⟨p,z,hz,hm⟩ := poisson_finite_source N s hs
  refine ⟨p,z,hz,?_⟩
  intro n a b ha hb
  have he (ω : Fin n → Fin (N+2)) :
      (p.probOf ω : ℂ)*star (∏ k, z (ω k)^a k)*(∏ k, z (ω k)^b k) =
      (p.probOf ω : ℂ)*∏ k, (star (z (ω k)^a k)*z (ω k)^b k) := by
    simp only [star_prod, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [he]
  rw [finite_phase_product_expectation p n
    (fun k j => star (z j^a k)*z j^b k)]
  exact Finset.prod_congr rfl fun k _ => by
    simpa only [mul_assoc] using hm (a k) (b k) (ha k) (hb k)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
