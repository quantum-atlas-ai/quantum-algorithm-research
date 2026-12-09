import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonPolynomialGram
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockCompression
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false
set_option warningAsError true
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      ∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        ∑ j, (p.prob j : ℂ)*star (z j^a)*z j^b =
          (s:ℂ)^(a-b+(b-a)) :=
  poisson_finite_source N s hs

example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      ∀ (n : ℕ) (a b : Fin n → ℕ),
        (∀ k, a k ≤ N+1) → (∀ k, b k ≤ N+1) →
        (∑ ω : Fin n → Fin (N+2), (p.probOf ω : ℂ)*
          star (∏ k, z (ω k)^a k)*(∏ k, z (ω k)^b k)) =
          ∏ k, (s:ℂ)^(a k-b k+(b k-a k)) :=
  poisson_finite_table N s hs

-- The two endpoint powers include exactly the permitted maximum horizon.
example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∑ j, (p.prob j : ℂ)*star (z j^(N+1))*z j^0)=(s:ℂ)^(N+1) ∧
      (∑ j, (p.prob j : ℂ)*star (z j^(N+1))*z j^(N+1))=1 := by
  obtain ⟨p,z,_,hm⟩ := poisson_finite_source N s hs
  refine ⟨p,z,?_,?_⟩
  · simpa using hm (N+1) 0 le_rfl (Nat.zero_le _)
  · simpa using hm (N+1) (N+1) le_rfl le_rfl

-- A repeated hidden phase is not an independently redrawn phase.
example : ∃ (p : FinDist (Fin 2)) (z : Fin 2 → ℂ),
    (∑ j, (p.prob j : ℂ)*z j)=0 ∧
    (∑ j, (p.prob j : ℂ)*star (z j)*z j)=1 ∧
    star (∑ j, (p.prob j : ℂ)*z j)*(∑ j, (p.prob j : ℂ)*z j)=0 := by
  obtain ⟨p,z,_,hm⟩ := poisson_finite_source 0 0 (by norm_num)
  have hmean : (∑ j, (p.prob j : ℂ)*z j)=0 := by
    simpa using hm 0 1 (by omega) (by omega)
  have hsq : (∑ j, (p.prob j : ℂ)*star (z j)*z j)=1 := by
    simpa using hm 1 1 (by omega) (by omega)
  exact ⟨p,z,hmean,hsq,by rw [hmean]; simp⟩

example (p : FinDist (Fin 2)) (g : Fin 0 → Fin 2 → ℂ) :
    (∑ ω : Fin 0 → Fin 2, (p.probOf ω : ℂ)*∏ k, g k (ω k))=1 := by
  rw [finite_phase_product_expectation]
  simp

#print axioms poisson_finite_source
#print axioms poisson_finite_table

example (N : ℕ) (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) :
    (poissonClock N (-rho)*poissonCounterEmbed N).conjTranspose *
      (poissonClock N rho*poissonCounterEmbed N) =
      (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) -
        (2*(rho:ℂ)^2) • emptyCounterProjector N :=
  poissonClock_safe_cross N rho h0 h1

-- Full-space opposite-sign clocks do have a nonzero off-diagonal boundary term.
example : ((poissonClock 0 (-(3/5))).conjTranspose * poissonClock 0 (3/5)) 0 1
    = (-24/25:ℂ) := by
  have h16 : Real.sqrt (16:ℝ)=4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h25 : Real.sqrt (25:ℝ)=5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [poissonClock, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_succ, h16, h25, map_ofNat]

#print axioms poissonClock_safe_cross

-- Independent entire coherent-polynomial contract; no supplied moment kernel.
example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      ∀ (n m : ℕ) (a : Fin m → Fin n → ℕ),
        (∀ i k, a i k ≤ N+1) → ∀ c d : Fin m → ℂ,
        (∑ ω : Fin n → Fin (N+2), (p.probOf ω : ℂ)*
          star (∑ i, c i*(∏ k, z (ω k)^(a i k)))*
          (∑ j, d j*(∏ k, z (ω k)^(a j k)))) =
          ∑ i, ∑ j, star (c i)*d j*
            (∏ k, (s:ℂ)^(a i k-a j k+(a j k-a i k))) :=
  poisson_finite_polynomial_gram N s hs

#print axioms poisson_finite_polynomial_gram

-- Relative complex coefficients test off-diagonal interference, not only norms.
example : ∃ (p : FinDist (Fin 2)) (z : Fin 2 → ℂ),
    (∑ ω : Fin 1 → Fin 2, (p.probOf ω : ℂ)*
      star (1+Complex.I*z (ω 0))*(1+z (ω 0))) =
      (8/5:ℂ)*(1-Complex.I) := by
  obtain ⟨p,z,_,hm⟩ := poisson_finite_polynomial_gram 0 (3/5) (by norm_num)
  refine ⟨p,z,?_⟩
  have h := hm 1 2 (fun i _ => i.val) (by intro i _; change i.val ≤ 1; omega)
    (fun i => if i.val=0 then 1 else Complex.I) (fun _ => 1)
  simp [Fin.sum_univ_succ, pow_one, pow_zero] at h ⊢
  exact h.trans (by ring)

example (N : ℕ) (s : ℝ) (t : ℕ) (i : Fin (N+2)) (hi : t < i.val) :
    (poissonClock N s ^ t) i 0=0 := poissonClock_power_support N s t i hi

#print axioms poissonClock_power_support
