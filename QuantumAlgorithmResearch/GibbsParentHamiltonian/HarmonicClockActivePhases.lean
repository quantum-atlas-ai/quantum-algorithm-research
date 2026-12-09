import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockLowerBound

/-! Distinct active phases, rather than merely the length of a quadrature list. -/
open MeasureTheory Polynomial
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Phases in the rule having at least one nonzero-weight representative.
Representatives with equal phases are counted only once. -/
noncomputable def harmonicClock_activePhases {s : ℕ} (z : Fin s → Circle) (w : Fin s → ℝ) :
    Finset Circle := by
  classical
  exact (Finset.univ.filter (fun j => w j ≠ 0)).image z

theorem harmonicClock_activePhases_lower_bound {β ω : ℝ} (hβ : 0 < β) (hω : ω ≠ 0)
    (m s : ℕ) (z : Fin s → Circle) (w : Fin s → ℝ)
    (hm : ∀ n : ℕ, n ≤ m →
      (∫ t, (Circle.exp (ω*t) : ℂ)^n ∂physicalConvolvedTimeLaw β) =
        ∑ k, (w k : ℂ) * (z k : ℂ)^n) :
    m+1 ≤ (harmonicClock_activePhases z w).card := by
  classical
  letI := physicalConvolvedTimeLaw_probability hβ
  let T := harmonicClock_activePhases z w
  let p : ℂ[X] := ∏ a ∈ T, (X-C (a:ℂ))
  have hn : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero _
  have hd : p.natDegree = T.card := by simp [p]
  by_contra! hsmall
  have he := harmonicClock_poly_sq_of_moment_match (μ := physicalConvolvedTimeLaw β)
    (fun t => Circle.exp (ω*t)) (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
    m s z w hm p (hd.le.trans (by dsimp [T]; omega))
  have hterm (j : Fin s) : w j * ‖p.eval (z j : ℂ)‖^2 = 0 := by
    by_cases hj : w j = 0
    · simp [hj]
    have hz : z j ∈ T := Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩
    have hp : p.eval (z j : ℂ) = 0 := by
      unfold p
      rw [eval_prod]
      exact Finset.prod_eq_zero hz (by simp)
    simp [hp]
  have hpos := harmonicClock_integral_sq_pos hβ hω p hn
  rw [Finset.sum_eq_zero (fun j _ => hterm j)] at he
  linarith

/-- An optimal rule must have pairwise distinct phases (modulo the period)
and every real weight is nonzero, without assuming positivity of the weights. -/
theorem harmonicClock_optimal_phase_injective {β ω : ℝ} (hβ : 0 < β) (hω : ω ≠ 0)
    (m : ℕ) (z : Fin (m+1) → Circle) (w : Fin (m+1) → ℝ)
    (hm : ∀ n : ℕ, n ≤ m →
      (∫ t, (Circle.exp (ω*t) : ℂ)^n ∂physicalConvolvedTimeLaw β) =
        ∑ k, (w k : ℂ) * (z k : ℂ)^n) :
    Function.Injective z ∧ ∀ j, w j ≠ 0 := by
  classical
  let I := Finset.univ.filter (fun j : Fin (m+1) => w j ≠ 0)
  have hl : m+1 ≤ (I.image z).card := harmonicClock_activePhases_lower_bound hβ hω m _ z w hm
  have hi : (I.image z).card ≤ I.card := Finset.card_image_le
  have hf : I.card ≤ m+1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.filter_subset (fun j : Fin (m+1) => w j ≠ 0) Finset.univ))
  have hiu : I = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    simpa only [Finset.card_univ, Fintype.card_fin] using hl.trans hi
  have hj : Set.InjOn z I := Finset.card_image_iff.mp (le_antisymm hi (by omega))
  rw [hiu] at hj
  exact ⟨fun a b hab => hj (Finset.mem_univ a) (Finset.mem_univ b) hab,
    fun j => (Finset.filter_eq_self.mp hiu) j (Finset.mem_univ j)⟩

#print axioms harmonicClock_optimal_phase_injective
end QuantumAlgorithmResearch.GibbsParentHamiltonian
