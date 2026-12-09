import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedClockDensity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite isometric dilation for the first m positive moments. -/
open MeasureTheory Set Module
open scoped BigOperators ComplexConjugate
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Equal shift Grams on a finite list give a global isometry sending each
of its first m members to the next. Dependencies in the list are allowed. -/
theorem harmonicClock_gram_dilation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {m : ℕ} (v : Fin (m+1) → E)
    (hG : ∀ i j : Fin m, inner ℂ (v i.succ) (v j.succ) =
      inner ℂ (v i.castSucc) (v j.castSucc)) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ i : Fin m, U (v i.castSucc) = v i.succ := by
  classical
  let A := Fintype.linearCombination ℂ (fun i : Fin m => v i.castSucc)
  let B := Fintype.linearCombination ℂ (fun i : Fin m => v i.succ)
  have hn (x : Fin m → ℂ) : ‖B x‖ = ‖A x‖ := by
    have he : inner ℂ (B x) (B x) = inner ℂ (A x) (A x) := by
      simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hG]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
    norm_cast at he
    nlinarith [norm_nonneg (A x), norm_nonneg (B x)]
  have hfactor (x y : Fin m → ℂ) (h : A x = A y) : B x = B y := by
    have he := hn (x-y)
    rw [map_sub, map_sub, h, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at he
    exact he
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hrg (x : LinearMap.range A) : A (g x) = (x:E) :=
    congrArg Subtype.val (LinearMap.congr_fun hg x)
  let L : LinearMap.range A →ₗᵢ[ℂ] E :=
    { toLinearMap := B.comp g
      norm_map' := fun x => (hn (g x)).trans (by rw [hrg]; rfl) }
  refine ⟨L.extend, fun i => ?_⟩
  let x : Fin m → ℂ := Pi.single i (1:ℂ)
  have ha : A x = v i.castSucc := by simp [A, x]
  have hb : B x = v i.succ := by simp [B, x]
  have he := L.extend_apply (A.rangeRestrict x)
  change L.extend (A x) = B (g (A.rangeRestrict x)) at he
  rw [← ha, he, ← hb]
  exact hfactor _ _ (hrg _)

/-- The Hilbert space spanned by the first m+1 terms of a sequence. -/
def harmonicClock_orbitSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℕ → H) (m : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ (range (fun i : Fin (m+1) => a i))

instance harmonicClock_orbitSpace_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℕ → H) (m : ℕ) : FiniteDimensional ℂ (harmonicClock_orbitSpace a m) := by
  unfold harmonicClock_orbitSpace
  exact Module.Finite.span_of_finite ℂ (Set.finite_range _)

theorem harmonicClock_orbitSpace_dim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℕ → H) (m : ℕ) : Module.finrank ℂ (harmonicClock_orbitSpace a m) ≤ m+1 := by
  simpa only [harmonicClock_orbitSpace, Set.finrank, Fintype.card_fin] using!
    (finrank_range_le_card (R := ℂ) (fun i : Fin (m+1) => a i))

/-- The finite dilation agrees with the first m matrix coefficients of the
possibly infinite-dimensional orbit. Its space has dimension at most m+1. -/
theorem harmonicClock_finite_orbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℕ → H) (m : ℕ) (ha : ‖a 0‖ = 1)
    (hG : ∀ i j : ℕ, i < m → j < m →
      inner ℂ (a (i+1)) (a (j+1)) = inner ℂ (a i) (a j)) :
    ∃ (U : harmonicClock_orbitSpace a m →ₗᵢ[ℂ] harmonicClock_orbitSpace a m)
      (v : harmonicClock_orbitSpace a m), ‖v‖ = 1 ∧ ∀ k : ℕ, k ≤ m →
        inner ℂ v ((U.toLinearMap ^ k) v) = inner ℂ (a 0) (a k) := by
  let b := fun i : Fin (m+1) => (⟨a i, Submodule.subset_span
    (Set.mem_range_self i)⟩ : harmonicClock_orbitSpace a m)
  obtain ⟨U, hU⟩ := harmonicClock_gram_dilation b (fun i j => hG i j i.isLt j.isLt)
  refine ⟨U, b 0, ha, ?_⟩
  have hpow : ∀ k (hk : k ≤ m), (U.toLinearMap ^ k) (b 0) =
      b (⟨k, by omega⟩ : Fin (m+1)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Module.End.mul_apply, ih (by omega)]
      exact hU ⟨k, by omega⟩
  intro k hk
  rw [hpow k hk]
  rfl

#print axioms harmonicClock_finite_orbit

private theorem harmonicClock_phase_memLp (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ω : ℝ) (n : ℕ) :
    MemLp (fun t : ℝ => (Circle.exp (ω*t) : ℂ)^n) 2 μ :=
  MemLp.of_bound ((continuous_subtype_val.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id))).pow n).aestronglyMeasurable
    1 (ae_of_all _ fun t => by simp only [norm_pow, Circle.norm_coe, one_pow, le_refl])

/-- The genuine L² monomial, not a moment variable. -/
noncomputable def harmonicClock_phaseLp (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : ℝ)
    (n : ℕ) : Lp ℂ 2 μ := (harmonicClock_phase_memLp μ ω n).toLp _

private theorem harmonicClock_phase_inner (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : ℝ)
    (i j : ℕ) :
    inner ℂ (harmonicClock_phaseLp μ ω i) (harmonicClock_phaseLp μ ω j) =
      ∫ t : ℝ, (Circle.exp (ω*t) : ℂ)^j * conj ((Circle.exp (ω*t) : ℂ)^i) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(harmonicClock_phase_memLp μ ω i).coeFn_toLp,
    (harmonicClock_phase_memLp μ ω j).coeFn_toLp] with t hi hj
  simp only [harmonicClock_phaseLp, RCLike.inner_apply, hi, hj]

/-- Finite-dimensional isometric realization of genuine circle moments of any
probability measure on time. The true Gibbs clock hence needs no temperature
or support input for the upper construction beyond its normalization. -/
theorem harmonicClock_moment_dilation (μ : Measure ℝ) [IsProbabilityMeasure μ] (ω : ℝ) (m : ℕ) :
    ∃ (U : harmonicClock_orbitSpace (harmonicClock_phaseLp μ ω) m →ₗᵢ[ℂ]
      harmonicClock_orbitSpace (harmonicClock_phaseLp μ ω) m)
      (v : harmonicClock_orbitSpace (harmonicClock_phaseLp μ ω) m), ‖v‖ = 1 ∧
      ∀ k : ℕ, k ≤ m → inner ℂ v ((U.toLinearMap ^ k) v) =
          ∫ t, (Circle.exp (ω*t) : ℂ)^k ∂μ := by
  have h0 (k : ℕ) : inner ℂ (harmonicClock_phaseLp μ ω 0) (harmonicClock_phaseLp μ ω k) =
      ∫ t, (Circle.exp (ω*t) : ℂ)^k ∂μ := by
    rw [harmonicClock_phase_inner]
    simp only [pow_zero, map_one, mul_one]
  have hn : ‖harmonicClock_phaseLp μ ω 0‖ = 1 := by
    have he := h0 0
    rw [inner_self_eq_norm_sq_to_K] at he
    simp only [pow_zero, integral_const, probReal_univ, one_smul] at he
    change (Complex.ofReal ‖harmonicClock_phaseLp μ ω 0‖)^2 = 1 at he
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.ofReal_inj] at he
    nlinarith [norm_nonneg (harmonicClock_phaseLp μ ω 0)]
  have hshift (i j : ℕ) : inner ℂ (harmonicClock_phaseLp μ ω (i+1))
      (harmonicClock_phaseLp μ ω (j+1)) =
      inner ℂ (harmonicClock_phaseLp μ ω i) (harmonicClock_phaseLp μ ω j) := by
    simp only [harmonicClock_phase_inner]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    let z := Circle.exp (ω*t)
    have hz : (z:ℂ)*conj (z:ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; rfl
    change (z:ℂ)^(j+1) * conj ((z:ℂ)^(i+1)) = _
    rw [pow_succ, pow_succ, map_mul]
    calc
      _ = (z:ℂ)^j * conj ((z:ℂ)^i) * ((z:ℂ)*conj (z:ℂ)) := by ring
      _ = _ := by rw [hz, mul_one]
  obtain ⟨U, v, hv, h⟩ := harmonicClock_finite_orbit (harmonicClock_phaseLp μ ω) m hn
    (fun i j _ _ => hshift i j)
  exact ⟨U, v, hv, fun k hk => (h k hk).trans (h0 k)⟩

/-- Actual dimensionless Gaussian--sech clock realization, for every β>0. The
frequency may include the physical scaling β. -/
theorem physicalHarmonicClock_moment_dilation {β : ℝ} (hβ : 0 < β) (ω : ℝ) (m : ℕ) :
    letI := physicalConvolvedTimeLaw_probability hβ
    let K := harmonicClock_orbitSpace (harmonicClock_phaseLp (physicalConvolvedTimeLaw β) ω) m
    Module.finrank ℂ K ≤ m+1 ∧ ∃ (U : K →ₗᵢ[ℂ] K) (v : K), ‖v‖ = 1 ∧
      ∀ k : ℕ, k ≤ m → inner ℂ v ((U.toLinearMap ^ k) v) =
        ∫ t, (Circle.exp (ω*t) : ℂ)^k ∂physicalConvolvedTimeLaw β := by
  letI := physicalConvolvedTimeLaw_probability hβ
  exact ⟨harmonicClock_orbitSpace_dim _ _, harmonicClock_moment_dilation _ _ _⟩

#print axioms physicalHarmonicClock_moment_dilation

end QuantumAlgorithmResearch.GibbsParentHamiltonian
