module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExpDetCardBound
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExpPolyLinearInjectivity

@[expose] public section

/-! Two homogeneous determinant certificates jointly detect all real rank
defects. The second one is a fixed linear combination of determinants. -/
open scoped BigOperators Polynomial
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem simultaneous_vandermonde_nonzero {n : ℕ} (a : Fin n → Fin n → ℂ)
    (ha : ∀ i, a i i ≠ 0) : ∃ z : ℂ, ∀ i, (∑ j, a i j * z^(j:ℕ)) ≠ 0 := by
  classical
  let p (i : Fin n) : Polynomial ℂ := ∑ j : Fin n, Polynomial.C (a i j) * Polynomial.X^(j:ℕ)
  have hp (i : Fin n) : p i ≠ 0 := by
    intro hz
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff (i:ℕ)) hz
    simp [p, Polynomial.finsetSum_coeff] at hc
    have hiv (j : Fin n) : ((i:ℕ) = (j:ℕ)) ↔ i=j := Fin.val_inj
    simp_rw [hiv] at hc
    exact ha i (by simpa using hc)
  have hfin : (⋃ i : Fin n, {z : ℂ | Polynomial.IsRoot (p i) z}).Finite :=
    Set.finite_iUnion fun i => Polynomial.finite_setOf_isRoot (hp i)
  obtain ⟨z,hz⟩ := hfin.exists_notMem
  refine ⟨z, fun i he => hz (Set.mem_iUnion.mpr ⟨i,?_⟩)⟩
  simpa [Polynomial.IsRoot, p, Polynomial.eval_finsetSum] using he

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F]

private theorem left_det_zero_of_not_injective (T : E →ₗ[ℂ] F) (L : F →ₗ[ℂ] E)
    (h : ¬ Function.Injective T) : LinearMap.det (L.comp T) = 0 := by
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hk
  exact h fun _ _ he => (LinearMap.ker_eq_bot.mp hk) (congrArg L he)

/-- When an anchored determinant has finitely many real zeros, a second
fixed linear combination of left determinants removes all its false
positives. No rank condition at a false positive is an external input. -/
theorem exact_pair_of_finite_certificate {τ : Type*} (T : τ → E →ₗ[ℂ] F)
    (L : F →ₗ[ℂ] E) (hfin : {t | LinearMap.det (L.comp (T t)) = 0}.Finite) :
    ∃ (k : ℕ) (B : Fin k → F →ₗ[ℂ] E) (z : ℂ), ∀ t,
      ¬ Function.Injective (T t) ↔ LinearMap.det (L.comp (T t)) = 0 ∧
        (∑ j : Fin k, LinearMap.det ((B j).comp (T t)) * z^(j:ℕ)) = 0 := by
  classical
  let S := {t | LinearMap.det (L.comp (T t)) = 0 ∧ Function.Injective (T t)}
  have hs : S.Finite := hfin.subset (fun _ ht => ht.1)
  letI := hs.fintype
  let k := Fintype.card S
  let e : Fin k ≃ S := (Fintype.equivFin S).symm
  have hb (i : Fin k) : ∃ B : F →ₗ[ℂ] E, B.comp (T (e i).val) = LinearMap.id :=
    (T (e i).val).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (e i).property.2)
  choose B hB using hb
  obtain ⟨z,hz⟩ := simultaneous_vandermonde_nonzero (fun i j => LinearMap.det
    ((B j).comp (T (e i).val))) (fun i => by simp [hB i])
  refine ⟨k,B,z,fun t => ⟨fun h => ⟨left_det_zero_of_not_injective _ _ h,?_⟩,?_⟩⟩
  · simp only [left_det_zero_of_not_injective (T t) _ h, zero_mul, Finset.sum_const_zero]
  · rintro ⟨hL,hz'⟩ hinj
    let q : S := ⟨t,hL,hinj⟩
    have h := hz (e.symm q)
    rw [e.apply_symm_apply] at h
    exact h hz'

/-- Actual homogeneous exponential observation: one real-parameter anchor
produces two joint certificates with no spurious real zeros. Each term is
the determinant of a fixed left composition, hence homogeneous of degree
dim E in the exponential variables. -/
theorem homogeneous_exp_observation_exact_pair {J : Type*} [Fintype J]
    (A : J → E →ₗ[ℂ] F) (b : J → ℝ) (h : Function.Injective (∑ j, A j : E →ₗ[ℂ] F)) :
    let T := fun t : ℝ => ∑ j, (Real.exp (b j*t) : ℂ) • A j
    ∃ (L : F →ₗ[ℂ] E) (k : ℕ) (B : Fin k → F →ₗ[ℂ] E) (z : ℂ),
      L.comp (T 0) = LinearMap.id ∧ ∀ t,
        ¬ Function.Injective (T t) ↔ LinearMap.det (L.comp (T t)) = 0 ∧
          (∑ j : Fin k, LinearMap.det ((B j).comp (T t)) * z^(j:ℕ)) = 0 := by
  classical
  let T := fun t : ℝ => ∑ j, (Real.exp (b j*t) : ℂ) • A j
  have h0 : Function.Injective (T 0) := by simpa [T] using h
  obtain ⟨L,hL⟩ := (T 0).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h0)
  have he (t) : expLinearObservation (0 : E →ₗ[ℂ] E) (fun j => L.comp (A j)) b t = L.comp (T t) := by
    apply LinearMap.ext
    intro x
    simp [expLinearObservation, T, LinearMap.sum_apply]
  have hpin : Function.Injective (expLinearObservation (0 : E →ₗ[ℂ] E)
      (fun j => L.comp (A j)) b 0) := by
    rw [he 0, hL]; exact Function.injective_id
  have hfin := finite_bad_expLinearObservation (0 : E →ₗ[ℂ] E) (fun j => L.comp (A j)) b hpin
  have hd : {t | LinearMap.det (L.comp (T t)) = 0}.Finite := hfin.subset (fun t ht => by
    change _ = 0 at ht
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at ht
    change ¬ Function.Injective _
    intro hgood
    apply ht
    apply LinearMap.ker_eq_bot.mpr
    rwa [← he t])
  obtain ⟨k,B,z,hz⟩ := exact_pair_of_finite_certificate T L hd
  exact ⟨L,k,B,z,hL,hz⟩

#print axioms homogeneous_exp_observation_exact_pair
end QuantumAlgorithmResearch.GibbsParentHamiltonian
