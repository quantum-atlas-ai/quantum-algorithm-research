module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite positive spectral quadrature for complex isometries. -/

noncomputable section
open scoped ComplexConjugate
open Module Module.End
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.UnitaryMomentRule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

private theorem eigen_norm (U : E →ₗᵢ[ℂ] E) {μ : ℂ}
    (hμ : HasEigenvalue U.toLinearMap μ) : ‖μ‖ = 1 := by
  obtain ⟨v, hv, hne⟩ := hμ.exists_hasEigenvector
  have he : U v = μ • v := mem_eigenspace_iff.mp hv
  have h := U.norm_map v
  rw [he, norm_smul] at h
  exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hne)) (by simpa using h)

private theorem ortho (U : E →ₗᵢ[ℂ] E) :
    OrthogonalFamily ℂ (fun μ : Eigenvalues U.toLinearMap => eigenspace U.toLinearMap μ)
      (fun μ => (eigenspace U.toLinearMap μ).subtypeₗᵢ) := by
  rintro μ ν hne ⟨v, hv⟩ ⟨w, hw⟩
  change ⟪v, w⟫ = 0
  have hμ : ‖μ.val‖ = 1 := eigen_norm U μ.property
  have he : U v = μ.val • v := mem_eigenspace_iff.mp hv
  have hf : U w = ν.val • w := mem_eigenspace_iff.mp hw
  have h := U.inner_map_map v w
  rw [he, hf, inner_smul_left, inner_smul_right] at h
  have hnorm : μ.val * conj μ.val = 1 := by
    rw [Complex.mul_conj', hμ]; norm_num
  by_contra hzero
  apply hne
  apply Subtype.ext
  apply mul_right_cancel₀ hzero
  calc
    μ.val * ⟪v,w⟫ = μ.val * (conj μ.val * (ν.val * ⟪v,w⟫)) := by rw [h]
    _ = ν.val * ⟪v,w⟫ := by rw [← mul_assoc, hnorm, one_mul]

private theorem invariant (U : E →ₗᵢ[ℂ] E) ⦃v : E⦄
    (hv : v ∈ (⨆ μ : ℂ, eigenspace U.toLinearMap μ)ᗮ) :
    U v ∈ (⨆ μ : ℂ, eigenspace U.toLinearMap μ)ᗮ := by
  rw [← Submodule.iInf_orthogonal] at hv ⊢
  refine U.toLinearMap.iInf_invariant
    (p := fun μ : ℂ => (eigenspace U.toLinearMap μ)ᗮ) ?_ v hv
  intro μ x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro w hw
  have hw' : U w = μ • w := mem_eigenspace_iff.mp hw
  have h := U.inner_map_map w x
  rw [hw', inner_smul_left, hx w hw] at h
  by_cases hμ : μ = 0
  · have hz : w = 0 := U.injective (by simpa [hμ] using hw')
    simp [hz]
  · exact (mul_eq_zero.mp h).resolve_left (by simpa using hμ)

variable [FiniteDimensional ℂ E]

/-- Every finite-dimensional complex linear isometry has an orthonormal eigenbasis. -/
theorem exists_eigenbasis (U : E →ₗᵢ[ℂ] E) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (lam : Fin (finrank ℂ E) → ℂ),
      (∀ i, ‖lam i‖ = 1) ∧ ∀ i, U (b i) = lam i • b i := by
  classical
  let T := U.toLinearMap
  let P : Submodule ℂ E := (⨆ μ : ℂ, eigenspace T μ)ᗮ
  have hinv : ∀ ⦃v⦄, v ∈ P → T v ∈ P := invariant U
  have hbot : P = ⊥ := by
    by_contra hn
    have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hn
    obtain ⟨μ, he⟩ := Module.End.exists_eigenvalue (T.restrict hinv)
    apply he
    apply eigenspace_restrict_eq_bot hinv
    exact ((Submodule.isOrtho_orthogonal_right _).mono_left
      (le_iSup (fun μ : ℂ => eigenspace T μ) μ)).disjoint
  have hbot' : (⨆ μ : Eigenvalues T, eigenspace T μ)ᗮ = ⊥ := by
    change (⨆ μ : {μ // eigenspace T μ ≠ ⊥}, eigenspace T μ)ᗮ = ⊥
    rw [iSup_ne_bot_subtype]
    exact hbot
  have ho := ortho U
  have hi := ho.isInternal_iff.mpr hbot'
  refine ⟨hi.subordinateOrthonormalBasis rfl ho,
    fun i => (hi.subordinateOrthonormalBasisIndex rfl i ho).val, ?_, ?_⟩
  · intro i
    exact eigen_norm U (hi.subordinateOrthonormalBasisIndex rfl i ho).property
  · intro i
    exact mem_eigenspace_iff.mp (hi.subordinateOrthonormalBasis_subordinate rfl i ho)


/-- The spectral support has at most `finrank ℂ E` nodes. Only strictly positive
weights are retained, and the same nodes integrate *every* nonnegative power. -/
theorem spectral_moments (U : E →ₗᵢ[ℂ] E) (v : E) (hv : ‖v‖ = 1) :
    ∃ (S : Finset (Fin (finrank ℂ E))) (w : Fin (finrank ℂ E) → ℝ)
        (θ : Fin (finrank ℂ E) → ℝ),
      (∀ i ∈ S, 0 < w i) ∧ (∑ i ∈ S, w i) = 1 ∧
        ∀ k : ℕ, ⟪v, (U.toLinearMap ^ k) v⟫ =
          ∑ i ∈ S, (w i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) ^ k := by
  classical
  obtain ⟨b, lam, hlam, he⟩ := exists_eigenbasis U
  let w := fun i => ‖⟪b i, v⟫‖ ^ 2
  let S := Finset.univ.filter fun i => 0 < w i
  have hout {i} (hi : i ∉ S) : w i = 0 := by
    have hwi : 0 ≤ w i := sq_nonneg _
    exact le_antisymm (by simpa [S] using hi) hwi
  have hphase (i) : Complex.exp ((Complex.arg (lam i) : ℂ) * Complex.I) = lam i := by
    simpa [hlam i] using Complex.norm_mul_exp_arg_mul_I (lam i)
  have hpow (k : ℕ) (i) : (U.toLinearMap ^ k) (b i) = lam i ^ k • b i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        LinearIsometry.coe_toLinearMap, he, smul_smul, pow_succ]
  refine ⟨S, w, fun i => Complex.arg (lam i), ?_, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · calc
      ∑ i ∈ S, w i = ∑ i, w i := Finset.sum_subset (Finset.subset_univ S)
        (fun i _ hi => hout hi)
      _ = 1 := by simpa [w, hv] using b.sum_sq_norm_inner_right v
  · intro k
    calc
      ⟪v, (U.toLinearMap ^ k) v⟫ =
          ∑ i, ⟪v, (U.toLinearMap ^ k) (⟪b i, v⟫ • b i)⟫ := by
            rw [← inner_sum, ← map_sum, b.sum_repr']
      _ = ∑ i, (w i : ℂ) * Complex.exp ((Complex.arg (lam i) : ℂ) * Complex.I) ^ k := by
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul, hpow, inner_smul_right, inner_smul_right, hphase]
            change _ = ((‖⟪b i, v⟫‖ ^ 2 : ℝ) : ℂ) * _
            rw [Complex.ofReal_pow, ← Complex.mul_conj', inner_conj_symm]
            ring
      _ = _ := (Finset.sum_subset (Finset.subset_univ S)
        (fun i _ hi => by simp [hout hi])).symm


/-- Combining equal phases gives a rule on a set of distinct real angles, with its
cardinality bounded by the dimension even when the spectrum has multiplicities. -/
theorem distinct_spectral_moments (U : E →ₗᵢ[ℂ] E) (v : E) (hv : ‖v‖ = 1) :
    ∃ (A : Finset ℝ) (q : ℝ → ℝ), A.card ≤ finrank ℂ E ∧
      (∀ a ∈ A, 0 < q a) ∧ (∑ a ∈ A, q a) = 1 ∧
      ∀ k : ℕ, ⟪v, (U.toLinearMap ^ k) v⟫ =
        ∑ a ∈ A, (q a : ℂ) * Complex.exp ((a : ℂ) * Complex.I) ^ k := by
  classical
  obtain ⟨S, w, θ, hpos, hmass, hmoment⟩ := spectral_moments U v hv
  let q := fun a => ∑ i ∈ S with θ i = a, w i
  refine ⟨S.image θ, q, Finset.card_image_le.trans (by simpa using S.card_le_univ),
    ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.sum_pos (fun j hj => hpos j (Finset.mem_filter.mp hj).1)
      ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  · exact (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem θ) w).trans hmass
  · intro k
    rw [hmoment]
    symm
    apply Finset.sum_image'
    intro i _
    dsimp only [q]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])

end QuantumAlgorithmResearch.GibbsParentHamiltonian.UnitaryMomentRule
