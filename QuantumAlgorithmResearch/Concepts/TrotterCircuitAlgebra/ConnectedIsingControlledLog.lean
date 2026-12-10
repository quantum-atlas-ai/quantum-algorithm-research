module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingSpectralLog
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingComplexifiedNorm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

@[expose] public section
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
/-! Controlled real skew logarithms for the actual real orthogonal action. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Polynomial
open scoped BigOperators Polynomial Matrix.Norms.L2Operator ComplexOrder

/- The bundle uses the existing L2 matrix norm, star, completeness and algebra;
it adds no matrix property or alternate norm. Its registration stays local. -/
local instance complexParticleCStar (n : ℕ) : CStarAlgebra (ComplexParticle n) where

local instance complexParticleCFC (n : ℕ) :
    ContinuousFunctionalCalculus ℂ (ComplexParticle n) IsStarNormal :=
  (inferInstance : IsometricContinuousFunctionalCalculus ℂ (ComplexParticle n)
    IsStarNormal).toContinuousFunctionalCalculus

theorem complexification_unitary {n : ℕ} (E : SingleParticle n)
    (hE : Eᵀ * E = 1) : E.map Complex.ofReal ∈ Matrix.unitaryGroup (MajoranaIndex n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hs : (E.map Complex.ofReal)ᴴ = Eᵀ.map Complex.ofReal := by
    ext p q
    simp [Matrix.conjTranspose_apply]
  change (E.map Complex.ofReal)ᴴ * E.map Complex.ofReal = 1
  rw [hs]
  have h := congrArg (Complex.ofRealHom.mapMatrix : SingleParticle n →+* ComplexParticle n) hE
  simpa only [map_mul, map_one] using! h

theorem spectrum_sub_one_norm_le {n : ℕ} (A : ComplexParticle n) (z : ℂ)
    (hz : z ∈ spectrum ℂ A) : ‖z-1‖ ≤ ‖A-1‖ := by
  haveI : Nonempty (MajoranaIndex n) := by
    by_contra hn
    haveI : IsEmpty (MajoranaIndex n) := not_nonempty_iff.mp hn
    haveI : Subsingleton (ComplexParticle n) := inferInstance
    simp at hz
  have hs := spectrum.sub_singleton_eq A (1 : ℂ)
  simp only [map_one] at hs
  have hm : z-1 ∈ spectrum ℂ (A-1) := by
    rw [← hs]
    exact Set.sub_mem_sub hz (by simp)
  exact spectrum.norm_le_norm_of_mem hm

theorem complexification_sub_one_norm {n : ℕ} (E : SingleParticle n) :
    ‖E.map Complex.ofReal - 1‖ = ‖E-1‖ := by
  have h : (E-1).map Complex.ofReal = E.map Complex.ofReal - 1 := by
    have hh := map_sub (Complex.ofRealHom.mapMatrix : SingleParticle n →+* ComplexParticle n) E 1
    simpa only [map_one] using! hh
  rw [← h, complexified_norm_eq]

theorem exists_real_polynomial_log_on_spectrum {n : ℕ} (E : SingleParticle n)
    (hsmall : ‖E-1‖ ≤ 1/2) :
    ∃ q : ℝ[X], ∀ z ∈ spectrum ℂ (E.map Complex.ofReal),
      q.eval₂ Complex.ofRealHom z = Complex.log z := by
  classical
  let A := E.map Complex.ofReal
  have hre (z : ℂ) (hz : z ∈ spectrum ℂ A) : 0 < z.re := by
    have hb := spectrum_sub_one_norm_le A z hz
    rw [complexification_sub_one_norm E] at hb
    have hr := (neg_le_abs (z-1).re).trans (Complex.abs_re_le_norm (z-1))
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith
  let s0 := A.finite_spectrum.toFinset
  let s := s0 ∪ s0.image star
  have hs (z : ℂ) (hz : z ∈ s) : star z ∈ s := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_union_left _ (by simpa only [star_star] using! hw)
  have hsre (z : ℂ) (hz : z ∈ s) : 0 < z.re := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hre z (by simpa [s0] using! hz)
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      simpa only [Complex.star_def, Complex.conj_re] using! hre w (by simpa [s0] using! hw)
  obtain ⟨q,hq⟩ := exists_real_log_interpolating_polynomial s hs (by
    intro z hz hh
    have hn := (Complex.arg_eq_pi_iff.mp hh).1
    linarith [hsre z hz])
  refine ⟨q, ?_⟩
  intro z hz
  exact hq z (Finset.mem_union_left _ (by simpa [s0] using! hz))

/-- The actual finite functional calculus is the complexification of a real matrix. -/
theorem exists_real_cfc_log {n : ℕ} (E : SingleParticle n)
    (hE : Eᵀ*E = 1) (hsmall : ‖E-1‖ ≤ 1/2) :
    ∃ K : SingleParticle n, K.map Complex.ofReal = cfc Complex.log (E.map Complex.ofReal) := by
  let A := E.map Complex.ofReal
  letI : IsStarNormal A := isStarNormal_of_mem_unitary (complexification_unitary E hE)
  obtain ⟨q,hq⟩ := exists_real_polynomial_log_on_spectrum E hsmall
  refine ⟨Polynomial.aeval E q, ?_⟩
  rw [complexification_aeval, ← cfc_polynomial (q.map Complex.ofRealHom) A]
  apply cfc_congr
  intro z hz
  simpa only [Polynomial.eval_map] using! hq z hz

theorem cfc_unitary_log_antiHermitian {n : ℕ} (A : ComplexParticle n)
    [_nonemptyIndex : Nonempty (MajoranaIndex n)]
    (hA : A ∈ Matrix.unitaryGroup (MajoranaIndex n) ℂ) :
    (cfc Complex.log A)ᴴ = -(cfc Complex.log A) := by
  letI : IsStarNormal A := isStarNormal_of_mem_unitary hA
  change star (cfc Complex.log A) = -(cfc Complex.log A)
  rw [← cfc_star, ← cfc_neg]
  apply cfc_congr
  intro z hz
  apply Complex.ext <;> simp [Complex.log_re, spectrum.norm_eq_one_of_unitary hA hz]

theorem exp_cfc_unitary_log {n : ℕ} (A : ComplexParticle n)
    [_nonemptyIndex : Nonempty (MajoranaIndex n)]
    (hA : A ∈ Matrix.unitaryGroup (MajoranaIndex n) ℂ) (hsmall : ‖A-1‖ < 2) :
    NormedSpace.exp (cfc Complex.log A) = A := by
  letI : IsStarNormal A := isStarNormal_of_mem_unitary hA
  have hs : spectrum ℂ A ⊆ Complex.slitPlane :=
    (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two hA).mpr hsmall
  have hf : ContinuousOn Complex.log (spectrum ℂ A) :=
    continuousOn_id.clog (fun z hz => hs hz)
  calc
    _ = cfc Complex.exp (cfc Complex.log A) :=
      (CFC.complex_exp_eq_normedSpace_exp (a := cfc Complex.log A)).symm
    _ = cfc (fun z => Complex.exp (Complex.log z)) A :=
      (cfc_comp' Complex.exp Complex.log A Complex.continuous_exp.continuousOn hf).symm
    _ = A := by
      conv_rhs => rw [← cfc_id' ℂ A]
      apply cfc_congr
      intro z hz
      exact Complex.exp_log (Complex.slitPlane_ne_zero (hs hz))

theorem norm_cfc_log_le {n : ℕ} (A : ComplexParticle n) (hsmall : ‖A-1‖ ≤ 1/2) :
    ‖cfc Complex.log A‖ ≤ (3/2 : ℝ) * ‖A-1‖ := by
  apply norm_cfc_le (by positivity)
  intro z hz
  have hb := spectrum_sub_one_norm_le A z hz
  have hl := Complex.norm_log_one_add_half_le_self (hb.trans hsmall)
  rw [show 1+(z-1)=z by ring] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem norm_cfc_log_remainder_le {n : ℕ} (A : ComplexParticle n)
    [_nonemptyIndex : Nonempty (MajoranaIndex n)] (hA : A ∈ Matrix.unitaryGroup (MajoranaIndex n) ℂ)
    (hsmall : ‖A-1‖ ≤ 1/2) :
    ‖cfc Complex.log A - (A-1)‖ ≤ ‖A-1‖^2 * (1-‖A-1‖)⁻¹ / 2 := by
  letI : IsStarNormal A := isStarNormal_of_mem_unitary hA
  have hs : spectrum ℂ A ⊆ Complex.slitPlane :=
    (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two hA).mpr (by linarith)
  have hf : ContinuousOn Complex.log (spectrum ℂ A) :=
    continuousOn_id.clog (fun z hz => hs hz)
  have he : cfc (fun z => Complex.log z - (z-1)) A = cfc Complex.log A - (A-1) := by
    rw [cfc_sub Complex.log (fun z => z-1) A hf, cfc_sub (fun z => z) (fun _ => 1) A,
      cfc_id' ℂ A, cfc_const (1 : ℂ) A, map_one]
  rw [← he]
  apply norm_cfc_le (div_nonneg (mul_nonneg (sq_nonneg _)
    (inv_nonneg.mpr (by linarith))) (by norm_num))
  intro z hz
  have hb := spectrum_sub_one_norm_le A z hz
  have hr : ‖z-1‖ < 1 := by linarith
  have hl := Complex.norm_log_one_add_sub_self_le hr
  rw [show 1+(z-1)=z by ring] at hl
  apply hl.trans
  have hinv : (1-‖z-1‖)⁻¹ ≤ (1-‖A-1‖)⁻¹ :=
    (inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith)
  have hsq : ‖z-1‖^2 ≤ ‖A-1‖^2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb
  exact div_le_div_of_nonneg_right
    (mul_le_mul hsq hinv (inv_nonneg.mpr (by linarith)) (sq_nonneg _)) (by norm_num)

/-- Construct a controlled real skew logarithm of the actual orthogonal action.
No canonical frame, spectrum, logarithm, or determinant certificate is supplied. -/
theorem exists_controlled_real_skew_log {n : ℕ} (E : SingleParticle n)
    (hE : Eᵀ*E = 1) (hsmall : ‖E-1‖ ≤ 1/2) :
    ∃ K : SingleParticle n, IsSkew K ∧ NormedSpace.exp K = E ∧
      ‖K‖ ≤ (3/2 : ℝ)*‖E-1‖ ∧
      ‖K-(E-1)‖ ≤ ‖E-1‖^2 * (1-‖E-1‖)⁻¹ / 2 := by
  by_cases hn : n=0
  · subst n
    have he : E = 1 := Subsingleton.elim _ _
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · intro p q; exact Fin.elim0 p.1
    · simp [he]
    · simp [he]
    · simp [he]
  haveI : Nonempty (MajoranaIndex n) := ⟨(⟨0,Nat.pos_of_ne_zero hn⟩,false)⟩
  let A := E.map Complex.ofReal
  have hA := complexification_unitary E hE
  obtain ⟨K,hK⟩ := exists_real_cfc_log E hE hsmall
  have hk : IsSkew K := by
    have hh : (K.map Complex.ofReal)ᴴ = -(K.map Complex.ofReal) := by
      rw [hK]
      exact cfc_unitary_log_antiHermitian A hA
    intro p q
    have h := congrArg (fun B : ComplexParticle n => B q p) hh
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply,
      Complex.star_def, Complex.conj_ofReal] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using! h)
  have hnear : ‖A-1‖ ≤ 1/2 := by rwa [complexification_sub_one_norm E]
  have hexp : NormedSpace.exp K = E := by
    let f : SingleParticle n →ₐ[ℝ] ComplexParticle n := (Algebra.ofId ℝ ℂ).mapMatrix
    have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
    apply Matrix.map_injective Complex.ofReal_injective
    change f (NormedSpace.exp K) = f E
    calc
      _ = NormedSpace.exp (f K) := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f hf K
        (by simp [NormedSpace.expSeries_radius_eq_top])
      _ = f E := by
        change NormedSpace.exp (K.map Complex.ofReal) = A
        rw [hK]
        exact exp_cfc_unitary_log A hA (by linarith)
  have hnorm := norm_cfc_log_le A hnear
  rw [← hK, complexified_norm_eq, complexification_sub_one_norm E] at hnorm
  have hrem := norm_cfc_log_remainder_le A hA hnear
  have hmap : (K-(E-1)).map Complex.ofReal = cfc Complex.log A - (A-1) := by
    have h := map_sub (Complex.ofRealHom.mapMatrix : SingleParticle n →+* ComplexParticle n) K (E-1)
    have he := map_sub (Complex.ofRealHom.mapMatrix : SingleParticle n →+* ComplexParticle n) E 1
    change (K-(E-1)).map Complex.ofReal = K.map Complex.ofReal - (E-1).map Complex.ofReal at h
    have he' : (E-1).map Complex.ofReal = A-1 := by simpa only [map_one] using! he
    rw [h, he', hK]
  rw [← hmap, complexified_norm_eq, complexification_sub_one_norm E] at hrem
  exact ⟨K,hk,hexp,hnorm,hrem⟩

#print axioms complexification_unitary
#print axioms spectrum_sub_one_norm_le
#print axioms complexification_sub_one_norm
#print axioms exists_real_polynomial_log_on_spectrum
#print axioms exists_real_cfc_log
#print axioms cfc_unitary_log_antiHermitian
#print axioms exp_cfc_unitary_log
#print axioms norm_cfc_log_le
#print axioms norm_cfc_log_remainder_le
#print axioms exists_controlled_real_skew_log
end TrotterConnectedIsingResearch
