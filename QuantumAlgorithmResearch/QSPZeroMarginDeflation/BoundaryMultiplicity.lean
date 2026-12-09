module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileGap
public import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2

@[expose] public section

open Qatlib.Concepts.NativeNumerics.NlfftPipeline

/-! # Exact boundary multiplicity of the cleared quadratic residual

The ordinary polynomial obtained by clearing the two negative Laurent powers
has exactly one unit-circle zero.  Its root at one has multiplicity exactly two,
proved by an explicit factorization whose remaining factor is nonzero there.
No root list, multiplicity certificate, or additional shared model is supplied.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial Qatlib

private theorem profileInput_conjRev_two (a : ℝ) :
    conjRevN 2 (profileInput a) =
      C (1 / 2 : ℂ) * (C ((1 - a : ℝ) : ℂ) + C (a : ℂ) * X + X ^ 2) := by
  have hX : (X : Polynomial ℂ).reflect 2 = X := by
    simpa [Polynomial.revAt_le] using (Polynomial.reflect_monomial (R := ℂ) 2 1)
  have hrev : Polynomial.revAt 2 2 = 0 := by rw [Polynomial.revAt_le le_rfl]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Complex.conj_ofReal (1 / 2 : ℝ))
  simp only [conjRevN, profileInput, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
    hhalf, Complex.conj_ofReal]
  simp only [Polynomial.reflect_C_mul, Polynomial.reflect_add, Polynomial.reflect_one,
    hX, Polynomial.reflect_monomial, hrev, pow_zero, mul_one]
  ring

private theorem profileInput_cleared_factorization (a : ℝ) :
    (X ^ 2 : Polynomial ℂ) - profileInput a * conjRevN 2 (profileInput a) =
      -((X - C (1 : ℂ)) ^ 2) *
        (C ((((1 - a) / 4 : ℝ) : ℂ)) * X ^ 2 +
         C ((((2 - a ^ 2) / 4 : ℝ) : ℂ)) * X +
         C ((((1 - a) / 4 : ℝ) : ℂ))) := by
  rw [profileInput_conjRev_two]
  apply Polynomial.funext
  intro z
  simp only [profileInput, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
    eval_neg, eval_add, eval_one]
  push_cast
  ring

/-- The complete expanded G9 contract: explicit factorization, multiplicity two,
and exclusion of every other unit-circle zero of the actual cleared residual. -/
theorem profile_boundary_multiplicity :
    ∀ a : ℝ, 0 < a → a < 1 →
      let D : Polynomial ℂ := X ^ 2 - profileInput a * conjRevN 2 (profileInput a)
      D = -(X - C (1 : ℂ)) ^ 2 *
        (C ((((1 - a) / 4 : ℝ) : ℂ)) * X ^ 2 +
         C ((((2 - a ^ 2) / 4 : ℝ) : ℂ)) * X +
         C ((((1 - a) / 4 : ℝ) : ℂ))) ∧
      D.rootMultiplicity (1 : ℂ) = 2 ∧
      (∀ z : ℂ, ‖z‖ = 1 → (D.eval z = 0 ↔ z = 1)) := by
  intro a ha ha1
  let D : Polynomial ℂ := X ^ 2 - profileInput a * conjRevN 2 (profileInput a)
  let K : Polynomial ℂ :=
    C ((((1 - a) / 4 : ℝ) : ℂ)) * X ^ 2 +
    C ((((2 - a ^ 2) / 4 : ℝ) : ℂ)) * X + C ((((1 - a) / 4 : ℝ) : ℂ))
  have hgeom := profile_gap_obstruction.1 a ha ha1
  have hfactor : D = -((X - C (1 : ℂ)) ^ 2) * K :=
    profileInput_cleared_factorization a
  have hKone : K.eval 1 = ((profileValue a 1 : ℝ) : ℂ) := by
    simp only [K, profileValue, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      Complex.one_re]
    push_cast
    ring
  have hpositive : 0 < profileValue a 1 := (hgeom.2 1 (by simp)).2.2.1
  have hKone_ne : K.eval 1 ≠ 0 := by
    rw [hKone]
    exact_mod_cast (ne_of_gt hpositive)
  have hKne : K ≠ 0 := by
    intro hzero
    apply hKone_ne
    simp [hzero]
  have hnegKne : -K ≠ 0 := neg_ne_zero.mpr hKne
  have hnotroot : ¬(-K).IsRoot (1 : ℂ) := by
    change (-K).eval 1 ≠ 0
    rw [eval_neg]
    exact neg_ne_zero.mpr hKone_ne
  have hmul : D = (-K) * (X - C (1 : ℂ)) ^ 2 := by
    rw [hfactor]
    ring
  have hmult : D.rootMultiplicity (1 : ℂ) = 2 := by
    rw [hmul, Polynomial.rootMultiplicity_mul_X_sub_C_pow hnegKne,
      Polynomial.rootMultiplicity_eq_zero hnotroot, zero_add]
  change D = -((X - C (1 : ℂ)) ^ 2) * K ∧
    D.rootMultiplicity (1 : ℂ) = 2 ∧
    (∀ z : ℂ, ‖z‖ = 1 → (D.eval z = 0 ↔ z = 1))
  refine ⟨hfactor, hmult, ?_⟩
  intro z hz
  have hcircle : D.eval z = z ^ 2 * (1 - ((‖(profileInput a).eval z‖ ^ 2 : ℝ) : ℂ)) := by
    dsimp only [D]
    rw [eval_sub, eval_pow, eval_X, eval_mul,
      conjRevN_eval_circle 2 (profileInput a) hgeom.1 z hz, starRingEnd_apply]
    have hn : (profileInput a).eval z * star ((profileInput a).eval z) =
        ((‖(profileInput a).eval z‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      z ^ 2 - (profileInput a).eval z *
          (z ^ 2 * star ((profileInput a).eval z)) =
        z ^ 2 * (1 - (profileInput a).eval z * star ((profileInput a).eval z)) := by ring
      _ = _ := by rw [hn]
  constructor
  · intro hzero
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have hpzero : 1 - ((‖(profileInput a).eval z‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [hcircle] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hz0)
    have hsq : ‖(profileInput a).eval z‖ ^ 2 = 1 := by
      exact_mod_cast (sub_eq_zero.mp hpzero).symm
    have hnorm : ‖(profileInput a).eval z‖ = 1 := by
      nlinarith [norm_nonneg ((profileInput a).eval z)]
    exact (hgeom.2 z hz).2.1.mp hnorm
  · intro hz1
    have hnorm : ‖(profileInput a).eval z‖ = 1 := (hgeom.2 z hz).2.1.mpr hz1
    rw [hcircle, hnorm]
    norm_num

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
