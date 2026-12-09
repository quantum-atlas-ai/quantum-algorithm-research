module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatSource
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatContactGeometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual successful rational source locator returns a genuine unit-circle
contact of the ORIGINAL polynomial. This is success soundness, not unknown
contact completeness, uniqueness, faithful dyadic rotation or a cost bound. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

private theorem rat_contact_run_extract (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult)
    (hrun : boundaryCayleyContactRun p = some r) :
    ∃ a b : ℚ, 0 < p.denominator ∧ 0 < (boundaryCayleyDefect p).c4 ∧ b ≠ 0 ∧
      boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
        (boundaryCayleyRatDerivativeSource p) = some [a,b] ∧
      r = boundaryCayleyContactBuild [a,b] a b := by
  by_cases hp : 0 < p.denominator ∧ 0 < (boundaryCayleyDefect p).c4
  · rw [boundaryCayleyContactRun,if_pos hp] at hrun
    cases hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
        (boundaryCayleyRatDerivativeSource p) with
    | none => rw [hg] at hrun; contradiction
    | some g =>
      rw [hg] at hrun
      cases g with
      | nil => cases hrun
      | cons a as =>
        cases as with
        | nil => cases hrun
        | cons b bs =>
          cases bs with
          | cons c cs => cases hrun
          | nil =>
            dsimp only at hrun
            by_cases hb : b = 0
            · rw [if_pos hb] at hrun
              contradiction
            · rw [if_neg hb] at hrun
              exact ⟨a,b,hp.1,hp.2,hb,rfl,(Option.some.inj hrun).symm⟩
  · rw [boundaryCayleyContactRun,if_neg hp] at hrun
    contradiction

/-- Full G7: the actual packet contains a genuine common root of the source
and derivative, and interprets as an exact unit-circle contact of the same P. -/
theorem boundary_cayley_rat_contact_soundness_certificate :
    ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
      boundaryCayleyContactRun p = some r →
      0 < p.denominator ∧ 0 < (boundaryCayleyDefect p).c4 ∧
      boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
        (boundaryCayleyRatDerivativeSource p) = some r.gcdWords ∧
      (boundaryCayleyRatSourcePolynomial p).eval r.coordinate = 0 ∧
      (boundaryCayleyRatSourcePolynomial p).derivative.eval r.coordinate = 0 ∧
      0 < r.etaDen ∧ ‖boundaryCayleyContactPoint r‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r)‖ = 1 := by
  intro p r hrun
  obtain ⟨a,b,hD,hC,hb,hg,hr⟩ := rat_contact_run_extract p r hrun
  subst r
  have hroot : (boundaryCayleyRatPolynomial [a,b]).eval (-a/b) = 0 := by
    simp only [boundaryCayleyRatPolynomial,eval_add,eval_mul,eval_C,eval_X,mul_zero,add_zero]
    rw [div_mul_cancel₀ _ hb]
    exact add_neg_cancel a
  obtain ⟨_,hcommon,_⟩ := boundary_cayley_rat_euclid_soundness_certificate
    (boundaryCayleyRatSource p) (boundaryCayleyRatDerivativeSource p) [a,b] hg
  have hdiv := (hcommon (boundaryCayleyRatPolynomial [a,b])).mp dvd_rfl
  have hT : (boundaryCayleyRatSourcePolynomial p).eval (-a/b) = 0 := by
    obtain ⟨q,hq⟩ := hdiv.1
    change (boundaryCayleyRatPolynomial (boundaryCayleyRatSource p)).eval (-a/b) = 0
    rw [hq,eval_mul,hroot,zero_mul]
  have hder : (boundaryCayleyRatSourcePolynomial p).derivative.eval (-a/b) = 0 := by
    rw [← boundary_cayley_rat_derivative_source]
    obtain ⟨q,hq⟩ := hdiv.2
    rw [hq,eval_mul,hroot,zero_mul]
  refine ⟨hD,hC,hg,hT,hder,boundary_cayley_rat_contact_build_den_pos [a,b] a b,
    boundary_cayley_rat_contact_build_point_norm [a,b] a b,?_⟩
  rw [boundary_cayley_rat_contact_build_point]
  have hreal : (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂
      (Int.castRingHom ℝ) ((-a/b:ℚ):ℝ) = 0 := by
    rw [← boundary_cayley_rat_source_eval₂_real]
    simpa only [hT,map_zero,Rat.coe_castHom] using
      (Polynomial.eval₂_at_apply (p := boundaryCayleyRatSourcePolynomial p)
        (Rat.castHom ℝ) (-a/b))
  rw [boundary_cayley_original_defect p hD] at hreal
  have hscale : (p.denominator:ℝ)^2 * (((-a/b:ℚ):ℝ)^2+1)^2 ≠ 0 := by positivity
  have hsq := (mul_eq_zero.mp hreal).resolve_left hscale
  have hn := norm_nonneg ((boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint ((-a/b:ℚ):ℝ)))
  nlinarith only [hsq,hn]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
