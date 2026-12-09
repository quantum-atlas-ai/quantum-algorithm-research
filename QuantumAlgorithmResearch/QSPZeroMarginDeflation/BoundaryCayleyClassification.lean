import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyQuarticClassify
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearCircle
set_option backward.isDefEq.respectTransparency false
/-! Original bounded zero-margin degree-two inputs are covered by the three
existing source classes. This is mathematical class coverage, not a new runtime
selector, root oracle, canonical multiplicity claim or fee theorem. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical

theorem boundary_cayley_classification_certificate :
    ∀ p : BoundaryCayleyInput, 0 < p.denominator →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
    (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) →
    boundaryCayleyKnownPoleAdmissible p ∨
      boundaryCayleySquareTest (boundaryCayleyDefect p) ∨ boundaryCayleyLinearSourcePromise p := by
  intro p hD hb hm
  have hdef := boundary_cayley_original_defect_one p hD
  have hb1 := hb 1 (by simp)
  have hgap : 0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval 1‖^2 := by
    nlinarith [norm_nonneg ((boundaryCayleyInputPolynomial p).eval 1)]
  have hcR : (0 : ℝ) ≤ ((boundaryCayleyDefect p).c4 : ℝ) := by
    rw [← hdef]
    exact mul_nonneg (sq_nonneg _) hgap
  have hc : 0 ≤ (boundaryCayleyDefect p).c4 := by exact_mod_cast hcR
  by_cases hc0 : (boundaryCayleyDefect p).c4 = 0
  · left
    refine ⟨hD,hb,?_⟩
    have hDR : (0 : ℝ) < (p.denominator : ℝ) := by exact_mod_cast hD
    have he : (p.denominator : ℝ)^2 *
        (1-‖(boundaryCayleyInputPolynomial p).eval 1‖^2) = 0 := by
      simpa only [hc0, Int.cast_zero] using hdef
    have hg := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (ne_of_gt hDR))
    nlinarith [norm_nonneg ((boundaryCayleyInputPolynomial p).eval 1)]
  · have hcpos : 0 < (boundaryCayleyDefect p).c4 := lt_of_le_of_ne hc (Ne.symm hc0)
    obtain ⟨z,hz,hp⟩ := hm
    obtain ⟨r,_,hr,_⟩ := boundary_cayley_linear_contact_real_common_root p hD hcpos hb z hz hp
    have hnonneg (x : ℝ) : 0 ≤
        (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂ (Int.castRingHom ℝ) x := by
      rw [← boundary_cayley_rat_source_eval₂_real]
      exact boundary_cayley_linear_source_nonneg p hD hb x
    have hroot : ∃ x : ℝ,
        (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂ (Int.castRingHom ℝ) x = 0 := by
      refine ⟨r,?_⟩
      rw [← boundary_cayley_rat_source_eval₂_real]
      exact hr
    rcases boundary_cayley_quartic_classification_certificate
      (boundaryCayleyDefect p) hcpos hnonneg hroot with hs | hg
    · exact Or.inr (Or.inl hs)
    · right
      right
      refine ⟨hD,hcpos,?_⟩
      simpa only [boundaryCayleySourceGCD, boundary_cayley_rat_source_polynomial] using hg

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
