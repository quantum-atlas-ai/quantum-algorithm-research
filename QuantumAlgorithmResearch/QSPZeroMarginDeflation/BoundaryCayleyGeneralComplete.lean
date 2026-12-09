import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyGeneralModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyClassification
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleComplete
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationComplete
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySquare
set_option backward.isDefEq.respectTransparency false
/-! Actual source-only dispatch is total on all original bounded zero-margin
quadratic inputs. Mathematical classification is used only in this proof;
no gcd, individual root, successful run or factor is a program input. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Complete frozen General G4: the original input promise alone gives an
actual tagged finite result for every target, with no gcd-degree-one restriction. -/
theorem boundary_cayley_general_complete_certificate :
    ∀ p : BoundaryCayleyInput, 0 < p.denominator →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
      (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) →
      ∀ s : ℕ, ∃ r : BoundaryCayleyGeneralResult, boundaryCayleyGeneralRun p s = some r := by
  intro p hD hb hm s
  rcases boundary_cayley_classification_certificate p hD hb hm with hpole | hsquare | hlinear
  · have h4 := (boundary_cayley_known_pole_source_certificate p hpole).1
    obtain ⟨k, hk⟩ := boundary_cayley_known_pole_complete_certificate p hpole s
    exact ⟨.known k, by simp only [boundaryCayleyGeneralRun, if_pos h4, hk, Option.map_some]⟩
  · have h4 : (boundaryCayleyDefect p).c4 ≠ 0 := ne_of_gt hsquare.1
    have hrec : boundaryCayleyRecognize p =
        some (boundaryCayleyCandidate (boundaryCayleyDefect p)) :=
      (boundary_cayley_recognize_eq_some_iff p _).2 ⟨hD, rfl, hsquare⟩
    refine ⟨.whole (boundaryCayleyFiniteBuild p (boundaryCayleyCandidate (boundaryCayleyDefect p)) s), ?_⟩
    simp only [boundaryCayleyGeneralRun, if_neg h4, hrec]
  · have h4 : (boundaryCayleyDefect p).c4 ≠ 0 := ne_of_gt hlinear.2.1
    cases hrec : boundaryCayleyRecognize p with
    | some b =>
      refine ⟨.whole (boundaryCayleyFiniteBuild p b s), ?_⟩
      simp only [boundaryCayleyGeneralRun, if_neg h4, hrec]
    | none =>
      obtain ⟨t, ht⟩ := boundary_cayley_rotation_complete_certificate p hlinear hb s
      exact ⟨.linear t, by simp only [boundaryCayleyGeneralRun, if_neg h4, hrec, ht, Option.map_some]⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
