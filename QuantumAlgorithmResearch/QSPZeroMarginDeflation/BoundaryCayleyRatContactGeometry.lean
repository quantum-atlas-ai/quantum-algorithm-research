module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEuclidModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleClassify
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Geometry of the actual normalized rational contact construction, independently
of the polynomial Euclidean algorithm and its correctness proofs. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Normalization gives a positive contact denominator, including when `b = 0`. -/
theorem boundary_cayley_rat_contact_build_den_pos (g : BoundaryCayleyRatWords) (a b : ℚ) :
    0 < (boundaryCayleyContactBuild g a b).etaDen := by
  have hn := (-a / b).den_pos
  dsimp only [boundaryCayleyContactBuild]
  positivity

private theorem contact_cayley_components (t : ℝ) :
    boundaryCayleyPoint t = ⟨(t^2-1)/(t^2+1), -2*t/(t^2+1)⟩ := by
  apply Complex.ext <;>
    simp [boundaryCayleyPoint, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, pow_two] <;> ring

private theorem contact_natAbs_sq (m : ℤ) : (m.natAbs : ℝ)^2 = (m : ℝ)^2 := by
  have hm : (m.natAbs : ℝ) = |(m : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs m)
  rw [hm, sq_abs]

/-- The stored integer triple interprets exactly as the original Cayley point.
No nonzero assumption on the raw rational denominator is needed. -/
theorem boundary_cayley_rat_contact_build_point (g : BoundaryCayleyRatWords) (a b : ℚ) :
    boundaryCayleyContactPoint (boundaryCayleyContactBuild g a b) =
      boundaryCayleyPoint ((-a / b : ℚ) : ℝ) := by
  let r : ℚ := -a / b
  have hn : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hs : (r.num : ℝ)^2 + (r.den : ℝ)^2 ≠ 0 := by
    have hp : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    positivity
  rw [contact_cayley_components, Rat.cast_def]
  apply Complex.ext <;>
    dsimp only [boundaryCayleyContactPoint, boundaryCayleyContactBuild, r] <;>
    push_cast <;>
    rw [contact_natAbs_sq] <;>
    field_simp [hn, hs]

/-- Consequently, the actual contact point has unit norm. -/
theorem boundary_cayley_rat_contact_build_point_norm (g : BoundaryCayleyRatWords) (a b : ℚ) :
    ‖boundaryCayleyContactPoint (boundaryCayleyContactBuild g a b)‖ = 1 := by
  rw [boundary_cayley_rat_contact_build_point]
  exact boundary_cayley_known_pole_point_norm _

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
