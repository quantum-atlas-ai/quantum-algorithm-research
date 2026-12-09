import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-! Exact integer input rotation; only the coordinate is changed, not P's
amplitude. Admissibility is derived from an ACTUAL locator result. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Expose the stored real-coordinate pair as one complex quotient. -/
theorem boundary_cayley_rotation_point_as_div (r : BoundaryCayleyContactResult) :
    boundaryCayleyContactPoint r =
      ((r.etaRe : ℂ)+(r.etaIm : ℂ)*Complex.I)/(r.etaDen : ℂ) := by
  calc
    boundaryCayleyContactPoint r =
        (((r.etaRe : ℝ)/(r.etaDen : ℝ) : ℝ) : ℂ) +
          (((r.etaIm : ℝ)/(r.etaDen : ℝ) : ℝ) : ℂ)*Complex.I :=
      (Complex.re_add_im (boundaryCayleyContactPoint r)).symm
    _ = _ := by push_cast; ring

theorem boundary_cayley_rotation_input_certificate :
    ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
      0 < p.denominator → 0 < r.etaDen →
      (boundaryCayleyRotateInput p r).denominator = p.denominator*r.etaDen^2 ∧
      0 < (boundaryCayleyRotateInput p r).denominator ∧
      boundaryCayleyInputPolynomial (boundaryCayleyRotateInput p r) =
        (boundaryCayleyInputPolynomial p).comp (C (boundaryCayleyContactPoint r)*X) := by
  intro p r hD hE
  refine ⟨rfl,Nat.mul_pos hD (pow_pos hE 2),?_⟩
  have hD0 : (p.denominator : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have hE0 : (r.etaDen : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hE)
  rw [boundary_cayley_rotation_point_as_div]
  apply Polynomial.funext
  intro z
  simp only [boundaryCayleyInputPolynomial, boundaryCayleyRotateInput,
    eval_comp, eval_mul, eval_add, eval_C, eval_pow, eval_X]
  push_cast
  field_simp [hD0,hE0]
  ring_nf
  have hI3 : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  simp only [Complex.I_sq,hI3]
  ring

/-- The exact orientation P(eta*z), suitable for direct source-bound reuse. -/
theorem boundary_cayley_rotation_input_eval (p : BoundaryCayleyInput)
    (r : BoundaryCayleyContactResult) (hD : 0 < p.denominator) (hE : 0 < r.etaDen)
    (z : ℂ) :
    (boundaryCayleyInputPolynomial (boundaryCayleyRotateInput p r)).eval z =
      (boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r*z) := by
  rw [(boundary_cayley_rotation_input_certificate p r hD hE).2.2,eval_comp]
  simp only [eval_mul,eval_C,eval_X]

/-- The known-pole promise is a theorem of the original bound and actual
contact; it is not a new runtime certificate supplied by a caller. -/
theorem boundary_cayley_rotation_known_pole_admissible (p : BoundaryCayleyInput)
    (r : BoundaryCayleyContactResult) (hr : boundaryCayleyContactRun p = some r)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) :
    boundaryCayleyKnownPoleAdmissible (boundaryCayleyRotateInput p r) := by
  obtain ⟨hD,_,_,_,_,hE,hunit,hcontact⟩ := boundary_cayley_rat_contact_soundness_certificate p r hr
  refine ⟨(boundary_cayley_rotation_input_certificate p r hD hE).2.1,?_,?_⟩
  · intro z hz
    rw [boundary_cayley_rotation_input_eval p r hD hE]
    exact hb _ (by rw [norm_mul,hunit,hz]; norm_num)
  · rw [boundary_cayley_rotation_input_eval p r hD hE,mul_one]
    exact hcontact

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
