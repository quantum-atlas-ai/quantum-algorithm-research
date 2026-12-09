import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationComplete
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationRepresentation
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationTransport
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationError
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleSoundness
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ExecutionRemainder
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Soundness for every actual original-coordinate rotation success. The fixed
canonical reference is unscaled; only the actual dyadic output has gamma. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical

private theorem rotation_target_quarter (s : ℕ) :
    1 / (2 : ℝ)^(s+2) = (1 / (2 : ℝ)^s)/4 := by
  rw [pow_add]
  norm_num
  ring

private theorem rotation_target_sixteenth (s : ℕ) :
    1 / (2 : ℝ)^(s+4) = (1 / (2 : ℝ)^s)/16 := by
  rw [pow_add]
  norm_num
  ring

private theorem rotation_norm_cancel (eta : ℂ) (hunit : ‖eta‖ = 1) :
    eta * star eta = 1 ∧ star eta * eta = 1 := by
  have h : eta * star eta = 1 := by
    simpa only [Complex.star_def, hunit, one_pow, Complex.ofReal_one] using Complex.mul_conj' eta
  exact ⟨h, by rw [mul_comm]; exact h⟩

private theorem rotation_decode_eval
    (r : BoundaryCayleyContactResult) (a : GaussianDyadicArray 2) (s : ℕ)
    (hE : 0 < r.etaDen) (z : ℂ) :
    (boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s)).eval z =
      (boundaryCayleyRotationGamma r s : ℂ) *
        (boundaryCayleyArrayPolynomial a).eval (star (boundaryCayleyContactPoint r) * z) := by
  obtain ⟨_, _, _, _, _, _, _, _, hdecode⟩ :=
    boundary_cayley_rotation_output_certificate r a s hE
  rw [hdecode]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, boundaryCayleyRotationPullback,
    Polynomial.eval_comp, Polynomial.eval_X]

private theorem rotation_decode_norm_sq
    (r : BoundaryCayleyContactResult) (a : GaussianDyadicArray 2) (s : ℕ)
    (hE : 0 < r.etaDen) (z : ℂ) :
    ‖(boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s)).eval z‖^2 =
      (boundaryCayleyRotationGamma r s)^2 *
        ‖(boundaryCayleyArrayPolynomial a).eval (star (boundaryCayleyContactPoint r) * z)‖^2 := by
  have hg := (boundary_cayley_rotation_scale_bounds r s hE).2.2.2.1
  rw [rotation_decode_eval r a s hE z, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hg, mul_pow]

private theorem rotation_scaled_error
    (r : BoundaryCayleyContactResult) (s : ℕ) (hE : 0 < r.etaDen)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (herr : |x+y-1| ≤ 1/(2:ℝ)^(s+2)) :
    |x+(boundaryCayleyRotationGamma r s)^2*y-1| ≤ 1/(2:ℝ)^s := by
  obtain ⟨_, _, _, hg, hg1, _, hgap⟩ := boundary_cayley_rotation_scale_bounds r s hE
  have he1 : 1/(2:ℝ)^s ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  have herr' : |x+y-1| ≤ (1/(2:ℝ)^s)/4 := by
    rwa [rotation_target_quarter] at herr
  have hgap' : 1-boundaryCayleyRotationGamma r s ≤ (1/(2:ℝ)^s)/16 := by
    rw [← rotation_target_sixteenth]
    exact hgap.le
  exact boundary_cayley_rotation_scalar_error (1/(2:ℝ)^s) x y
    (boundaryCayleyRotationGamma r s) (by positivity) he1 hx hy hg.le hg1 herr' hgap'

/-- Full frozen G3: every successful execution retains its actual trace and
all original-coordinate canonical, root-profile, normalization and error clauses. -/
theorem boundary_cayley_rotation_soundness_certificate :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyRotationResult),
    boundaryCayleyRotationRun p s = some r →
    let W := boundaryCayleyArrayPolynomial r.output
    boundaryCayleyContactRun p = some r.contact ∧
    boundaryCayleyKnownPoleRun (boundaryCayleyRotateInput p r.contact) (s+2) = some r.rotated ∧
    r.shift = boundaryCayleyRotationShift r.contact s ∧
    r.quotient = boundaryCayleyRotationQuotient r.contact s ∧
    r.output = boundaryCayleyClearRotate r.contact (boundaryCayleyKnownPoleOutput r.rotated) s ∧
    BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyRotationReference p) 2 ∧
    W.natDegree ≤ 2 ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
    (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0) ∧
    (W = 0 ↔ boundaryCayleyRotationReference p = 0) ∧
    W.roots.filter (fun z => ‖z‖ = 1) =
      (boundaryCayleyRotationReference p).roots.filter (fun z => ‖z‖ = 1) ∧
    (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
      S = boundaryCayleyRotationReference p) ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) W z ≤ 1/(2:ℝ)^s) ∧
    0 < r.contact.etaDen ∧ boundaryCayleyContactPoint r.contact ≠ 1 ∧
    ‖boundaryCayleyContactPoint r.contact‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r.contact)‖ = 1 ∧
    W.eval (boundaryCayleyContactPoint r.contact) = 0 ∧
    circleResidual (boundaryCayleyInputPolynomial p) W (boundaryCayleyContactPoint r.contact) = 0 := by
  intro p s result hRun
  obtain ⟨r, k, hr, hk, hresult⟩ := boundary_cayley_rotation_run_extract p s result hRun
  subst result
  obtain ⟨hD, hc4, _, _, _, hE, hunit, hPeta⟩ :=
    boundary_cayley_rat_contact_soundness_certificate p r hr
  obtain ⟨hOldCanon, hOldDegree, hOldShape, hOldZero, hOldRoots, _, hOldError, hOldOne, _⟩ :=
    boundary_cayley_known_pole_soundness_certificate (boundaryCayleyRotateInput p r) (s+2) k hk
  obtain ⟨hCanonTransport, hRootsTransport⟩ := boundary_cayley_rotation_transport_certificate p r hr
  have href : boundaryCayleyRotationReference p = boundaryCayleyRotationPullback r
      (boundaryCayleyKnownPoleReference (boundaryCayleyRotateInput p r)) := by
    simp only [boundaryCayleyRotationReference, hr]
  have hcanon : BoundaryCanonical (boundaryCayleyInputPolynomial p)
      (boundaryCayleyRotationReference p) 2 := by
    rw [href]
    exact hCanonTransport _ hOldCanon
  have hc4R : (0 : ℝ) < ((boundaryCayleyDefect p).c4 : ℝ) := by exact_mod_cast hc4
  have hdefect := boundary_cayley_original_defect_one p hD
  have hRefNe : boundaryCayleyRotationReference p ≠ 0 := by
    intro he
    have hc := hcanon.2.1 1 (by simp)
    simp only [he, Polynomial.eval_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hc
    rw [hc] at hdefect
    nlinarith
  have hOldRefNe : boundaryCayleyKnownPoleReference (boundaryCayleyRotateInput p r) ≠ 0 := by
    intro he
    apply hRefNe
    rw [href, he]
    simp only [boundaryCayleyRotationPullback, zero_comp]
  have hOldNe : boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput k) ≠ 0 := by
    intro he
    exact hOldRefNe (hOldZero.mp he)
  obtain ⟨hOldIm, hOldPos, hOldDisk⟩ := hOldShape.resolve_left hOldNe
  obtain ⟨_, _, _, hg, _, _, _, _, hdecode⟩ :=
    boundary_cayley_rotation_output_certificate r (boundaryCayleyKnownPoleOutput k) s hE
  have hgC : (boundaryCayleyRotationGamma r s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
  have hnorm (z : ℂ) : ‖star (boundaryCayleyContactPoint r) * z‖ = ‖z‖ := by
    rw [norm_mul, norm_star, hunit, one_mul]
  obtain ⟨hcancel, hcancel'⟩ := rotation_norm_cancel _ hunit
  have hdegree : (boundaryCayleyArrayPolynomial
      (boundaryCayleyClearRotate r (boundaryCayleyKnownPoleOutput k) s)).natDegree ≤ 2 := by
    rw [hdecode]
    calc
      _ ≤ (C (boundaryCayleyRotationGamma r s : ℂ)).natDegree +
          (boundaryCayleyRotationPullback r
            (boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput k))).natDegree := natDegree_mul_le
      _ = (boundaryCayleyRotationPullback r
            (boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput k))).natDegree := by simp
      _ ≤ 2 := boundary_cayley_rotation_pullback_natDegree_le _ _ hOldDegree
  have him : ((boundaryCayleyArrayPolynomial
      (boundaryCayleyClearRotate r (boundaryCayleyKnownPoleOutput k) s)).eval 0).im = 0 := by
    rw [rotation_decode_eval r _ s hE]
    simp only [mul_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hOldIm,
      mul_zero, zero_mul, add_zero]
  have hpos : 0 < ((boundaryCayleyArrayPolynomial
      (boundaryCayleyClearRotate r (boundaryCayleyKnownPoleOutput k) s)).eval 0).re := by
    rw [rotation_decode_eval r _ s hE]
    simpa only [mul_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using mul_pos hg hOldPos
  have hdisk : ∀ z : ℂ, ‖z‖ < 1 → (boundaryCayleyArrayPolynomial
      (boundaryCayleyClearRotate r (boundaryCayleyKnownPoleOutput k) s)).eval z ≠ 0 := by
    intro z hz
    rw [rotation_decode_eval r _ s hE]
    exact mul_ne_zero hgC (hOldDisk _ (by rwa [hnorm]))
  have hWNe : boundaryCayleyArrayPolynomial
      (boundaryCayleyClearRotate r (boundaryCayleyKnownPoleOutput k) s) ≠ 0 := by
    intro he
    simp only [he, Polynomial.eval_zero, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos
  have hnonpole : boundaryCayleyContactPoint r ≠ 1 := by
    intro he
    rw [he] at hPeta
    rw [hPeta] at hdefect
    nlinarith
  have hetaZero : (boundaryCayleyArrayPolynomial
      (boundaryCayleyClearRotate r (boundaryCayleyKnownPoleOutput k) s)).eval
        (boundaryCayleyContactPoint r) = 0 := by
    rw [rotation_decode_eval r _ s hE, hcancel', hOldOne, mul_zero]
  refine ⟨hr, hk, rfl, rfl, rfl, hcanon, hdegree, him, hpos, hdisk,
    iff_of_false hWNe hRefNe, ?_, ?_, ?_, hE, hnonpole, hunit, hPeta, hetaZero, ?_⟩
  · rw [href]
    exact hRootsTransport _ _ s hOldRoots
  · intro S hS
    exact Qatlib.Concepts.LaurentPolys.BoundaryCanon.boundaryCanonical_unique
      (boundaryCayleyInputPolynomial p) (boundaryCayleyRotationReference p) S 2 hcanon hS
  · intro z hz
    have hOld := hOldError (star (boundaryCayleyContactPoint r) * z) (by rwa [hnorm])
    have hinput := boundary_cayley_rotation_input_eval p r hD hE
      (star (boundaryCayleyContactPoint r) * z)
    rw [← mul_assoc, hcancel, one_mul] at hinput
    simp only [circleResidual, hinput] at hOld
    simp only [circleResidual, rotation_decode_norm_sq r _ s hE]
    exact rotation_scaled_error r s hE _ _ (sq_nonneg _) (sq_nonneg _) hOld
  · simp only [circleResidual, hetaZero, norm_zero, hPeta, one_pow, zero_pow (by decide : 2 ≠ 0),
      add_zero, sub_self, abs_zero]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
