module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySquare
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyCircle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The original, unscaled quadratic input and its root-free boundary block.
No exact complementary polynomial or roots are inputs to the recognizer. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

def boundaryCayleyPoint (t : ℝ) : ℂ := ((t : ℂ)-Complex.I)/((t : ℂ)+Complex.I)

private theorem cayleyDen_ne_zero (t : ℝ) : (t : ℂ)+Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

private def cayleyHomRe (p : BoundaryCayleyInput) (t : ℝ) : ℝ :=
  ((p.aRe+p.bRe+p.cRe : ℤ) : ℝ)*t^2 +
    ((2*(p.cIm-p.aIm) : ℤ) : ℝ)*t + ((-p.aRe+p.bRe-p.cRe : ℤ) : ℝ)

private def cayleyHomIm (p : BoundaryCayleyInput) (t : ℝ) : ℝ :=
  ((p.aIm+p.bIm+p.cIm : ℤ) : ℝ)*t^2 +
    ((2*(p.aRe-p.cRe) : ℤ) : ℝ)*t + ((-p.aIm+p.bIm-p.cIm : ℤ) : ℝ)

private theorem cayley_input_homogeneous (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator) (t : ℝ) :
    (p.denominator : ℂ)*((t : ℂ)+Complex.I)^2 *
      (boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t) =
        (cayleyHomRe p t : ℂ) + (cayleyHomIm p t : ℂ)*Complex.I := by
  have hDc : (p.denominator : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  simp only [boundaryCayleyInputPolynomial, eval_mul, eval_C, eval_add, eval_pow, eval_X]
  dsimp only [boundaryCayleyPoint, cayleyHomRe, cayleyHomIm]
  push_cast
  field_simp [hDc, cayleyDen_ne_zero t]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

private theorem cayley_input_norm (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator) (t : ℝ) :
    (p.denominator : ℝ)^2*(t^2+1)^2 *
      ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2 =
        cayleyHomRe p t ^ 2 + cayleyHomIm p t ^ 2 := by
  have h := congrArg Complex.normSq (cayley_input_homogeneous p hD t)
  have ht : Complex.normSq ((t : ℂ)+Complex.I) = t^2+1 := by
    simp [Complex.normSq_apply, pow_two]
  have hr : Complex.normSq ((cayleyHomRe p t : ℂ) +
      (cayleyHomIm p t : ℂ)*Complex.I) =
        cayleyHomRe p t ^ 2 + cayleyHomIm p t ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  simp only [pow_two, Complex.normSq_mul, Complex.normSq_natCast] at h
  rw [ht, hr, ← Complex.sq_norm] at h
  convert h using 1
  ring

private theorem cayley_defect_eval (p : BoundaryCayleyInput) (t : ℝ) :
    (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂
      (Int.castRingHom ℝ) t =
        (p.denominator : ℝ)^2*(t^2+1)^2-
          cayleyHomRe p t ^ 2-cayleyHomIm p t ^ 2 := by
  simp only [boundaryCayleyQuarticPolynomial, boundaryCayleyDefect,
    eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Int.coe_castRingHom]
  dsimp only [cayleyHomRe, cayleyHomIm]
  push_cast
  ring

/-- The actual quartic represents the ORIGINAL defect, without a caller
certificate, on every real Cayley coordinate. -/
theorem boundary_cayley_original_defect (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator) (t : ℝ) :
    (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂
      (Int.castRingHom ℝ) t =
        (p.denominator : ℝ)^2*(t^2+1)^2 *
          (1-‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2) := by
  rw [cayley_defect_eval]
  have hn := cayley_input_norm p hD t
  nlinarith only [hn]

private def cayleyQuadraticValue (b : BoundaryCayleyBlock) (t : ℝ) : ℝ :=
  (b.w : ℝ)+(b.v : ℝ)*t+(b.u : ℝ)*t^2

private theorem cayley_reverse_homogeneous (b : BoundaryCayleyBlock) (t : ℝ) :
    ((t : ℂ)+Complex.I)^2 * (boundaryCayleyReverse b).eval (boundaryCayleyPoint t) =
      -4*(cayleyQuadraticValue b t : ℂ) := by
  simp only [boundaryCayleyReverse, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  dsimp only [boundaryCayleyPoint, cayleyQuadraticValue]
  push_cast
  field_simp [cayleyDen_ne_zero t]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

private theorem cayley_reverse_norm (b : BoundaryCayleyBlock) (t : ℝ) :
    (t^2+1)^2 * ‖(boundaryCayleyReverse b).eval (boundaryCayleyPoint t)‖^2 =
      16*cayleyQuadraticValue b t ^ 2 := by
  have ht : Complex.normSq ((t : ℂ)+Complex.I) = t^2+1 := by
    simp [Complex.normSq_apply, pow_two]
  have hq : Complex.normSq (-4*(cayleyQuadraticValue b t : ℂ)) =
      16*cayleyQuadraticValue b t ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
    ring
  have hright := congrArg Complex.normSq (cayley_reverse_homogeneous b t)
  rw [hq] at hright
  simp only [pow_two, Complex.normSq_mul] at hright
  rw [ht, ← Complex.sq_norm] at hright
  convert hright using 1 <;> ring

private theorem cayley_recognized_defect_coordinate (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (hs : boundaryCayleyRecognize p = some b) (t : ℝ) :
    1024*((boundaryCayleyDefect p).c4 : ℝ)^3*(p.denominator : ℝ)^2 *
        (1-‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2) =
      ‖(boundaryCayleyReverse b).eval (boundaryCayleyPoint t)‖^2 := by
  obtain ⟨hD, hb, htest⟩ := boundary_cayley_recognize_success p b hs
  have hpoly := boundary_cayley_square_identity (boundaryCayleyDefect p) htest
  have he := congrArg (fun f : Polynomial ℤ => f.eval₂ (Int.castRingHom ℝ) t) hpoly
  simp only [eval₂_mul, eval₂_C, eval₂_pow] at he
  rw [boundary_cayley_original_defect p hD t] at he
  have hq : (boundaryCayleyQuadratic (boundaryCayleyCandidate (boundaryCayleyDefect p))).eval₂
      (Int.castRingHom ℝ) t = cayleyQuadraticValue b t := by
    rw [hb]
    simp only [boundaryCayleyQuadratic, eval₂_add, eval₂_mul, eval₂_C,
      eval₂_pow, eval₂_X, Int.coe_castRingHom, cayleyQuadraticValue]
  rw [hq] at he
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat, Int.cast_pow] at he
  have hr := cayley_reverse_norm b t
  have hmul : (t^2+1)^2 *
      (1024*((boundaryCayleyDefect p).c4 : ℝ)^3*(p.denominator : ℝ)^2 *
          (1-‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2) -
        ‖(boundaryCayleyReverse b).eval (boundaryCayleyPoint t)‖^2) = 0 := by
    linear_combination 16*he-hr
  have ht : (t^2+1)^2 ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht)

private theorem cayley_inverse_real (z : ℂ) (hz : ‖z‖ = 1) :
    (Complex.I*(1+z)/(1-z)).im = 0 := by
  have hn : z.re^2+z.im^2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz] at h
    simp only [Complex.normSq_apply, one_pow] at h
    nlinarith only [h]
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add, zero_sub]
  rw [← sub_div]
  rw [show (1+z.re)*(1-z.re)-(-z.im)*(-z.im) = 0 by nlinarith only [hn]]
  simp

private theorem cayley_inverse_point (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    boundaryCayleyPoint (Complex.I*(1+z)/(1-z)).re = z := by
  have hc : (((Complex.I*(1+z)/(1-z)).re : ℝ) : ℂ) = Complex.I*(1+z)/(1-z) := by
    apply Complex.ext
    · rfl
    · simp [cayley_inverse_real z hz]
  rw [boundaryCayleyPoint, hc]
  field_simp [sub_ne_zero.mpr hz1.symm]
  ring

private theorem cayley_original_defect_at_one (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator) :
    (p.denominator : ℝ)^2*(1-‖(boundaryCayleyInputPolynomial p).eval 1‖^2) =
      ((boundaryCayleyDefect p).c4 : ℝ) := by
  have hDc : (p.denominator : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hv : (p.denominator : ℂ)*(boundaryCayleyInputPolynomial p).eval 1 =
      ((p.aRe+p.bRe+p.cRe : ℤ) : ℂ) +
        ((p.aIm+p.bIm+p.cIm : ℤ) : ℂ)*Complex.I := by
    simp only [boundaryCayleyInputPolynomial, eval_mul, eval_C, eval_add,
      eval_pow, eval_X, one_pow, mul_one]
    push_cast
    field_simp [hDc]
    ring
  have he := congrArg Complex.normSq hv
  simp only [Complex.normSq_mul, Complex.normSq_natCast] at he
  rw [← Complex.sq_norm] at he
  have hs : Complex.normSq (((p.aRe+p.bRe+p.cRe : ℤ) : ℂ) +
      ((p.aIm+p.bIm+p.cIm : ℤ) : ℂ)*Complex.I) =
        ((p.aRe+p.bRe+p.cRe : ℤ) : ℝ)^2+((p.aIm+p.bIm+p.cIm : ℤ) : ℝ)^2 := by
    simp [Complex.normSq_apply, pow_two]
  rw [hs] at he
  dsimp only [boundaryCayleyDefect]
  push_cast
  push_cast at he
  nlinarith only [he]

/-- Exact whole-circle defect identity, with the Cayley pole checked directly. -/
theorem boundary_cayley_recognized_defect (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (hs : boundaryCayleyRecognize p = some b)
    (z : ℂ) (hz : ‖z‖ = 1) :
    1024*((boundaryCayleyDefect p).c4 : ℝ)^3*(p.denominator : ℝ)^2 *
        (1-‖(boundaryCayleyInputPolynomial p).eval z‖^2) =
      ‖(boundaryCayleyReverse b).eval z‖^2 := by
  by_cases hz1 : z = 1
  · subst z
    obtain ⟨hD, hb, _⟩ := boundary_cayley_recognize_success p b hs
    have hi := cayley_original_defect_at_one p hD
    have hr : (boundaryCayleyReverse b).eval 1 = -4*(b.u : ℂ) := by
      simp only [boundaryCayleyReverse, eval_add, eval_sub, eval_mul,
        eval_C, eval_pow, eval_X, one_pow, mul_one]
      push_cast
      ring
    rw [hr, norm_mul, mul_pow]
    norm_num
    rw [show (b.u : ℝ) = 8*((boundaryCayleyDefect p).c4 : ℝ)^2 by
      rw [hb]; simp [boundaryCayleyCandidate]]
    linear_combination 1024*((boundaryCayleyDefect p).c4 : ℝ)^3*hi
  · have h := cayley_recognized_defect_coordinate p b hs (Complex.I*(1+z)/(1-z)).re
    simpa only [cayley_inverse_point z hz hz1] using h

/-- Successful finite recognition gives a strictly positive squared scale. -/
theorem boundary_cayley_scale_pos (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock)
    (hs : boundaryCayleyRecognize p = some b) : 0 < boundaryCayleyScaleSq p b := by
  obtain ⟨hD, hb, ht⟩ := boundary_cayley_recognize_success p b hs
  have hA : 0 < ((boundaryCayleyDefect p).c4 : ℝ) := by exact_mod_cast ht.1
  have hu : 0 < (b.u : ℝ) := by
    have := boundary_cayley_candidate_u_pos (boundaryCayleyDefect p) ht
    rw [← hb] at this
    exact_mod_cast this
  have hS : 0 < (boundaryCayleyOriginSq b : ℝ) := by
    have := boundary_cayley_candidate_originSq_pos (boundaryCayleyDefect p) ht
    rw [← hb] at this
    exact_mod_cast this
  unfold boundaryCayleyScaleSq
  positivity

private theorem cayley_normalized_norm (b : BoundaryCayleyBlock) (z : ℂ) :
    ‖(boundaryCayleyNormalized b).eval z‖^2 =
      ‖(boundaryCayleyReverse b).eval z‖^2 / (boundaryCayleyOriginSq b : ℝ) := by
  have h0 : ‖((b.w-b.u : ℤ) : ℂ)+(b.v : ℂ)*Complex.I‖^2 =
      (boundaryCayleyOriginSq b : ℝ) := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, boundaryCayleyOriginSq, pow_two]
  simp only [boundaryCayleyNormalized, eval_mul, eval_C, norm_mul, norm_inv,
    mul_pow, inv_pow]
  rw [h0]
  ring

private theorem cayley_scale_ratio (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock)
    (hs : boundaryCayleyRecognize p = some b) :
    boundaryCayleyScaleSq p b / (boundaryCayleyOriginSq b : ℝ) =
      1/(1024*((boundaryCayleyDefect p).c4 : ℝ)^3*(p.denominator : ℝ)^2) := by
  obtain ⟨hD, hb, ht⟩ := boundary_cayley_recognize_success p b hs
  have hA : ((boundaryCayleyDefect p).c4 : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt ht.1)
  have hDr : (p.denominator : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hS : (boundaryCayleyOriginSq b : ℝ) ≠ 0 := by
    have := boundary_cayley_candidate_originSq_pos (boundaryCayleyDefect p) ht
    rw [← hb] at this
    exact_mod_cast (ne_of_gt this)
  have hu : (b.u : ℝ) = 8*((boundaryCayleyDefect p).c4 : ℝ)^2 := by
    rw [hb]
    simp [boundaryCayleyCandidate]
  unfold boundaryCayleyScaleSq
  rw [hu]
  field_simp [hA, hDr, hS]
  ring

/-- Exact complement of the original input, at every point of the unit circle. -/
theorem boundary_cayley_complement_identity (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (hs : boundaryCayleyRecognize p = some b)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial p).eval z‖^2 +
      ‖(boundaryCayleyComplement p b).eval z‖^2 = 1 := by
  have hscale := boundary_cayley_scale_pos p b hs
  have hn : ‖(boundaryCayleyComplement p b).eval z‖^2 =
      boundaryCayleyScaleSq p b *
        (‖(boundaryCayleyReverse b).eval z‖^2 / (boundaryCayleyOriginSq b : ℝ)) := by
    simp only [boundaryCayleyComplement, eval_mul, eval_C, norm_mul, mul_pow]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (le_of_lt hscale),
      cayley_normalized_norm]
  have hn' : ‖(boundaryCayleyComplement p b).eval z‖^2 =
      (1/(1024*((boundaryCayleyDefect p).c4 : ℝ)^3*(p.denominator : ℝ)^2)) *
        ‖(boundaryCayleyReverse b).eval z‖^2 := by
    rw [hn]
    calc
      _ = (boundaryCayleyScaleSq p b / (boundaryCayleyOriginSq b : ℝ)) *
          ‖(boundaryCayleyReverse b).eval z‖^2 := by ring
      _ = _ := by rw [cayley_scale_ratio p b hs]
  rw [hn']
  have hd := boundary_cayley_recognized_defect p b hs z hz
  obtain ⟨hD, _, ht⟩ := boundary_cayley_recognize_success p b hs
  have hk : 0 < 1024*((boundaryCayleyDefect p).c4 : ℝ)^3*(p.denominator : ℝ)^2 := by
    have hA : 0 < ((boundaryCayleyDefect p).c4 : ℝ) := by exact_mod_cast ht.1
    positivity
  rw [← hd, ← mul_assoc, one_div_mul_cancel (ne_of_gt hk)]
  ring

private theorem cayley_reverse_degree (b : BoundaryCayleyBlock) :
    (boundaryCayleyReverse b).natDegree ≤ 2 := by
  unfold boundaryCayleyReverse
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]
      decide
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

/-- Complete local G4: recognition of a finite integer whole block supplies
an algebraic exact complement, with normalized origin and all roots on the
unit circle. No finite sqrt execution or general root locator is claimed. -/
theorem boundary_cayley_complement_certificate :
    ∀ (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock),
      boundaryCayleyRecognize p = some b →
        0 < boundaryCayleyScaleSq p b ∧
        (boundaryCayleyComplement p b).natDegree ≤ 2 ∧
        ((boundaryCayleyComplement p b).eval 0).im = 0 ∧
        0 < ((boundaryCayleyComplement p b).eval 0).re ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          ‖(boundaryCayleyInputPolynomial p).eval z‖^2 +
            ‖(boundaryCayleyComplement p b).eval z‖^2 = 1) ∧
        (∀ z : ℂ, (boundaryCayleyComplement p b).eval z = 0 → ‖z‖ = 1) := by
  intro p b hs
  obtain ⟨_, hb, ht⟩ := boundary_cayley_recognize_success p b hs
  have hu : 0 < b.u := by
    rw [hb]
    exact boundary_cayley_candidate_u_pos _ ht
  have hdisc : 0 ≤ b.v^2-4*b.u*b.w := by
    rw [hb]
    exact boundary_cayley_candidate_discriminant_nonneg _ ht
  have hS := boundary_cayley_originSq_pos b hu hdisc
  have hscale := boundary_cayley_scale_pos p b hs
  have hz0 := boundary_cayley_normalized_eval_zero b hS
  refine ⟨hscale, ?_, ?_, ?_, boundary_cayley_complement_identity p b hs, ?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_C_mul_le _ _).trans
    exact cayley_reverse_degree b
  · simp [boundaryCayleyComplement, hz0]
  · simpa [boundaryCayleyComplement, hz0] using (Real.sqrt_pos.mpr hscale)
  · intro z hz
    have hsqrt : (Real.sqrt (boundaryCayleyScaleSq p b) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hscale))
    have h0 := boundary_cayley_origin_ne_zero b hS
    simp only [boundaryCayleyComplement, boundaryCayleyNormalized, eval_mul, eval_C] at hz
    have hrev := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hsqrt)).resolve_left
      (inv_ne_zero h0)
    exact boundary_cayley_reverse_root_norm b hu hdisc z hrev

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Public transport of the already-proved coordinate inverse. Earlier
recognition/complement declarations and frozen definitions are unchanged. -/
theorem boundary_cayley_point_inverse (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    boundaryCayleyPoint ((Complex.I*(1+z)/(1-z)).re) = z :=
  cayley_inverse_point z hz hz1

/-- The existing homogeneous norm identity is valid also when u=0. -/
theorem boundary_cayley_reverse_coordinate_norm (b : BoundaryCayleyBlock) (t : ℝ) :
    (t^2+1)^2*‖(boundaryCayleyReverse b).eval (boundaryCayleyPoint t)‖^2 =
      16*((b.w : ℝ)+(b.v : ℝ)*t+(b.u : ℝ)*t^2)^2 :=
  cayley_reverse_norm b t

/-- Direct original-input identity at the omitted point, without dividing
by a Cayley denominator. -/
theorem boundary_cayley_original_defect_one (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator) :
    (p.denominator : ℝ)^2*(1-‖(boundaryCayleyInputPolynomial p).eval 1‖^2) =
      ((boundaryCayleyDefect p).c4 : ℝ) :=
  cayley_original_defect_at_one p hD

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
