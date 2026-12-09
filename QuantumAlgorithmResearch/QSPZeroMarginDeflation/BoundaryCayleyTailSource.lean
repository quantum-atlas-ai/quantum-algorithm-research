module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailExact
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEndpoint
public import Qatlib.Concepts.LaurentPolys.BoundaryCanon.DeflatedSchwarzAndFilterComp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The actual strict-tail source packet fixes an exact comparison for the
ORIGINAL input. Its affine tail may be constant; its outer roots are not
asserted to lie on the circle or to survive coefficient rounding exactly. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

private theorem tail_homogeneous (a : BoundaryCayleyTailPacket) (t : ℝ) :
    ((t:ℂ)+Complex.I)^2*(boundaryCayleyTailComplement a).eval (boundaryCayleyPoint t) =
      2*Complex.I*(((boundaryCayleyTailAlpha a:ℂ)+boundaryCayleyTailBeta a)*(t:ℂ)+
        Complex.I*((boundaryCayleyTailAlpha a:ℂ)-boundaryCayleyTailBeta a)) := by
  have hden : (t:ℂ)+Complex.I ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
  simp only [boundaryCayleyTailComplement, boundaryCayleyStrictTail, eval_mul,
    eval_sub, eval_one, eval_X, eval_add, eval_C]
  dsimp only [boundaryCayleyPoint]
  field_simp [hden]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem tail_coordinate_norm (a : BoundaryCayleyTailPacket) (t : ℝ) :
    (t^2+1)^2*‖(boundaryCayleyTailComplement a).eval (boundaryCayleyPoint t)‖^2 =
      4*‖((boundaryCayleyTailAlpha a:ℂ)+boundaryCayleyTailBeta a)*(t:ℂ)+
        Complex.I*((boundaryCayleyTailAlpha a:ℂ)-boundaryCayleyTailBeta a)‖^2 := by
  have h := congrArg Complex.normSq (tail_homogeneous a t)
  have hden : Complex.normSq ((t:ℂ)+Complex.I) = t^2+1 := by
    simp [Complex.normSq_apply, pow_two]
  have hq : Complex.normSq (2*Complex.I*
      (((boundaryCayleyTailAlpha a:ℂ)+boundaryCayleyTailBeta a)*(t:ℂ)+
        Complex.I*((boundaryCayleyTailAlpha a:ℂ)-boundaryCayleyTailBeta a))) =
      4*‖((boundaryCayleyTailAlpha a:ℂ)+boundaryCayleyTailBeta a)*(t:ℂ)+
        Complex.I*((boundaryCayleyTailAlpha a:ℂ)-boundaryCayleyTailBeta a)‖^2 := by
    rw [Complex.normSq_mul, show Complex.normSq (2*Complex.I) = 4 by norm_num,
      ← Complex.sq_norm]
  rw [hq] at h
  simp only [pow_two, Complex.normSq_mul] at h
  rw [hden, ← Complex.sq_norm] at h
  convert h using 1 <;> ring

private theorem tail_linear_norm (a : BoundaryCayleyTailPacket) (t : ℝ) :
    ‖((boundaryCayleyTailAlpha a:ℂ)+boundaryCayleyTailBeta a)*(t:ℂ)+
      Complex.I*((boundaryCayleyTailAlpha a:ℂ)-boundaryCayleyTailBeta a)‖^2 =
      (boundaryCayleyTailAlpha a^2+‖boundaryCayleyTailBeta a‖^2+
        2*boundaryCayleyTailAlpha a*(boundaryCayleyTailBeta a).re)*t^2+
      4*boundaryCayleyTailAlpha a*(boundaryCayleyTailBeta a).im*t+
      (boundaryCayleyTailAlpha a^2+‖boundaryCayleyTailBeta a‖^2-
        2*boundaryCayleyTailAlpha a*(boundaryCayleyTailBeta a).re) := by
  simp only [Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Exact scalar coefficients recover the whole positive quadratic profile,
with the source linear coefficient carrying the positive-i-L convention. -/
theorem boundary_cayley_tail_coordinate_profile (a : BoundaryCayleyTailPacket)
    (hv : boundaryCayleyTailValid a) (t : ℝ) :
    (a.denominator:ℝ)^2*4*
        ‖((boundaryCayleyTailAlpha a:ℂ)+boundaryCayleyTailBeta a)*(t:ℂ)+
          Complex.I*((boundaryCayleyTailAlpha a:ℂ)-boundaryCayleyTailBeta a)‖^2 =
      (a.quadratic:ℝ)*t^2+(a.linear:ℝ)*t+(a.constant:ℝ) := by
  have hD : (0:ℝ) < a.denominator := by exact_mod_cast hv.1
  have hsum : (boundaryCayleyTailAlpha a^2+‖boundaryCayleyTailBeta a‖^2)*
      (8*(a.denominator:ℝ)^2) = (a.quadratic:ℝ)+(a.constant:ℝ) := by
    have hh := (eq_div_iff (by positivity : 8*(a.denominator:ℝ)^2 ≠ 0)).1
      (boundary_cayley_tail_alpha_beta_sum_sq a hv)
    simpa only [boundaryCayleyTailSum, Int.cast_add] using hh
  have hre : (16*(a.denominator:ℝ)^2*boundaryCayleyTailAlpha a)*
      (boundaryCayleyTailBeta a).re = (a.quadratic:ℝ)-(a.constant:ℝ) := by
    simpa only [boundaryCayleyTailDiff, Int.cast_sub] using boundary_cayley_tail_alpha_beta_re a hv
  have him := boundary_cayley_tail_alpha_beta_im a hv
  rw [tail_linear_norm]
  linear_combination ((t^2+1)/2)*hsum+((t^2-1)/2)*hre+t*him

private theorem tail_source_quartic (p : BoundaryCayleyInput)
    (a : BoundaryCayleyTailPacket) (hs : boundaryCayleyTailRecognize p = some a) (t : ℝ) :
    (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂ (Int.castRingHom ℝ) t =
      (a.quadratic:ℝ)*t^2+(a.linear:ℝ)*t+(a.constant:ℝ) := by
  obtain ⟨rfl, _, h4, h3, _, _, _⟩ := boundary_cayley_tail_recognize_certificate p a hs
  simp only [boundaryCayleyTailPacketOf, boundaryCayleyQuarticPolynomial,
    eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Int.coe_castRingHom,
    h4, h3, Int.cast_zero, zero_mul, add_zero]
  ring

private theorem tail_original_coordinate (p : BoundaryCayleyInput)
    (a : BoundaryCayleyTailPacket) (hs : boundaryCayleyTailRecognize p = some a) (t : ℝ) :
    ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2+
      ‖(boundaryCayleyTailComplement a).eval (boundaryCayleyPoint t)‖^2 = 1 := by
  obtain ⟨ha, hD, _, _, hv, _, _⟩ := boundary_cayley_tail_recognize_certificate p a hs
  have hDa : a.denominator = p.denominator := by rw [ha]; rfl
  have hp := boundary_cayley_original_defect p hD t
  have hpoly := tail_source_quartic p a hs t
  have hprofile := boundary_cayley_tail_coordinate_profile a hv t
  rw [hDa] at hprofile
  have hnorm := tail_coordinate_norm a t
  have he : ((p.denominator:ℝ)^2*(t^2+1)^2)*
      (‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2+
        ‖(boundaryCayleyTailComplement a).eval (boundaryCayleyPoint t)‖^2-1) = 0 := by
    linear_combination hp-hpoly+hprofile+(p.denominator:ℝ)^2*hnorm
  have hDr : (0:ℝ) < p.denominator := by exact_mod_cast hD
  have hnz : (p.denominator:ℝ)^2*(t^2+1)^2 ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hnz)

/-- The exact comparison complements the ORIGINAL input at every circle point,
including z=1, checked without dividing by a vanishing Cayley coordinate. -/
theorem boundary_cayley_tail_complement_identity (p : BoundaryCayleyInput)
    (a : BoundaryCayleyTailPacket) (hs : boundaryCayleyTailRecognize p = some a)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial p).eval z‖^2+
      ‖(boundaryCayleyTailComplement a).eval z‖^2 = 1 := by
  by_cases hz1 : z = 1
  · subst z
    obtain ⟨_, hD, h4, _, _, _, _⟩ := boundary_cayley_tail_recognize_certificate p a hs
    have hp := boundary_cayley_original_defect_one p hD
    rw [h4, Int.cast_zero] at hp
    have hDr : (p.denominator:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
    have hp0 : 1-‖(boundaryCayleyInputPolynomial p).eval 1‖^2 = 0 :=
      (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hDr)
    simp only [boundaryCayleyTailComplement, eval_mul, eval_sub, eval_one, eval_X,
      sub_self, zero_mul, norm_zero]
    linarith only [hp0]
  · have hh := tail_original_coordinate p a hs (Complex.I*(1+z)/(1-z)).re
    simpa only [boundary_cayley_point_inverse z hz hz1] using hh

/-- The affine tail and its single exact pole factor have degree at most two. -/
theorem boundary_cayley_tail_complement_degree (a : BoundaryCayleyTailPacket) :
    (boundaryCayleyTailComplement a).natDegree ≤ 2 := by
  have ht : (boundaryCayleyStrictTail a).natDegree ≤ 1 := by
    unfold boundaryCayleyStrictTail
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have hlin : (1-X : Polynomial ℂ).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) (by simp)
  exact (natDegree_mul_le (p := (1-X : Polynomial ℂ)) (q := boundaryCayleyStrictTail a)).trans
    (by simpa only [Nat.reduceAdd] using Nat.add_le_add hlin ht)

/-- The exact pole factor has constant coefficient one. -/
theorem boundary_cayley_tail_complement_eval_zero (a : BoundaryCayleyTailPacket) :
    (boundaryCayleyTailComplement a).eval 0 = (boundaryCayleyTailAlpha a:ℂ) := by
  simp [boundaryCayleyTailComplement, boundaryCayleyStrictTail]

/-- There are no open-disk roots: the pole lies on its boundary and the tail
is zero-free on the full closed disk, including the constant-tail case. -/
theorem boundary_cayley_tail_complement_open_nonzero (a : BoundaryCayleyTailPacket)
    (hv : boundaryCayleyTailValid a) (z : ℂ) (hz : ‖z‖ < 1) :
    (boundaryCayleyTailComplement a).eval z ≠ 0 := by
  have hlin : (1:ℂ)-z ≠ 0 := by
    intro he
    have hz1 : z = 1 := (sub_eq_zero.mp he).symm
    simp only [hz1, norm_one, lt_self_iff_false] at hz
  simpa only [boundaryCayleyTailComplement, eval_mul, eval_sub, eval_one, eval_X] using
    mul_ne_zero hlin (boundary_cayley_tail_strict_nonzero a hv z hz.le)

/-- Complete local tail G3: the constructed exact source comparison is the
existing mathematical canonical factor, not a run-time oracle for one. -/
theorem boundary_cayley_tail_source_certificate :
    ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyTailPacket),
      boundaryCayleyTailRecognize p = some a →
        BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyTailComplement a) 2 ∧
        (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
          S = boundaryCayleyTailComplement a) := by
  intro p a hs
  have hv := (boundary_cayley_tail_recognize_certificate p a hs).2.2.2.2.1
  have hQ : BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyTailComplement a) 2 := by
    refine ⟨boundary_cayley_tail_complement_degree a, boundary_cayley_tail_complement_identity p a hs,
      Or.inr ⟨?_, ?_, boundary_cayley_tail_complement_open_nonzero a hv⟩⟩
    · simpa only [boundary_cayley_tail_complement_eval_zero, Complex.ofReal_re] using
        boundary_cayley_tail_alpha_pos a hv
    · simp only [boundary_cayley_tail_complement_eval_zero, Complex.ofReal_im]
  exact ⟨hQ, fun S hS =>
    Qatlib.Concepts.LaurentPolys.BoundaryCanon.boundaryCanonical_unique
      (boundaryCayleyInputPolynomial p) (boundaryCayleyTailComplement a) S 2 hQ hS⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
