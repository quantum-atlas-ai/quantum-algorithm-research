module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailExact
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! Modulus envelopes and exact multiplication by the known pole factor.
No constant-scalar identity between the rounded and exact affine tails is used. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical BigOperators

private theorem tail_affine_multiply_decode (B m : ℕ) (p x y g : ℤ) (c : ℝ)
    (hg : (g:ℝ) = c*(2:ℝ)^m) :
    boundaryCayleyArrayPolynomial
      ⟨B+m,#v[(g*p,0),(g*(x-p),g*y),(-g*x,-g*y)]⟩ =
      (1-X)*C (c:ℂ)*boundaryCayleyTailArrayPolynomial ⟨B,#v[(p,0),(x,y)]⟩ := by
  have hpB : (2:ℝ)^B ≠ 0 := by positivity
  have hpM : (2:ℝ)^m ≠ 0 := by positivity
  apply Polynomial.funext
  intro z
  apply Complex.ext <;>
    simp [boundaryCayleyArrayPolynomial, boundaryCayleyTailArrayPolynomial,
      generalFloorInput, laurentCoefficientPolynomial_eval, Fin.sum_univ_succ,
      gaussianDyadicDecode, gaussianArrayInput, Complex.mul_re, Complex.mul_im,
      pow_add, hg] <;>
    field_simp <;> ring

/-- The actual three stored words, not a postulated proxy, are the common
positive scaling of the actual stored affine tail times (1-X). -/
theorem boundary_cayley_tail_output_decode (a : BoundaryCayleyTailPacket) (s : ℕ) :
    boundaryCayleyArrayPolynomial (boundaryCayleyTailBuild a s).output =
      (1-X)*C (boundaryCayleyTailGamma s:ℂ)*
        boundaryCayleyTailArrayPolynomial (boundaryCayleyTailBuild a s).tail := by
  have hm : 1 ≤ (2:ℕ)^(s+6) := Nat.one_le_pow _ _ (by decide)
  have hg : ((((2^(s+6)-1:ℕ):ℤ):ℝ)) =
      boundaryCayleyTailGamma s*(2:ℝ)^(s+6) := by
    push_cast [Nat.cast_sub hm]
    dsimp only [boundaryCayleyTailGamma, boundaryCayleyTailSlack]
    rw [sub_mul, one_mul, one_div_mul_cancel (by positivity : (2:ℝ)^(s+6) ≠ 0)]
  exact tail_affine_multiply_decode
    (boundaryCayleyTailBuild a s).alphaRoot.precision (s+6)
    ((boundaryCayleyTailBuild a s).alphaRoot.word:ℤ)
    (boundaryCayleyTailBuild a s).betaRealWord
    (boundaryCayleyTailBuild a s).betaImagWord ((2^(s+6)-1:ℕ):ℤ)
    (boundaryCayleyTailGamma s) hg

/-- A strict closed-disk tail leaves exactly one boundary root, with multiplicity one. -/
theorem boundary_cayley_tail_pole_boundary_roots (R : Polynomial ℂ)
    (hR : ∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) :
    ((1-X)*R).roots.filter (fun z => ‖z‖ = 1) = {1} := by
  have hR0 : R ≠ 0 := by
    intro hz
    have h := hR 0 (by simp)
    simp [hz] at h
  have hF : (1-X : Polynomial ℂ) = C (-1)*(X-C 1) := by
    simp only [map_neg, map_one]
    ring
  have hF0 : (1-X : Polynomial ℂ) ≠ 0 := by
    rw [hF]
    exact mul_ne_zero (by simp) (X_sub_C_ne_zero _)
  have hfilter : R.roots.filter (fun z => ‖z‖ = 1) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro z hz he
    exact hR z he.le (isRoot_of_mem_roots hz)
  rw [roots_mul (mul_ne_zero hF0 hR0), Multiset.filter_add, hfilter, add_zero,
    hF, roots_C_mul _ (by norm_num), roots_X_sub_C]
  simp

/-- The chosen integer-size precision is below half the explicit gap slack. -/
theorem boundary_cayley_tail_error_budget (a : BoundaryCayleyTailPacket) (s : ℕ)
    (hD : 0 < a.denominator) (hU : 0 < boundaryCayleyTailSum a) :
    boundaryCayleyTailError a s < boundaryCayleyTailGap a*boundaryCayleyTailSlack s/2 := by
  let N := 512*a.denominator^3*(boundaryCayleyTailSum a).toNat^3
  have hDr : (0:ℝ) < a.denominator := by exact_mod_cast hD
  have hUr : (0:ℝ) < boundaryCayleyTailSum a := by exact_mod_cast hU
  have hUc : (((boundaryCayleyTailSum a).toNat:ℕ):ℝ) = (boundaryCayleyTailSum a:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hU.le)
  have hNc : (N:ℝ) = 512*(a.denominator:ℝ)^3*(boundaryCayleyTailSum a:ℝ)^3 := by
    simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hUc]
  have hN : 512*(a.denominator:ℝ)^3*(boundaryCayleyTailSum a:ℝ)^3 < (2:ℝ)^N.size := by
    have h : (N:ℝ) < (2:ℝ)^N.size := by exact_mod_cast Nat.lt_size_self N
    rwa [hNc] at h
  have hrhs : boundaryCayleyTailGap a*boundaryCayleyTailSlack s/2 =
      1/(2048*(a.denominator:ℝ)^2*(boundaryCayleyTailSum a:ℝ)*(2:ℝ)^s) := by
    simp only [boundaryCayleyTailGap, boundaryCayleyTailSlack, pow_add]
    norm_num
    field_simp
    ring
  rw [hrhs]
  dsimp only [boundaryCayleyTailError]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hm := mul_lt_mul_of_pos_right hN (by positivity : (0:ℝ) < 16*(2:ℝ)^s)
  calc
    (4*(a.denominator:ℝ)*(boundaryCayleyTailSum a:ℝ)^2)*
        (2048*(a.denominator:ℝ)^2*(boundaryCayleyTailSum a:ℝ)*(2:ℝ)^s) =
        (512*(a.denominator:ℝ)^3*(boundaryCayleyTailSum a:ℝ)^3)*(16*(2:ℝ)^s) := by ring
    _ < (2:ℝ)^N.size*(16*(2:ℝ)^s) := hm
    _ = 1*(2:ℝ)^(boundaryCayleyTailTarget a s) := by
      change (2:ℝ)^N.size*(16*(2:ℝ)^s) = 1*(2:ℝ)^(s+N.size+4)
      rw [pow_add, pow_add]
      norm_num
      ring

/-- The exact affine tail has the explicit gap everywhere on the closed disk. -/
theorem boundary_cayley_tail_norm_lower (a : BoundaryCayleyTailPacket)
    (ha : boundaryCayleyTailValid a) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    boundaryCayleyTailGap a ≤ ‖(boundaryCayleyStrictTail a).eval z‖ := by
  have he : (boundaryCayleyTailAlpha a:ℂ) =
      (boundaryCayleyStrictTail a).eval z-boundaryCayleyTailBeta a*z := by
    simp only [boundaryCayleyStrictTail, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hn := norm_sub_le ((boundaryCayleyStrictTail a).eval z) (boundaryCayleyTailBeta a*z)
  rw [← he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (boundary_cayley_tail_alpha_pos a ha)] at hn
  have hm : ‖boundaryCayleyTailBeta a*z‖ ≤ ‖boundaryCayleyTailBeta a‖ := by
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (norm_nonneg (boundaryCayleyTailBeta a))
  linarith only [hn, hm, boundary_cayley_tail_gap_lower a ha]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
