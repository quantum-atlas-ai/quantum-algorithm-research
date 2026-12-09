import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailEnvelope
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
set_option backward.isDefEq.respectTransparency false
/-! Stability of the actual rounded strict affine tail. The envelope is a
pointwise modulus inequality, not a constant-scalar identity with the exact
tail. Multiplication by the same known pole factor covers the pole itself
and preserves precisely the boundary root multiset, not arbitrary outer roots. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical

/-- The deliberate under-scaling slack is positive and at most one sixty-fourth. -/
theorem boundary_cayley_tail_slack_bounds (s : ℕ) :
    0 < boundaryCayleyTailSlack s ∧ boundaryCayleyTailSlack s ≤ 1 / 64 := by
  have hp : (64 : ℝ) ≤ (2 : ℝ) ^ (s + 6) := by
    calc
      (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ (s + 6) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 6 ≤ s + 6 by omega)
  have hpos : 0 < boundaryCayleyTailSlack s := by
    dsimp [boundaryCayleyTailSlack]
    positivity
  exact ⟨hpos, div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp⟩

/-- The single deliberate final scale is positive. -/
theorem boundary_cayley_tail_gamma_pos (s : ℕ) : 0 < boundaryCayleyTailGamma s := by
  have hs := boundary_cayley_tail_slack_bounds s
  dsimp [boundaryCayleyTailGamma]
  linarith only [hs.2]

/-- Four slack units fit the original requested dyadic tolerance. -/
theorem boundary_cayley_tail_slack_budget (s : ℕ) :
    4 * boundaryCayleyTailSlack s ≤ 1 / (2 : ℝ) ^ s := by
  have hp : 0 < (2 : ℝ) ^ s := by positivity
  dsimp only [boundaryCayleyTailSlack]
  rw [pow_add]
  norm_num
  field_simp
  nlinarith only [hp]

private theorem scalar_envelope (eta p q : ℝ) (he : 0 < eta) (heh : eta ≤ 1 / 2)
    (hq : 0 < q) (herr : |p - q| < q * eta / 2) :
    0 < p ∧ (1 - 2 * eta) * q ≤ (1 - eta) * p ∧ (1 - eta) * p ≤ q := by
  have heq : eta * q ≤ q / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right heh hq.le]
  have hlo : (1 - eta / 2) * q ≤ p := by
    have hh := (abs_lt.mp herr).1
    linarith
  have hup : p ≤ (1 + eta / 2) * q := by
    have hh := (abs_lt.mp herr).2
    linarith
  have hp : 0 < p := by nlinarith only [hlo, heq, hq]
  have hg : 0 ≤ 1 - eta := by linarith
  have hmlo := mul_le_mul_of_nonneg_left hlo hg
  have hmup := mul_le_mul_of_nonneg_left hup hg
  have hpos1 : 0 ≤ eta * q := mul_nonneg he.le hq.le
  have hpos2 : 0 ≤ eta ^ 2 * q := mul_nonneg (sq_nonneg eta) hq.le
  exact ⟨hp, by nlinarith only [hmlo, hpos1, hpos2], by nlinarith only [hmup, hpos1, hpos2]⟩

/-- Source-derived uniform error and gap control the actual tail modulus. -/
theorem boundary_cayley_tail_rounded_modulus (a : BoundaryCayleyTailPacket) (s : ℕ)
    (ha : boundaryCayleyTailValid a) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    0 < ‖(boundaryCayleyTailArrayPolynomial (boundaryCayleyTailBuild a s).tail).eval z‖ ∧
    (1 - 2 * boundaryCayleyTailSlack s) * ‖(boundaryCayleyStrictTail a).eval z‖ ≤
      boundaryCayleyTailGamma s *
        ‖(boundaryCayleyTailArrayPolynomial (boundaryCayleyTailBuild a s).tail).eval z‖ ∧
    boundaryCayleyTailGamma s *
        ‖(boundaryCayleyTailArrayPolynomial (boundaryCayleyTailBuild a s).tail).eval z‖ ≤
      ‖(boundaryCayleyStrictTail a).eval z‖ := by
  obtain ⟨hD, _, _, hU, _⟩ := boundary_cayley_tail_valid_pos a ha
  have hDr : (0 : ℝ) < a.denominator := by exact_mod_cast hD
  have hUr : (0 : ℝ) < boundaryCayleyTailSum a := by exact_mod_cast hU
  have hgap : 0 < boundaryCayleyTailGap a := by
    dsimp [boundaryCayleyTailGap]
    positivity
  have hnorm := boundary_cayley_tail_norm_lower a ha z hz
  have hq : 0 < ‖(boundaryCayleyStrictTail a).eval z‖ := hgap.trans_le hnorm
  have hs := boundary_cayley_tail_slack_bounds s
  have hbudget := boundary_cayley_tail_error_budget a s hD hU
  have hscaled : boundaryCayleyTailGap a * boundaryCayleyTailSlack s / 2 ≤
      ‖(boundaryCayleyStrictTail a).eval z‖ * boundaryCayleyTailSlack s / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm hs.1.le) (by norm_num)
  have herror := (boundary_cayley_tail_rounding_certificate a s ha).2.2 z hz
  have habs := (abs_norm_sub_norm_le
    ((boundaryCayleyTailArrayPolynomial (boundaryCayleyTailBuild a s).tail).eval z)
    ((boundaryCayleyStrictTail a).eval z)).trans herror
  have herr := habs.trans_lt (hbudget.trans_le hscaled)
  simpa only [boundaryCayleyTailGamma] using
    scalar_envelope (boundaryCayleyTailSlack s)
      ‖(boundaryCayleyTailArrayPolynomial (boundaryCayleyTailBuild a s).tail).eval z‖
      ‖(boundaryCayleyStrictTail a).eval z‖ hs.1 (by linarith only [hs.2]) hq herr

/-- The actual rounded tail has no zero on the entire closed disk. -/
theorem boundary_cayley_tail_rounded_nonzero (a : BoundaryCayleyTailPacket) (s : ℕ)
    (ha : boundaryCayleyTailValid a) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (boundaryCayleyTailArrayPolynomial (boundaryCayleyTailBuild a s).tail).eval z ≠ 0 := by
  exact norm_ne_zero_iff.mp (ne_of_gt (boundary_cayley_tail_rounded_modulus a s ha z hz).1)

/-- Complete frozen tail G6: actual decoding, strictness, root geometry and
closed-disk modulus envelopes, without any total-outer-root or scalar-ratio claim. -/
theorem boundary_cayley_tail_envelope_certificate :
    ∀ (a : BoundaryCayleyTailPacket) (s : ℕ), boundaryCayleyTailValid a →
      let r := boundaryCayleyTailBuild a s
      r.output.precision = r.alphaRoot.precision + (s + 6) ∧
      boundaryCayleyArrayPolynomial r.output =
        (1 - X) * C (boundaryCayleyTailGamma s : ℂ) * boundaryCayleyTailArrayPolynomial r.tail ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → (boundaryCayleyTailArrayPolynomial r.tail).eval z ≠ 0) ∧
      (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
      ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
      0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → (boundaryCayleyArrayPolynomial r.output).eval z ≠ 0) ∧
      (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (1 - 2 * boundaryCayleyTailSlack s) * ‖(boundaryCayleyTailComplement a).eval z‖ ≤
          ‖(boundaryCayleyArrayPolynomial r.output).eval z‖ ∧
        ‖(boundaryCayleyArrayPolynomial r.output).eval z‖ ≤
          ‖(boundaryCayleyTailComplement a).eval z‖) := by
  intro a s ha
  let r := boundaryCayleyTailBuild a s
  have hdecode := (boundary_cayley_tail_rounding_certificate a s ha).1
  have hout := boundary_cayley_tail_output_decode a s
  have hg := boundary_cayley_tail_gamma_pos s
  have hg0 : (boundaryCayleyTailGamma s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
  have hap := (boundary_cayley_tail_sqrt_alpha_bounds a s ha).1
  have hR : ∀ z : ℂ, ‖z‖ ≤ 1 → (boundaryCayleyTailArrayPolynomial r.tail).eval z ≠ 0 :=
    boundary_cayley_tail_rounded_nonzero a s ha
  have htaildegree : (boundaryCayleyTailArrayPolynomial r.tail).natDegree ≤ 1 := by
    rw [hdecode]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]
      decide
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hfactordegree : (1 - X : Polynomial ℂ).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hdegree : (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 := by
    rw [hout, mul_assoc]
    refine natDegree_mul_le.trans ?_
    exact Nat.add_le_add hfactordegree ((natDegree_C_mul_le _ _).trans htaildegree)
  have him : ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 := by
    rw [hout, hdecode]
    simp
  have hpos : 0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re := by
    rw [hout, hdecode]
    simpa [Complex.mul_re] using (mul_pos hg hap)
  have hscaled : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (C (boundaryCayleyTailGamma s : ℂ) * boundaryCayleyTailArrayPolynomial r.tail).eval z ≠ 0 := by
    intro z hz
    simp only [eval_mul, eval_C]
    exact mul_ne_zero hg0 (hR z hz)
  have hroots : (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) = {1} := by
    rw [hout, mul_assoc]
    exact boundary_cayley_tail_pole_boundary_roots _ hscaled
  refine ⟨rfl, hout, hR, hdegree, him, hpos, ?_, hroots, ?_⟩
  · intro z hz
    have hz1 : z ≠ 1 := by
      intro he
      subst z
      norm_num at hz
    rw [hout, eval_mul, eval_mul, eval_sub, eval_one, eval_X, eval_C]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1)) hg0) (hR z hz.le)
  · intro z hz
    have hm := boundary_cayley_tail_rounded_modulus a s ha z hz
    have hnout : ‖(boundaryCayleyArrayPolynomial r.output).eval z‖ =
        ‖1 - z‖ * (boundaryCayleyTailGamma s *
          ‖(boundaryCayleyTailArrayPolynomial r.tail).eval z‖) := by
      rw [hout]
      simp only [eval_mul, eval_sub, eval_one, eval_X, eval_C, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg, mul_assoc]
      rfl
    have hnexact : ‖(boundaryCayleyTailComplement a).eval z‖ =
        ‖1 - z‖ * ‖(boundaryCayleyStrictTail a).eval z‖ := by
      simp only [boundaryCayleyTailComplement, eval_mul, eval_sub, eval_one, eval_X, norm_mul]
    rw [hnout, hnexact]
    constructor
    · have hl := mul_le_mul_of_nonneg_left hm.2.1 (norm_nonneg (1 - z))
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hl
    · exact mul_le_mul_of_nonneg_left hm.2.2 (norm_nonneg (1 - z))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
