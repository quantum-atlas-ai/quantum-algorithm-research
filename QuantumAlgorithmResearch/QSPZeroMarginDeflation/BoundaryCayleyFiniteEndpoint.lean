module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEndpoint
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySqrt
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyWords
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyScale
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.LaurentPolys.CircleComplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual common-scale dyadic output for the original exact encoded input.
The final public contract derives every approximation and root premise from
successful execution; the scalar transport below is only an internal bridge. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

private theorem cayley_common_scale_residual (P Q : Polynomial ℂ) (a e : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (herr : 1-a ≤ e) (z : ℂ)
    (hPQ : ‖P.eval z‖^2+‖Q.eval z‖^2 = 1) :
    circleResidual P (C (a : ℂ)*Q) z ≤ 2*e := by
  have hp : 0 ≤ ‖P.eval z‖^2 := sq_nonneg _
  have hq : 0 ≤ ‖Q.eval z‖^2 := sq_nonneg _
  have hq1 : ‖Q.eval z‖^2 ≤ 1 := by nlinarith only [hPQ, hp]
  have ha2 : a^2 ≤ 1 := by nlinarith only [ha0, ha1]
  have hprod := mul_nonneg (sub_nonneg.mpr ha2) hq
  have hlow : ‖P.eval z‖^2+a^2*‖Q.eval z‖^2-1 ≤ 0 := by
    nlinarith only [hPQ, hprod]
  have hupper : (1-a^2)*‖Q.eval z‖^2 ≤ 1-a^2 :=
    mul_le_of_le_one_right (sub_nonneg.mpr ha2) hq1
  have hscalar : 1-a^2 ≤ 2*e := by nlinarith [sq_nonneg (1-a)]
  simp only [circleResidual, eval_mul, eval_C, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [abs_of_nonpos hlow]
  nlinarith only [hPQ, hupper, hscalar]

private theorem cayley_scalar_budget (s : ℕ) :
    2*(1/(2:ℝ)^(s+4)) ≤ 1/(2:ℝ)^s := by
  have hp : 0 < (2:ℝ)^s := by positivity
  rw [pow_add]
  norm_num
  field_simp
  nlinarith only [hp]

private theorem cayley_positive_ratio (a b : ℝ) (s : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (herr : b-a < b/(2:ℝ)^(s+4)) :
    0 < a/b ∧ a/b ≤ 1 ∧ 1-a/b ≤ 1/(2:ℝ)^(s+4) := by
  refine ⟨div_pos ha hb, (div_le_one₀ hb).mpr hab, ?_⟩
  have he : (b-a)/b < 1/(2:ℝ)^(s+4) := by
    apply (div_lt_iff₀ hb).mpr
    convert herr using 1
    ring
  have hi : 1-a/b = (b-a)/b := by field_simp
  rw [hi]
  exact le_of_lt he

/-- The finite Option producer exposes precisely its successful original
recognition and the one actual build, not a separately supplied block. -/
theorem boundary_cayley_finite_run_success (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyFiniteResult) (hr : boundaryCayleyFiniteRun p s = some r) :
    boundaryCayleyRecognize p = some r.block ∧
      r = boundaryCayleyFiniteBuild p r.block s := by
  unfold boundaryCayleyFiniteRun at hr
  cases h : boundaryCayleyRecognize p with
  | none => simp [h] at hr
  | some b =>
    simp only [h, Option.some.injEq] at hr
    subst r
    exact ⟨rfl,rfl⟩

/-- Complete finite local G4. Actual dyadic words retain the entire boundary
root multiset and approximate the ORIGINAL unscaled input on the whole circle. -/
theorem boundary_cayley_finite_certificate :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyFiniteResult),
      boundaryCayleyFiniteRun p s = some r →
        boundaryCayleyRecognize p = some r.block ∧
        r.root = boundaryCayleySqrtRun (boundaryCayleySqrtNumerator p)
          (boundaryCayleySqrtDenominator p r.block) s ∧
        r.output.precision = s+(boundaryCayleySqrtDenominator p r.block).size+4 ∧
        0 < r.root.word ∧
        (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
        ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
        0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
        (boundaryCayleyArrayPolynomial r.output).roots =
          (boundaryCayleyReverse r.block).roots ∧
        (∀ z : ℂ, (boundaryCayleyArrayPolynomial r.output).eval z = 0 → ‖z‖ = 1) ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          circleResidual (boundaryCayleyInputPolynomial p)
            (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s) := by
  intro p s r hr
  obtain ⟨hrec, heq⟩ := boundary_cayley_finite_run_success p s r hr
  let b := r.block
  let n := boundaryCayleySqrtNumerator p
  let d := boundaryCayleySqrtDenominator p b
  let a := boundaryCayleySqrtValue r.root
  let beta := Real.sqrt ((n : ℝ)/d)
  have hscale := boundary_cayley_scale_certificate p b hrec
  have hn : 0 < n := hscale.1
  have hd : 0 < d := hscale.2.1
  have hbridge : C (beta : ℂ)*boundaryCayleyWordPolynomial b =
      boundaryCayleyComplement p b := hscale.2.2
  have hroot : r.root = boundaryCayleySqrtRun n d s := by
    rw [heq]
    rfl
  have hsqrt := boundary_cayley_sqrt_certificate n d s hn hd
  rw [← hroot] at hsqrt
  obtain ⟨hprecision, hword, _, _, ha, hale, herr⟩ := hsqrt
  have hbeta : 0 < beta := by
    dsimp [beta]
    exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hn) (by exact_mod_cast hd))
  let t := a/beta
  have hratio := cayley_positive_ratio a beta s ha hbeta hale herr
  have hS : 0 < boundaryCayleyOriginSq b := by
    obtain ⟨_, hb, ht⟩ := boundary_cayley_recognize_success p b hrec
    rw [hb]
    exact boundary_cayley_candidate_originSq_pos _ ht
  have hout : boundaryCayleyArrayPolynomial r.output =
      C (a : ℂ)*boundaryCayleyWordPolynomial b := by
    dsimp only [a]
    rw [heq]
    exact boundary_cayley_finite_build_polynomial p b s
  have htB : t*beta = a := div_mul_cancel₀ a (ne_of_gt hbeta)
  have hscaled : boundaryCayleyArrayPolynomial r.output =
      C (t : ℂ)*boundaryCayleyComplement p b := by
    calc
      _ = C (a : ℂ)*boundaryCayleyWordPolynomial b := hout
      _ = (C (t : ℂ)*C (beta : ℂ))*boundaryCayleyWordPolynomial b := by
        rw [← C_mul, ← Complex.ofReal_mul, htB]
      _ = _ := by rw [mul_assoc, hbridge]
  obtain ⟨_, hdegree, him, hpos, hcircle, hroots⟩ :=
    boundary_cayley_complement_certificate p b hrec
  have htpos : 0 < t := hratio.1
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt htpos)
  have houtprec : r.output.precision = s+d.size+4 := by
    have hm : r.output.precision = r.root.precision := by rw [heq]; rfl
    rw [hm]
    exact hprecision
  refine ⟨hrec, hroot, houtprec, hword, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hscaled]
    exact (natDegree_C_mul_le _ _).trans hdegree
  · rw [hscaled, eval_mul, eval_C]
    simp [Complex.mul_im, him]
  · rw [hscaled, eval_mul, eval_C]
    simpa [Complex.mul_re] using (mul_pos htpos hpos)
  · rw [hout, roots_C_mul _ (by exact_mod_cast (ne_of_gt ha))]
    exact (boundary_cayley_words_certificate b hS).2
  · intro z hz
    rw [hscaled, eval_mul, eval_C] at hz
    exact hroots z ((mul_eq_zero.mp hz).resolve_left htne)
  · intro z hz
    rw [hscaled]
    exact (cayley_common_scale_residual (boundaryCayleyInputPolynomial p)
      (boundaryCayleyComplement p b) t (1/(2:ℝ)^(s+4))
      htpos hratio.2.1 hratio.2.2 z (hcircle z hz)).trans (cayley_scalar_budget s)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Reusable residual transport; actual producers must derive its scalar
premises from their own successful integer execution. -/
theorem boundary_cayley_common_scale_residual (P Q : Polynomial ℂ) (a e : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (herr : 1-a ≤ e) (z : ℂ)
    (hPQ : ‖P.eval z‖^2+‖Q.eval z‖^2 = 1) :
    circleResidual P (C (a : ℂ)*Q) z ≤ 2*e :=
  cayley_common_scale_residual P Q a e ha0 ha1 herr z hPQ

/-- The fixed four-bit slack pays the whole scalar residual. -/
theorem boundary_cayley_scalar_budget (s : ℕ) :
    2*(1/(2:ℝ)^(s+4)) ≤ 1/(2:ℝ)^s :=
  cayley_scalar_budget s

/-- Positive lower sqrt values with the certified relative error give a
positive relative scale at most one. -/
theorem boundary_cayley_positive_ratio (a b : ℝ) (s : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (herr : b-a < b/(2:ℝ)^(s+4)) :
    0 < a/b ∧ a/b ≤ 1 ∧ 1-a/b ≤ 1/(2:ℝ)^(s+4) :=
  cayley_positive_ratio a b s ha hb hab herr

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
