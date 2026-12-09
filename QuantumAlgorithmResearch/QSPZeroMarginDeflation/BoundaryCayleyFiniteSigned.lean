module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteEndpoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Signed postconditions for the unchanged original whole-block finite producer.
The actual integer square-root execution supplies its own positive contraction. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- General G1: the same actual whole output is a positive contraction of the
original exact complement; no caller bound or canonical witness is required. -/
theorem boundary_cayley_finite_output_scale :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (w : BoundaryCayleyFiniteResult),
      boundaryCayleyFiniteRun p s = some w →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        boundaryCayleyArrayPolynomial w.output = C (t : ℂ)*boundaryCayleyComplement p w.block := by
  intro p s w hw
  obtain ⟨hrec, heq⟩ := boundary_cayley_finite_run_success p s w hw
  let b := w.block
  let n := boundaryCayleySqrtNumerator p
  let d := boundaryCayleySqrtDenominator p b
  let a := boundaryCayleySqrtValue w.root
  let beta := Real.sqrt ((n : ℝ)/d)
  have hscale := boundary_cayley_scale_certificate p b hrec
  have hn : 0 < n := hscale.1
  have hd : 0 < d := hscale.2.1
  have hbridge : C (beta : ℂ)*boundaryCayleyWordPolynomial b =
      boundaryCayleyComplement p b := hscale.2.2
  have hroot : w.root = boundaryCayleySqrtRun n d s := by
    rw [heq]
    rfl
  have hsqrt := boundary_cayley_sqrt_certificate n d s hn hd
  rw [← hroot] at hsqrt
  obtain ⟨_, _, _, _, ha, hale, herr⟩ := hsqrt
  have hbeta : 0 < beta := by
    dsimp [beta]
    exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hn) (by exact_mod_cast hd))
  let t := a/beta
  have hratio := boundary_cayley_positive_ratio a beta s ha hbeta hale herr
  refine ⟨t, hratio.1, hratio.2.1, ?_⟩
  have hout : boundaryCayleyArrayPolynomial w.output =
      C (a : ℂ)*boundaryCayleyWordPolynomial b := by
    dsimp only [a]
    rw [heq]
    exact boundary_cayley_finite_build_polynomial p b s
  have htB : t*beta = a := div_mul_cancel₀ a (ne_of_gt hbeta)
  calc
    _ = C (a : ℂ)*boundaryCayleyWordPolynomial b := hout
    _ = (C (t : ℂ)*C (beta : ℂ))*boundaryCayleyWordPolynomial b := by
      rw [← C_mul, ← Complex.ofReal_mul, htB]
    _ = _ := by rw [mul_assoc, hbridge]

/-- General G2: every actual whole-block success underfits the ORIGINAL input. -/
theorem boundary_cayley_finite_underfit :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (w : BoundaryCayleyFiniteResult),
      boundaryCayleyFiniteRun p s = some w → ∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
        ‖(boundaryCayleyArrayPolynomial w.output).eval z‖^2 := by
  intro p s w hw z hz
  obtain ⟨t, ht, ht1, hscale⟩ := boundary_cayley_finite_output_scale p s w hw
  have hrec := (boundary_cayley_finite_run_success p s w hw).1
  obtain ⟨_, _, _, _, hcircle, _⟩ := boundary_cayley_complement_certificate p w.block hrec
  have hid := hcircle z hz
  rw [hscale, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, mul_pow]
  have hnonneg : 0 ≤ (1-t^2)*‖(boundaryCayleyComplement p w.block).eval z‖^2 :=
    mul_nonneg (by nlinarith only [ht, ht1]) (sq_nonneg _)
  nlinarith only [hid, hnonneg]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
