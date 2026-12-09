module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleFinite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Signed underfit for the unchanged actual pole producer. The scale is
extracted from the same integer square-root execution, not supplied by a caller. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- The actual returned array is a positive contraction of its exact complement. -/
theorem boundary_cayley_pole_finite_output_scale (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyPoleFiniteResult) (hr : boundaryCayleyPoleFiniteRun p s = some r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      boundaryCayleyArrayPolynomial r.output =
        C (t : ℂ) * boundaryCayleyPoleComplement r.packet := by
  obtain ⟨hrec, heq⟩ := boundary_cayley_pole_finite_run_success p s r hr
  let a := r.packet
  let w := boundaryCayleySqrtValue r.root
  let beta := Real.sqrt ((a.numerator : ℝ)/(a.denominator : ℝ))
  obtain ⟨_, _, _, _, _, _, hn, hd⟩ := boundary_cayley_pole_recognize_certificate p a hrec
  have hroot : r.root = boundaryCayleySqrtRun a.numerator a.denominator s := by
    rw [heq]
    rfl
  have hsqrt := boundary_cayley_sqrt_certificate a.numerator a.denominator s hn hd
  rw [← hroot] at hsqrt
  obtain ⟨_, _, _, _, hw, hwle, herr⟩ := hsqrt
  have hbeta : 0 < beta := by
    dsimp [beta]
    exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hn) (by exact_mod_cast hd))
  let t := w/beta
  have hratio := boundary_cayley_positive_ratio w beta s hw hbeta hwle herr
  refine ⟨t, hratio.1, hratio.2.1, ?_⟩
  have hout : boundaryCayleyArrayPolynomial r.output =
      C (w : ℂ)*boundaryCayleyWordPolynomial a.block := by
    dsimp only [w]
    rw [heq]
    exact boundary_cayley_pole_finite_build_polynomial a s
  have hbridge : C (beta : ℂ)*boundaryCayleyWordPolynomial a.block =
      boundaryCayleyPoleComplement a := rfl
  have htB : t*beta = w := div_mul_cancel₀ w (ne_of_gt hbeta)
  calc
    _ = C (w : ℂ)*boundaryCayleyWordPolynomial a.block := hout
    _ = (C (t : ℂ)*C (beta : ℂ))*boundaryCayleyWordPolynomial a.block := by
      rw [← C_mul, ← Complex.ofReal_mul, htB]
    _ = _ := by rw [mul_assoc, hbridge]

/-- Actual pole success underfits the ORIGINAL input at every unit-circle point. -/
theorem boundary_cayley_pole_finite_underfit (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyPoleFiniteResult) (hr : boundaryCayleyPoleFiniteRun p s = some r)
    (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial r.output).eval z‖^2 := by
  obtain ⟨t, ht, ht1, hscale⟩ := boundary_cayley_pole_finite_output_scale p s r hr
  have hrec := (boundary_cayley_pole_finite_run_success p s r hr).1
  have hid := boundary_cayley_pole_complement_identity p r.packet hrec z hz
  rw [hscale, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, mul_pow]
  have hnonneg : 0 ≤ (1-t^2)*‖(boundaryCayleyPoleComplement r.packet).eval z‖^2 :=
    mul_nonneg (by nlinarith only [ht, ht1]) (sq_nonneg _)
  nlinarith only [hid, hnonneg]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
