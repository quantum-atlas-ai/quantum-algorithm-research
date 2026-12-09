module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteEndpoint
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleRecognize
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleSource
public import Qatlib.Concepts.LaurentPolys.CircleComplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual dyadic outputs for the two new nonzero pole packets. This module
uses their own positive n/d, never the old u²-based source scale. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- The actual mapped words of a new pole packet decode with their common scale. -/
theorem boundary_cayley_pole_finite_build_polynomial (a : BoundaryCayleyPolePacket)
    (s : ℕ) :
    boundaryCayleyArrayPolynomial (boundaryCayleyPoleFiniteBuild a s).output =
      C (boundaryCayleySqrtValue (boundaryCayleyPoleFiniteBuild a s).root : ℂ) *
        boundaryCayleyWordPolynomial a.block := by
  exact boundary_cayley_scaled_array_polynomial (boundaryCayleyIntegerWords a.block)
    (boundaryCayleySqrtRun a.numerator a.denominator s)

/-- Actual success fixes the same packet and one real integer build. -/
theorem boundary_cayley_pole_finite_run_success (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyPoleFiniteResult) (hr : boundaryCayleyPoleFiniteRun p s = some r) :
    boundaryCayleyPoleRecognize p = some r.packet ∧
      r = boundaryCayleyPoleFiniteBuild r.packet s := by
  unfold boundaryCayleyPoleFiniteRun at hr
  cases h : boundaryCayleyPoleRecognize p with
  | none => simp [h] at hr
  | some a =>
    simp only [h, Option.some.injEq] at hr
    subst r
    exact ⟨rfl,rfl⟩

/-- Complete local pole G4: a successful new packet yields a real dyadic
array, preserving all boundary-root multiplicities and the original P error. -/
theorem boundary_cayley_pole_finite_certificate :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyPoleFiniteResult),
      boundaryCayleyPoleFiniteRun p s = some r →
        boundaryCayleyPoleRecognize p = some r.packet ∧
        r.root = boundaryCayleySqrtRun r.packet.numerator r.packet.denominator s ∧
        r.output.precision = s+r.packet.denominator.size+4 ∧
        0 < r.root.word ∧
        (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
        ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
        0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
        (boundaryCayleyArrayPolynomial r.output).roots =
          (boundaryCayleyReverse r.packet.block).roots ∧
        (∀ z : ℂ, (boundaryCayleyArrayPolynomial r.output).eval z = 0 → ‖z‖ = 1) ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          circleResidual (boundaryCayleyInputPolynomial p)
            (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s) := by
  intro p s r hr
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
  obtain ⟨hprecision, hword, _, _, hw, hwle, herr⟩ := hsqrt
  have hbeta : 0 < beta := by
    dsimp [beta]
    exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hn) (by exact_mod_cast hd))
  let t := w/beta
  have hratio := boundary_cayley_positive_ratio w beta s hw hbeta hwle herr
  have hout : boundaryCayleyArrayPolynomial r.output =
      C (w : ℂ)*boundaryCayleyWordPolynomial a.block := by
    dsimp only [w]
    rw [heq]
    exact boundary_cayley_pole_finite_build_polynomial a s
  have hbridge : C (beta : ℂ)*boundaryCayleyWordPolynomial a.block =
      boundaryCayleyPoleComplement a := rfl
  have htB : t*beta = w := div_mul_cancel₀ w (ne_of_gt hbeta)
  have hscaled : boundaryCayleyArrayPolynomial r.output =
      C (t : ℂ)*boundaryCayleyPoleComplement a := by
    calc
      _ = C (w : ℂ)*boundaryCayleyWordPolynomial a.block := hout
      _ = (C (t : ℂ)*C (beta : ℂ))*boundaryCayleyWordPolynomial a.block := by
        rw [← C_mul, ← Complex.ofReal_mul, htB]
      _ = _ := by rw [mul_assoc, hbridge]
  obtain ⟨hdegree, him, hpos, hmultiset, hcircle, hroots⟩ :=
    boundary_cayley_pole_complement_certificate p a hrec
  have htpos : 0 < t := hratio.1
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt htpos)
  have houtprec : r.output.precision = s+a.denominator.size+4 := by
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
  · rw [hscaled, roots_C_mul _ htne]
    exact hmultiset
  · intro z hz
    rw [hscaled, eval_mul, eval_C] at hz
    exact hroots z ((mul_eq_zero.mp hz).resolve_left htne)
  · intro z hz
    rw [hscaled]
    exact (boundary_cayley_common_scale_residual (boundaryCayleyInputPolynomial p)
      (boundaryCayleyPoleComplement a) t (1/(2:ℝ)^(s+4))
      htpos hratio.2.1 hratio.2.2 z (hcircle z hz)).trans (boundary_cayley_scalar_budget s)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
