module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainderMatchedHorizon

import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Matrix MeasureTheory
open QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The matched kernel's second derivative, with its constant interior
and its two exponential tails. -/
noncomputable def matchedHorizonKernel (h t : ℝ) : ℝ :=
  if |t| ≤ h then
    -(Real.exp (-2 * Real.pi * h) / (1 - Real.exp (-2 * Real.pi * h))) / h
  else
    2 * Real.pi * Real.exp (-2 * Real.pi * |t|) / (1 - Real.exp (-2 * Real.pi * |t|)) ^ 2

/-- The lower-left matrix element of the spectral orbit of the unit flip,
for the quadratic two-energy reference with levels zero and \(g+q u^2\). -/
noncomputable def quadraticFlipOrbit (g q u t : ℝ) : ℂ :=
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i =>
    Complex.exp (Complex.I * ((t * (if i = 0 then 0 else g + q * u ^ 2) : ℝ) : ℂ)))
  let V : Matrix (Fin 2) (Fin 2) ℂ := U * Matrix.single 1 0 (1 : ℂ) * Uᴴ
  V 1 0

private theorem quadraticFlipOrbit_eq (g q u t : ℝ) :
    quadraticFlipOrbit g q u t = Complex.exp (Complex.I * ((t * (g + q * u ^ 2) : ℝ) : ℂ)) := by
  dsimp only [quadraticFlipOrbit]
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.single_apply_same, Pi.star_apply]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero, star_one, mul_one]

/-- For an actual two-energy quadratic reference orbit the matched time
tail, integrated in the field, pays the first absolute time moment and
a cubic field factor. The constant source makes the affine correction
equal to the zero-field orbit on this spectral component. -/
theorem matched_horizon_quadratic_flip_le (h g q ω : ℝ)
    (hk : Integrable (fun t => |matchedHorizonKernel h t| * |t|)) :
    ‖∫ u in (0 : ℝ)..ω, ∫ t : ℝ, matchedHorizonKernel h t •
      (quadraticFlipOrbit g q u t - quadraticFlipOrbit g q 0 t)‖ ≤
      (|q| * (∫ t : ℝ, |matchedHorizonKernel h t| * |t|)) * (|ω| ^ 3 / 3) := by
  apply compensated_orbit_integral_le (quadraticFlipOrbit g q)
    (fun _ => quadraticFlipOrbit g q 0) (matchedHorizonKernel h) abs ω |q|
    (abs_nonneg _) (fun t => abs_nonneg t) hk
  intro u _ t
  simp only [quadraticFlipOrbit_eq, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  have hsplit :
      Complex.exp (Complex.I * ((t * (g + q * u ^ 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((t * g : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * (q * u ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  calc
    _ ≤ ‖t * (q * u ^ 2)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
      ac_rfl

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
