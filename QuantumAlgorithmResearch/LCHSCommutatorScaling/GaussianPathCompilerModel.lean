import Mathlib.Data.Real.Sqrt
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Open-Path Gaussian Dark-Space and Operator Compilers Model

This module defines the analytic series perturbation bounds, banded Givens/Cholesky
parameters, scaled bulk-gap defect polynomial, and vacuum-loss dilation parameters from
Theorem `thm:small-time-dark-path-compiler`, Lemma `lem:banded-gaussian-word`, and
Theorem `thm:small-time-arbitrary-path-compiler` of
`gaussian_dark_compiler.tex`
and
`gaussian_operator_compiler.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GaussianPathCompiler

/-! ## Section 1: Small-Time Dark-Space Polar Frame & Logical Ratio (`gaussian_dark_compiler.tex`) -/

/-- Analytic disk radius `ρ_dark = 2⁻¹² = 1 / 4096` for the dark-space polar frame series
(`gaussian_dark_compiler.tex`, line 112). -/
def darkAnalyticRadius : ℝ :=
  1 / 4096

/-- Small-time compiler horizon `T_* = 2⁻¹⁶ = 1 / 65536`
(`gaussian_dark_compiler.tex`, line 11, and `gaussian_operator_compiler.tex`, line 12). -/
def smallTimeWindowTStar : ℝ :=
  1 / 65536

/-- Exponential perturbation bound `‖R(t) - I‖ ≤ 5 |t|` on `|t| ≤ 2⁻¹²`
(`gaussian_dark_compiler.tex`, line 113). -/
def darkExpDefect (t : ℝ) : ℝ :=
  5 * |t|

/-- Compressed Gram defect bound `‖B^\dagger B - I‖ ≤ 9 |t|` on `|t| ≤ 2⁻¹²`
(`gaussian_dark_compiler.tex`, line 114). -/
def darkGramDefect (t : ℝ) : ℝ :=
  9 * |t|

/-- Neumann projector defect bound `‖P - P₀‖ ≤ 64 |t|` on `|t| ≤ 2⁻¹²`
(`gaussian_dark_compiler.tex`, line 115). -/
def darkProjectorDefect (t : ℝ) : ℝ :=
  64 * |t|

/-- Polar sum defect bound `‖S - I‖ ≤ 256 |t|` on `|t| ≤ 2⁻¹²`
(`gaussian_dark_compiler.tex`, line 116). -/
def darkPolarSumDefect (t : ℝ) : ℝ :=
  256 * |t|

/-- Orthogonal frame defect bound `‖O - I‖ ≤ 1792 |t|` on `|t| ≤ 2⁻¹²`
(`gaussian_dark_compiler.tex`, line 117). -/
def darkOrthogonalDefect (t : ℝ) : ℝ :=
  1792 * |t|

/-- Core perturbation `1792 T (1 + 5 T) + 5 T` in the logical amplitude ratio bound
`|r - 1| ≤ √2 [1792 T (1 + 5 T) + 5 T]` (`gaussian_dark_compiler.tex`, line 118). -/
def darkLogicalRatioCoreDefect (T : ℝ) : ℝ :=
  1792 * T * (1 + 5 * T) + 5 * T

/-! ## Section 2: Banded QR / Cholesky Perturbation & Givens Rotation Count -/

/-- Banded Givens rotation count `2 N w` for a `2N × 2N` matrix of half-bandwidth `w`
(`gaussian_dark_compiler.tex`, Lemma `lem:banded-gaussian-word`, lines 152 and 160). -/
def bandedGivensCount (N w : ℕ) : ℕ :=
  2 * N * w

/-- Frobenius Gram defect bound `√(2 N) (2 δ + δ²)` for `A_b^T A_b - I`
(`gaussian_dark_compiler.tex`, line 166). -/
def frobeniusGramBound (N : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (N : ℝ)) * (2 * δ + δ ^ 2)

/-- Fixed-point norm majorant `f + x²` for the Cholesky map `X ↦ T(F - X^T X)`
(`gaussian_dark_compiler.tex`, lines 172–175). -/
def choleskyContractionStep (f x : ℝ) : ℝ :=
  f + x ^ 2

/-! ## Section 3: Arbitrary-Input Gaussian Operator Block & Vacuum-Loss Dilation -/

/-- Analytic disk radius `ρ_op = 2⁻¹⁴ = 1 / 16384` for the factored loss square root
(`gaussian_operator_compiler.tex`, line 172). -/
def operatorAnalyticRadius : ℝ :=
  1 / 16384

/-- Operator-compiler polar sum defect `‖S - I‖ ≤ 320 |t|`
(`gaussian_operator_compiler.tex`, line 71). -/
def operatorPolarSumDefect (t : ℝ) : ℝ :=
  320 * |t|

/-- Operator-compiler orthogonal frame defect `‖O - I‖ ≤ 2240 |t|`
(`gaussian_operator_compiler.tex`, line 72). -/
def operatorOrthogonalDefect (t : ℝ) : ℝ :=
  2240 * |t|

/-- Compressed bulk generator perturbation bound
`‖J / t - 4 I‖ ≤ 75 |t| (1 + 2240 |t|)² + 8 (2240 |t|)²`
(`gaussian_operator_compiler.tex`, line 176). -/
def bulkScaledGapDefect (t : ℝ) : ℝ :=
  75 * |t| * (1 + 2240 * |t|) ^ 2 + 8 * (2240 * |t|) ^ 2

/-- Complementary loss amplitude `d_c = √(1 - c²)` for a bulk singular value `c ∈ [0, 1]`
(`gaussian_operator_compiler.tex`, Eq. `eq:fermionic-loss-dilation`, line 103). -/
def vacuumLossDilationComp (c : ℝ) : ℝ :=
  Real.sqrt (1 - c ^ 2)

/-- Rescaled path operator block norm `‖K(T) ψ‖ / (32 γ)`
(`gaussian_operator_compiler.tex`, Eq. `eq:rescaled-path-operator-block`, line 155). -/
def rescaledPathBlockNorm (normKT γ : ℝ) : ℝ :=
  normKT / (32 * γ)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GaussianPathCompiler
