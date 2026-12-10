import Mathlib.Data.Real.Sqrt
/-!
# Effective Well-Conditioned MPF Family, Paid Finite Implementation, and Gaussian Baseline Model

This module defines the Chebyshev node denominator perturbation bound, sine lower-bound ceiling
perturbation width, effective MPF weight and length upper bounds, Cartesian LCU row mass upper
bound, rational angle-reduction error expression, conditional finite-input state-compiler block
error budget, and Gaussian baseline grid error and mass majorants from
`mpf_family.tex`,
`finite_implementation.tex`,
and
`gaussian_baseline.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation

/-! ## Section 1: Effective Well-Conditioned MPF Family (`mpf_family.tex`) -/

/-- Absolute scale constant `C = 2048` for the Chebyshev node lengths
(`mpf_family.tex`, Theorem `thm:effective-mpf-family`, line 38). -/
def chebyshevScaleConstant : ℝ :=
  2048

/-- Relative perturbation upper bound `10 j q / (C m² gap)` for the squared denominator `b_j² - b_q²`
(`mpf_family.tex`, line 79). -/
def chebyshevDenomPerturbation (C m j q gap : ℝ) : ℝ :=
  10 * j * q / (C * m ^ 2 * gap)

/-- Rational sine lower-bound approximation width `w = 2⁻²⁰ m⁻³ = (1 / 1048576) / m³`
(`mpf_family.tex`, line 107). -/
def sineApproximationWidth (m : ℝ) : ℝ :=
  (1 / 1048576 : ℝ) / m ^ 3

/-- Coefficient `ℓ_1` mass upper bound `2 e H_m` for the effective MPF family
(`mpf_family.tex`, Theorem `thm:effective-mpf-family`, line 37). -/
def effectiveMPFWeightBound (e_val H_m : ℝ) : ℝ :=
  2 * e_val * H_m

/-- Integer branch-length sum upper bound `4 C m² H_m + 2 m` (`C = 2048`) for the effective MPF
family (`mpf_family.tex`, Theorem `thm:effective-mpf-family`, line 38). -/
def effectiveMPFLengthBound (m : ℕ) (H_m : ℝ) : ℝ :=
  4 * 2048 * (m : ℝ) ^ 2 * H_m + 2 * (m : ℝ)

/-! ## Section 2: Paid Finite Implementation & Cartesian LCU (`finite_implementation.tex`) -/

/-- Cartesian LCU row mass upper bound `√2 (α_Q + ζ)`
(`finite_implementation.tex`, Lemma `lem:cartesian-lcu`, line 99). -/
def cartesianRowMassUpperBound (alpha_Q zeta : ℝ) : ℝ :=
  Real.sqrt 2 * (alpha_Q + zeta)

/-- Rational angle-reduction error `2 |z| |π - π̂|`
(`finite_implementation.tex`, Lemma `lem:binary-select`, line 156). -/
def angleReductionError (z pi_err : ℝ) : ℝ :=
  2 * |z| * |pi_err|

/-- Unnormalized successful-block error bound `2 η + ζ + S ε_state τ_0 / 2048` with
`η = ζ = ε_state τ_0 / 64` in Theorem `thm:finite-mpf-compiler`
(`finite_implementation.tex`, lines 261–262). -/
def finiteCompilerBlockError (ε_state τ_0 S : ℝ) : ℝ :=
  2 * (ε_state * τ_0 / 64) + (ε_state * τ_0 / 64) + S * (ε_state * τ_0 / 2048)

/-! ## Section 3: Gaussian Baseline Grid (`gaussian_baseline.tex`) -/

/-- Three-part Gaussian quadrature error sum (contour shift, infinite trapezoid, and grid tail)
(`gaussian_baseline.tex`, Proposition `prop:gaussian-grid`, lines 21–22 and 38–55). -/
def gaussianGridTotalError (err_contour err_trap err_tail : ℝ) : ℝ :=
  err_contour + err_trap + err_tail

/-- Gaussian quadrature `ℓ_1` mass majorant `e (1 + h / π)`
(`gaussian_baseline.tex`, line 55). -/
def gaussianGridMassMajorant (e_val h pi_val : ℝ) : ℝ :=
  e_val * (1 + h / pi_val)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation
