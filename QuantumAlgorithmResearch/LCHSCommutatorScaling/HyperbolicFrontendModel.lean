import QuantumAlgorithmResearch.LCHSCommutatorScaling.PointwiseWindowModel
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
import QuantumAlgorithmResearch.LCHSCommutatorScaling.TruncatedFilterLocalityModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!
# Three Phase Regimes, Hyperbolic Frontend Schedule, and `C¹`-Matched Kernel Tail Model

This module defines the scalar coefficients, radii, condition factors, and schedule parameters
for:
1. **The Three Phase Regimes of the Pauli Propagator** (Theorem `regime:phase-diagram` of
   `phase_regimes.tex`),
2. **The Hyperbolic Frontend Schedule and Truncation Error Bounds**
   (Lemmas `hyper:conditioning-bounds` and `hyper:tail-error` of
   `hyperbolic_frontend.tex`), and
3. **The `C¹`-Matched Kernel Tail `L¹` Second-Derivative Factor**
   (`general_graph_normal_form.tex`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Critical and Hyperbolic Phase Regime Scalar Models (`phase_regimes.tex`) -/

/-- Critical-point scalar coefficient triple `(1, a * t, a * t)` at `a = ω ≥ 0`
(`phase_regimes.tex`, Eqs. `regime:scalar-functions` and `regime:unified-propagator`). -/
def criticalCoefficients (a t : ℝ) : ℝ × ℝ × ℝ :=
  (1, a * t, a * t)

/-- Critical-point rescaled singular-value radius `R_t = sharpGramRadius (a * t)`
(`phase_regimes.tex`, Eq. `regime:critical-exact`). -/
def criticalRadius (a t : ℝ) : ℝ :=
  Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * t)

/-- Critical-point condition factor `χ_t = sharpPointwiseFactor (a * t) = R_t²`
(`phase_regimes.tex`, Eq. `regime:critical-exact`). -/
def criticalConditionFactor (a t : ℝ) : ℝ :=
  sharpPointwiseFactor (a * t)

/-- Critical sub-exponential physical norm prefactor `1 + 2 a / (e (a - γ))` for `0 < γ < a`
(`phase_regimes.tex`, Eq. on lines 200–201). -/
def criticalSubexponentialPrefactor (a γ : ℝ) : ℝ :=
  1 + 2 * a / (Real.exp 1 * (a - γ))

/-- Hyperbolic-regime scalar coefficient triple
`(cosh(μ t), ω * (sinh(μ t) / μ), a * (sinh(μ t) / μ))` for `a > ω ≥ 0`, `μ = √(a² - ω²)`
(`phase_regimes.tex`, Eqs. `regime:scalar-functions` and `regime:unified-propagator`). -/
def hyperbolicCoefficients (a ω μ t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cosh (μ * t), ω * (Real.sinh (μ * t) / μ), a * (Real.sinh (μ * t) / μ))

/-- Hyperbolic-regime rescaled singular-value radius
`R_t = sharpGramRadius (a * (sinh(μ t) / μ))`
(`phase_regimes.tex`, Eq. `regime:hyperbolic-bounds`). -/
def hyperbolicRadius (a μ t : ℝ) : ℝ :=
  Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sinh (μ * t) / μ))

/-- Hyperbolic-regime condition factor
`χ_t = sharpPointwiseFactor (a * (sinh(μ t) / μ))`
(`phase_regimes.tex`, Eq. `regime:hyperbolic-bounds`). -/
def hyperbolicConditionFactor (a μ t : ℝ) : ℝ :=
  sharpPointwiseFactor (a * (Real.sinh (μ * t) / μ))

/-! ## Section 2: Hyperbolic Frontend Schedule Parameters (`hyperbolic_frontend.tex`) -/

/-- Hyperbolic coefficient envelope `H = 1 + (a + ω) |t|`
(`hyperbolic_frontend.tex`, Eq. `hyper:parameters`). -/
def hyperbolicEnvelopeH (a ω t : ℝ) : ℝ :=
  1 + (a + ω) * |t|

/-- Hyperbolic schedule radius `R_h = 4 H 4^m`
(`hyperbolic_frontend.tex`, Eq. `hyper:schedule`). -/
def hyperbolicScheduleRadius (H : ℝ) (m : ℕ) : ℝ :=
  4 * H * (4 : ℝ) ^ m

/-- Hyperbolic polynomial truncation degree `N = 3 m + p_h`
(`hyperbolic_frontend.tex`, Eq. `hyper:schedule`). -/
def hyperbolicTruncationDegree (m p_h : ℕ) : ℕ :=
  3 * m + p_h

/-! ## Section 3: `C¹`-Matched Kernel Tail `L¹` Second-Derivative Model -/

/-- Boundary slope magnitude `|κ'(T_*)| = exp(-2 π T_*) / (1 - exp(-2 π T_*))` of the
right-logarithmic filter kernel at cutoff `T_* > 0`. -/
def c1MatchedTailSlopeAbs (T_star : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * T_star) / (1 - Real.exp (-2 * Real.pi * T_star))

/-- Exact `L¹(ℝ)` norm `4 |κ'(T_*)|` of the second derivative `κ''_{tail, T_*}` of the
`C¹`-matched long-time kernel tail. -/
def c1MatchedSecondDerivL1 (T_star : ℝ) : ℝ :=
  4 * c1MatchedTailSlopeAbs T_star

end QuantumAlgorithmResearch.LCHSCommutatorScaling
