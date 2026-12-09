import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
/-!
# Dark-Subspace Semigroup Duhamel Decoupling and Local Schur Reduction — Model

This module defines the algebraic and spectral quantities for Proposition
`prop:dark-semigroup-duhamel-and-local-schur` of
`general_graph_normal_form.tex`
(lines 2712–2880):
1. Imaginary-time simplex exponent and second-order Duhamel kernel (`duhamelSimplexExponent`,
   `duhamelSecondOrderKernel`).
2. Simultaneous extensive and `N`-uniform `O(ω^2 / T)` dark-semigroup decoupling bounds
   (`darkSemigroupDuhamelBound`, `darkSemigroupExtensiveBound`, `darkSemigroupUniformBound`).
3. Higher-order adiabatic Schur-semigroup comparison bound (`adiabaticSchurSemigroupBound`).
4. Local incident-edge bright resolvent factor, leading Schur shift cluster bound, and
   resolvent perturbation bound (`localBrightResolventFactor`, `leadingSchurShiftClusterBound`,
   `schurShiftResolventPerturbationBound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSemigroupSchur

/-! ## Section 1: Second-Order Block-Duhamel Kernel & Imaginary-Time Simplex Exponent -/

/-- Imaginary-time simplex exponent `(1 - s_1) γ + (s_1 - s_2) (2 T + γ) + s_2 γ` appearing in
the second-order block-Duhamel integrand
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-second-order-duhamel`). -/
def duhamelSimplexExponent (γ T s1 s2 : ℝ) : ℝ :=
  (1 - s1) * γ + (s1 - s2) * (2 * T + γ) + s2 * γ

/-- Second-order Duhamel integral kernel `(2 T - 1 + exp(-2 T)) / (4 T^2)`
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
def duhamelSecondOrderKernel (T : ℝ) : ℝ :=
  (2 * T - 1 + Real.exp (-2 * T)) / (4 * T ^ 2)

/-! ## Section 2: Simultaneous Extensive and `N`-Uniform `O(ω^2 / T)` Decoupling Bound -/

/-- Second-order Duhamel upper bound
`duhamelSecondOrderKernel T * exp(-(d_* / 4) N ω^2) * ‖H_{db}‖^2` for
`‖P_{dark} e^{-H_{[m]}(ω)} P_{dark} - e^{-H_{[m], dd}(ω)} P_{dark}‖`
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
def darkSemigroupDuhamelBound (T dStar N ω normHdb : ℝ) : ℝ :=
  duhamelSecondOrderKernel T * Real.exp (-(dStar / 4) * N * ω ^ 2) * normHdb ^ 2

/-- Extensive damped dark-semigroup decoupling bound
`(exp(-2 μ) C_core^2 / T) N exp(-(d_* / 4) N ω^2)`
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
def darkSemigroupExtensiveBound (μ C_core T dStar N ω : ℝ) : ℝ :=
  (Real.exp (-2 * μ) * C_core ^ 2 / T) * N * Real.exp (-(dStar / 4) * N * ω ^ 2)

/-- `N`-uniform `O(ω^2 / T)` dark-semigroup decoupling bound
`4 exp(-2 μ - 1) C_core^2 / (d_* T ω^2)`
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
def darkSemigroupUniformBound (μ C_core T dStar ω : ℝ) : ℝ :=
  4 * Real.exp (-2 * μ - 1) * C_core ^ 2 / (dStar * T * ω ^ 2)

/-! ## Section 3: Higher-Order Adiabatic Schur-Semigroup Comparison -/

/-- Higher-order adiabatic Schur-semigroup comparison bound
`(‖H_{db}‖^2 / (2 T + (d_* / 4) N ω^2)^2) * (1 + ‖H_{dd}‖ + ‖H_{db}‖ + ‖ΔS_{dark}‖) * exp(-(d_* / 4) N ω^2)`
(`general_graph_normal_form.tex`, Eq. `eq:adiabatic-schur-semigroup-bound`). -/
def adiabaticSchurSemigroupBound
    (T dStar N ω normHdb normHdd normDeltaS : ℝ) : ℝ :=
  (normHdb ^ 2 / (2 * T + (dStar / 4) * N * ω ^ 2) ^ 2) *
    (1 + normHdd + normHdb + normDeltaS) *
    Real.exp (-(dStar / 4) * N * ω ^ 2)

/-! ## Section 4: Local Incident-Edge Bright Resolvent & Leading Schur Shift -/

/-- Local incident-edge unperturbed bright resolvent factor `1 / (4 T D_{∂Q})`
(`general_graph_normal_form.tex`, Eq. `eq:local-incident-edge-bright-resolvent`). -/
def localBrightResolventFactor (T D_partial : ℝ) : ℝ :=
  1 / (4 * T * D_partial)

/-- Local cluster sum upper bound `(exp(-2 μ) C_core^2 / (4 T)) N` for the leading Schur shift
`s_{lead, [m]}(ω)` (`general_graph_normal_form.tex`, Eq. `eq:local-cluster-sum-leading-schur-shift`). -/
def leadingSchurShiftClusterBound (μ C_core T N : ℝ) : ℝ :=
  (Real.exp (-2 * μ) * C_core ^ 2 / (4 * T)) * N

/-- Resolvent perturbation bound `‖H_{db}‖^2 ‖W_{bb}‖ / (4 T (2 T + (d_* / 4) N ω^2))` for
`‖ΔS_{dark, [m]}(ω) - S_{lead, [m]}(ω)‖`
(`general_graph_normal_form.tex`, Eq. `eq:schur-shift-resolvent-perturbation-bound`). -/
def schurShiftResolventPerturbationBound
    (T dStar N ω normHdb normWbb : ℝ) : ℝ :=
  normHdb ^ 2 * normWbb / (4 * T * (2 * T + (dStar / 4) * N * ω ^ 2))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSemigroupSchur
