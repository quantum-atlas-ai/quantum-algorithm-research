import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
/-!
# Positive Quadrature Sharp Radius, Rational Cauchy Rule, and Complex Tapered Grid Model

This module defines the quantitative expressions for the positive-quadrature sharp radius bound,
higher absolute moment constants and Taylor lower bound, rational Cauchy quadrature error and
moment bounds, randomized Grover source-reflection amplification trial bound, complex Cauchy-tapered
kernel tail and strip-trapezoid error bounds, complex grid error and mass majorants, and the joint
Pauli commutator polynomial schedule from
`positive_quadrature.tex`
and
`complex_quadrature.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Positive Quadrature Sharp Radius & Higher Moments (`positive_quadrature.tex`) -/

/-- Trigonometric doubling expression `1 - cos(2 k t) = 2 (1 - cos(k t)) (1 + cos(k t))`
(`positive_quadrature.tex`, Proposition `prop:radius`, line 24). -/
def trigDoublingExpr (cos_kt : ℝ) : ℝ :=
  2 * (1 - cos_kt) * (1 + cos_kt)

/-- Sharp support-radius lower bound `π / (12 E)` for positive quadrature rules
(`positive_quadrature.tex`, Proposition `prop:radius`, line 15). -/
def sharpRadiusLowerBound (pi_val E : ℝ) : ℝ :=
  pi_val / (12 * E)

/-- First derivative coefficient `d_p = 2^(1 - p) C(2p - 2, p - 1)` of `G_p(x)` at `x = 0`
(`positive_quadrature.tex`, Proposition `prop:highmoments`, line 42). -/
def momentConstantD (p : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (p - 1) * (Nat.choose (2 * p - 2) (p - 1) : ℝ)

/-- Higher-moment constant `β_p = 2^(p - 2) d_p (d_p / 2^(p + 2))^(2p - 1)` written as
`(2^p / 4) d_p (d_p / 2^(p + 2))^(2p - 1)` so `p = 1` evaluates without natural subtraction
truncation (`positive_quadrature.tex`, Proposition `prop:highmoments`, lines 43–44). -/
def momentConstantBeta (p : ℕ) : ℝ :=
  ((2 : ℝ) ^ p / 4) * momentConstantD p *
    (momentConstantD p / (2 : ℝ) ^ (p + 2)) ^ (2 * p - 1)

/-- Test evaluation point `x = 2^(p + 2) E / d_p` in the proof of Proposition `prop:highmoments`
(`positive_quadrature.tex`, line 77). -/
def momentTestPoint (p : ℕ) (E : ℝ) : ℝ :=
  (2 : ℝ) ^ (p + 2) * E / momentConstantD p

/-- Second-order Taylor lower-bound model `d_p x - (1 / 2) (p 2^(p - 1)) x²` for `G_p(x)`
(`positive_quadrature.tex`, lines 76–81). -/
def momentTaylorLower (p : ℕ) (x : ℝ) : ℝ :=
  momentConstantD p * x - (1 / 2 : ℝ) * ((p : ℝ) * (2 : ℝ) ^ (p - 1)) * x ^ 2

/-! ## Section 2: Rational Cauchy Rule & Source-Reflection Amplification (`positive_quadrature.tex`) -/

/-- Unnormalized midpoint-plus-tail operator error bound `(h / 2) (2 + π ν) + 2 / K` in
Theorem `thm:rational-rule` (`positive_quadrature.tex`, line 164). -/
def cauchyUnnormalizedError (h pi_val nu K : ℝ) : ℝ :=
  (h / 2) * (2 + pi_val * nu) + 2 / K

/-- Lower bound `(K^(q - 1) - 1) / (4 (q - 1))` on the `q`-th absolute moment `M_q` of the rational
Cauchy rule (`positive_quadrature.tex`, Theorem `thm:rational-rule`, Eq. `eq:cauchy-moments`). -/
def cauchyMomentLowerBound (K : ℝ) (q : ℕ) : ℝ :=
  (K ^ (q - 1) - 1) / (4 * ((q : ℝ) - 1))

/-- Upper bound `2 K^(q - 1)` on the `q`-th absolute moment `M_q` of the rational Cauchy rule
(`positive_quadrature.tex`, Theorem `thm:rational-rule`, Eq. `eq:cauchy-moments`). -/
def cauchyMomentUpperBound (K : ℝ) (q : ℕ) : ℝ :=
  2 * K ^ (q - 1)

/-- Worst-case lower bound `1 / 2 - 1 / (4 M sin(2 ϑ))` on the uniform Grover-count average
`(1 / M) ∑_{s=0}^{M-1} sin²((2s + 1) ϑ) = 1 / 2 - sin(4 M ϑ) / (4 M sin(2 ϑ))`
(`positive_quadrature.tex`, lines 305–308). -/
def groverRandomTrialLower (M sin2theta : ℝ) : ℝ :=
  1 / 2 - 1 / (4 * M * sin2theta)

/-! ## Section 3: Complex Cauchy-Tapered Kernel & Finite Grid (`complex_quadrature.tex`) -/

/-- Tail integral upper bound `(2 e² / (π R)) exp(-c_β R^β)` for the complex Cauchy-tapered kernel
(`complex_quadrature.tex`, Lemma `lem:taper`, line 31). -/
def complexTaperTailBound (e_val pi_val R exp_neg_cR : ℝ) : ℝ :=
  (2 * e_val ^ 2 / (pi_val * R)) * exp_neg_cR

/-- Infinite strip-trapezoid discretization error bound `(M_+ + M_-) / (exp(2 π d / h) - 1)`
(`complex_quadrature.tex`, Lemma `lem:strip-trapezoid`, line 69). -/
def stripTrapezoidErrorBound (M_plus M_minus exp_two_pi_d_div_h : ℝ) : ℝ :=
  (M_plus + M_minus) / (exp_two_pi_d_div_h - 1)

/-- Discrete `ℓ_1` coefficient mass majorant `e² (1 + h / π)` for the complex Cauchy-tapered grid
(`complex_quadrature.tex`, Theorem `thm:complex-grid`, line 136). -/
def complexGridMassMajorant (e_val h pi_val : ℝ) : ℝ :=
  e_val ^ 2 * (1 + h / pi_val)

/-! ## Section 4: Joint Kernel, Grid & MPF Schedule (`complex_quadrature.tex`, Subsection 2.2) -/

/-- Nonnegative Pauli commutator polynomial `P_m(R) = 2 · 4^m a ω R (ω + a R) (ω² + a² R²)^(m - 1)`
evaluated at radius `R` (`complex_quadrature.tex`, lines 163–164). -/
def pauliCommutatorPoly (m : ℕ) (a ω R : ℝ) : ℝ :=
  2 * (4 : ℝ) ^ m * a * ω * R * (ω + a * R) * (ω ^ 2 + a ^ 2 * R ^ 2) ^ (m - 1)

/-- Factored polynomial upper bound `2 ω · 4^m (ω + a R)^(2m)` for `P_m(R)`
(`complex_quadrature.tex`, line 165). -/
def pauliCommutatorPolyUpper (m : ℕ) (a ω R : ℝ) : ℝ :=
  2 * ω * (4 : ℝ) ^ m * (ω + a * R) ^ (2 * m)

/-- Joint stability parameter upper bound `4 e² ω c_{m,θ} 4^m (ω + a R)^(2m)` for `Λ`
(`complex_quadrature.tex`, lines 169–170). -/
def complexLambdaUpper (m : ℕ) (e_val c_m_theta a ω R : ℝ) : ℝ :=
  4 * e_val ^ 2 * ω * c_m_theta * (4 : ℝ) ^ m * (ω + a * R) ^ (2 * m)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
