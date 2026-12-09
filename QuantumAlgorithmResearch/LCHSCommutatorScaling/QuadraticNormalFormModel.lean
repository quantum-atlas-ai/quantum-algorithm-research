import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
/-!
# Local Quadratic Normal Form and Computational-Basis Coercivity Model

This module defines the algebraic gauge-cancellation quantities, exact hyperbolic diagonal
weight `d(T, δ)`, cubic-jet/Padé surrogates, computational-basis cut-shift and diagonal
weight bounds, and uniform quadratic normal-form coercivity expressions from
Proposition `prop:uniform-quadratic-normal-form` of
`general_graph_normal_form.tex`
(lines 24–175).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.QuadraticNormalForm

open scoped BigOperators

/-! ## Section 1: First-Order Star Gauge Cancellation & Diagonal Weight Structure -/

/-- First-order linear field residual `ω V + [A, 2 T L]` in the star gauge rotation
(`general_graph_normal_form.tex`, Lemma `lem:local-first-field-rotation`, line 36). -/
def starGaugeLinearResidual (ω V comm_A_2TL : ℝ) : ℝ :=
  ω * V + comm_A_2TL

/-- Second-order normal-form coefficient `Q₂ = H₂ - (1 / 2) [S₁, V]` after cancelling the
linear field term (`general_graph_normal_form.tex`, lines 67–74). -/
def starGaugeSecondOrderCoeff (H_2 comm_S1_V : ℝ) : ℝ :=
  H_2 - (1 / 2) * comm_S1_V

/-- Exact single-bit hyperbolic diagonal weight
`d(T, δ) = 2 T / δ - (4 / δ²) tanh(T δ / 2)` for `δ ≠ 0`, extended continuously by `d(T, 0) = 0`
(`general_graph_normal_form.tex`, lines 80–82). -/
def hyperbolicDiagonalWeight (T δ : ℝ) : ℝ :=
  if δ = 0 then 0
  else (2 * T / δ) - (4 / δ ^ 2) * (Real.sinh (T * δ / 2) / Real.cosh (T * δ / 2))

/-- Rational/hyperbolic cubic-jet surrogate weight
`d_cubic(T, δ) = T³ δ / (6 cosh²(T δ / 2))`. -/
def cubicJetSurrogateWeight (T δ : ℝ) : ℝ :=
  (T ^ 3 * δ) / (6 * (Real.cosh (T * δ / 2)) ^ 2)

/-- Padé lower-bound surrogate `T³ δ / (6 + T² δ² / 2)` for the positive diagonal weight. -/
def padeDiagonalWeightLowerBound (T δ : ℝ) : ℝ :=
  (T ^ 3 * δ) / (6 + T ^ 2 * δ ^ 2 / 2)

/-- Conditional two-site pair block norm bound `C_* = 20 T² exp(16 Δ T)`
(`general_graph_normal_form.tex`, line 87). -/
def pairBlockNormBoundCStar (Δ T : ℝ) : ℝ :=
  20 * T ^ 2 * Real.exp (16 * Δ * T)

/-- Oriented two-flip Cauchy–Schwarz prefactor `B_* = 2 C_* √(Δ (Δ - 1))`
(`general_graph_normal_form.tex`, line 88). -/
def orientedOffDiagFactorBStar (Δ T : ℝ) : ℝ :=
  2 * pairBlockNormBoundCStar Δ T * Real.sqrt (Δ * (Δ - 1))

/-! ## Section 2: Computational-Basis Cut-Shift & Diagonal Weight Bounds -/

/-- Integer cut-count shift `δ(j) = deg(j) - 2 c(j)` at vertex `j`, where `deg(j)` is the
vertex degree and `c(j)` is the number of incident frustrated (cut) edges. -/
def vertexCutShift (deg c : ℕ) : ℤ :=
  (deg : ℤ) - 2 * (c : ℤ)

/-- General degree-independent diagonal weight lower bound
`(N - 2 D_x) d_* - 2 T_neg D_x = N d_* - 2 (d_* + T_neg) D_x`. -/
def diagonalWeightLowerBound (N : ℕ) (d_star T_neg D_x : ℝ) : ℝ :=
  (N : ℝ) * d_star - 2 * (d_star + T_neg) * D_x

/-- Specialization `N d_* - 4 T D_x` when `d_* ≤ T_neg = T`
(`general_graph_normal_form.tex`, line 137). -/
def diagonalWeightFourTBound (N : ℕ) (d_star T D_x : ℝ) : ℝ :=
  (N : ℝ) * d_star - 4 * T * D_x

/-! ## Section 3: Oriented Two-Flip Off-Diagonal & Uniform Quadratic Coercivity -/

/-- Quadratic normal-form lower bound `2 T ⟨D⟩ + ω² (N d_* - (4 T + 2 Δ α_{Δ,T}) ⟨D⟩)`
combining unperturbed dissipation `2 T ⟨D⟩`, diagonal weight `ω² (N d_* - 4 T ⟨D⟩)`, and
oriented two-flip off-diagonal bound `-2 Δ α_{Δ,T} ω² ⟨D⟩`. -/
def quadraticNormalFormLowerBound (N : ℕ) (T d_star Δ α_ΔT ω D_exp : ℝ) : ℝ :=
  2 * T * D_exp + ω ^ 2 * ((N : ℝ) * d_star - (4 * T + 2 * Δ * α_ΔT) * D_exp)

/-- Young-inequality quadratic normal-form lower bound
`4 T ⟨D⟩ + ω² (N d_* - 4 T ⟨D⟩) - (T ⟨D⟩ + (B_*² / (4 T)) N ω⁴)`
from the proof of Proposition `prop:uniform-quadratic-normal-form`
(`general_graph_normal_form.tex`, lines 166–174). -/
def quadraticNormalFormYoungBound (N : ℕ) (T d_star B_star ω D_exp : ℝ) : ℝ :=
  4 * T * D_exp + ω ^ 2 * ((N : ℝ) * d_star - 4 * T * D_exp) -
    (T * D_exp + (B_star ^ 2 / (4 * T)) * (N : ℝ) * ω ^ 4)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.QuadraticNormalForm
