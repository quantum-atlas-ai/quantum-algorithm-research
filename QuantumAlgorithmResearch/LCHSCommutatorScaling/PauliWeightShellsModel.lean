import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Pauli-Twirl Operator-Norm Commutator Reduction, Weight Shells, and Dark-Subspace Block — Model

This module defines the algebraic and spectral quantities for Proposition
`prop:pauli-weight-shells-and-dark-schur` of
`general_graph_normal_form.tex`
(lines 2287–2501):
1. Single-site Pauli commutator seminorm and projection bounds (`singleSitePauliMaxCommutator`,
   `singleSitePauliProjUpperBound`, `singleSitePauliProjLowerBound`).
2. Connected-core operator-norm commutator bounds (`anisotropicCoreCommutatorBound`,
   `isotropicCoreCommutatorBound`, `pauliDerivationCoreCommutatorBound`).
3. Two-point Pauli correlation hierarchy bound (`twoPointHierarchySiteBound`).
4. Dark-subspace scalar block lower bound and bright-subspace spectral gap lower bound
   (`darkSubspaceScalarLowerBound`, `brightSubspaceGapLowerBound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliWeightShells

/-! ## Section 1: Single-Site Pauli Commutator vs Projection Operator-Norm Equivalence -/

/-- Single-site Pauli commutator seminorm `δ_v(W) = max_{σ ∈ {X, Y, Z}} ‖[W, σ_v]‖`
(`general_graph_normal_form.tex`, Eq. `eq:single-site-pauli-twirl-equivalence`). -/
def singleSitePauliMaxCommutator (cX cY cZ : ℝ) : ℝ :=
  max cX (max cY cZ)

/-- Single-site Pauli projection triangle upper bound `(‖[W, X_v]‖ + ‖[W, Y_v]‖ + ‖[W, Z_v]‖) / 4`
for `‖Π_{v}(W)‖` (`general_graph_normal_form.tex`, Eq. `eq:single-site-pauli-twirl-equivalence`). -/
def singleSitePauliProjUpperBound (cX cY cZ : ℝ) : ℝ :=
  (cX + cY + cZ) / 4

/-- Single-site Pauli projection lower bound `δ_v(W) / 2` for `‖Π_{v}(W)‖`
(`general_graph_normal_form.tex`, Eq. `eq:single-site-pauli-twirl-equivalence`). -/
def singleSitePauliProjLowerBound (cX cY cZ : ℝ) : ℝ :=
  singleSitePauliMaxCommutator cX cY cZ / 2

/-! ## Section 2: Unconditional Operator-Norm Connected-Core Commutator Reduction -/

/-- Anisotropic connected-core commutator upper bound
`2 e^{-μ} C_core (∑_v ‖Π_{v}(W)‖ + (Δ / 2) ∑_v ‖[W, Z_v]‖)`
(`general_graph_normal_form.tex`, Eq. `eq:operator-norm-core-commutator-via-pauli-twirl`). -/
def anisotropicCoreCommutatorBound
    (mu C_core : ℝ) (Delta : ℕ) (siteProjSum zCommSum : ℝ) : ℝ :=
  2 * Real.exp (-mu) * C_core * (siteProjSum + ((Delta : ℝ) / 2) * zCommSum)

/-- Isotropic connected-core commutator upper bound
`2 (Δ + 1) e^{-μ} C_core ∑_v ‖Π_{v}(W)‖`
(`general_graph_normal_form.tex`, Eq. `eq:operator-norm-core-commutator-via-pauli-twirl`). -/
def isotropicCoreCommutatorBound
    (mu C_core : ℝ) (Delta : ℕ) (siteProjSum : ℝ) : ℝ :=
  2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * siteProjSum

/-- Pauli-derivation connected-core commutator upper bound
`(3 / 2) (Δ + 1) e^{-μ} C_core ∑_v δ_v(W)`
(`general_graph_normal_form.tex`, Eq. `eq:operator-norm-core-commutator-via-pauli-twirl`). -/
def pauliDerivationCoreCommutatorBound
    (mu C_core : ℝ) (Delta : ℕ) (deltaSum : ℝ) : ℝ :=
  (3 / 2) * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * deltaSum

/-! ## Section 3: Higher-Order Pauli Weight-Shell Parseval Identity and Two-Point Hierarchy -/

/-- Two-point Pauli correlation hierarchy upper bound for `Σ_{site}([W, Z])`:
`(3 (Δ + 1)^2 / (e μ)) C_core Σ_{site}(W) + 2 (Δ + 1) e^{-μ} C_core Σ_{pair}(W)`
(`general_graph_normal_form.tex`, Eq. `eq:two-point-correlation-hierarchy`). -/
def twoPointHierarchySiteBound
    (Delta : ℕ) (mu C_core sigmaSite sigmaPair : ℝ) : ℝ :=
  (3 * ((Delta : ℝ) + 1) ^ 2 / (Real.exp 1 * mu)) * C_core * sigmaSite +
    2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * sigmaPair

/-! ## Section 4: Dark-Subspace Scalar Block and Bright-Subspace Spectral Gap -/

/-- Dark-subspace scalar eigenvalue lower bound `(d_* / 4) N ω^2` for `λ_{dark, [m]}(ω)`
(`general_graph_normal_form.tex`, Eqs. `eq:dark-subspace-scalar-and-bright-gap`–`eq:bright-subspace-spectral-gap-bound`). -/
def darkSubspaceScalarLowerBound (d_star : ℝ) (N : ℕ) (omega : ℝ) : ℝ :=
  (d_star / 4) * (N : ℝ) * omega ^ 2

/-- Bright-subspace spectral gap lower bound `2 T + (d_* / 4) N ω^2` for
`P_{bright} H_{[m]}(ω) P_{bright}`
(`general_graph_normal_form.tex`, Eq. `eq:bright-subspace-spectral-gap-bound`). -/
def brightSubspaceGapLowerBound (T d_star : ℝ) (N : ℕ) (omega : ℝ) : ℝ :=
  2 * T + (d_star / 4) * (N : ℝ) * omega ^ 2

end QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliWeightShells
