import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
/-!
# Zero-Field Filter Core-Norm and Fixed-Order Rotated Jet Budget Model

This module defines the connected-core decomposition model, the intensive site-wise
core weight and core norm bound predicate (`norm_{core, μ}`), the zero-field right-logarithmic
filter contraction factors, the core-loss commutator and Fréchet derivative budget factors,
and the third-order rotated jet budget from Proposition `prop:zero-field-filter-and-cubic-jet`
of `general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-- A finite connected-core decomposition over a vertex type `V` and core index type `CoreIdx`,
recording each core's vertex support `coreSupport Q` and non-negative operator norm weight
`coreComponentNorm Q`. -/
structure ConnectedCoreDecomposition (V CoreIdx : Type*) [DecidableEq V] [Fintype CoreIdx] where
  coreSupport : CoreIdx → Finset V
  coreComponentNorm : CoreIdx → ℝ
  nonempty_support : ∀ Q : CoreIdx, (coreSupport Q).Nonempty
  nonneg_norm : ∀ Q : CoreIdx, 0 ≤ coreComponentNorm Q

/-- Site-wise intensive core weight at decay rate `μ : ℝ` and vertex `v : V`:
`∑_{Q ∋ v} exp (μ * |Q|) * w(Q)` (Eq. `norm_{core, μ}` in `sections/general_graph_normal_form.tex`). -/
def siteCoreWeight {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) (w : CoreIdx → ℝ) (μ : ℝ) (v : V) : ℝ :=
  ∑ Q ∈ Finset.univ.filter (fun Q => v ∈ coreSupport Q),
    Real.exp (μ * ((coreSupport Q).card : ℝ)) * w Q

/-- Predicate asserting that the intensive core norm `sup_v siteCoreWeight coreSupport w μ v`
is bounded above by `C`. -/
def IsCoreNormBounded {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) (w : CoreIdx → ℝ) (μ C : ℝ) : Prop :=
  ∀ v : V, siteCoreWeight coreSupport w μ v ≤ C

/-- Zero-field filter mass contraction factor `∫_ℝ κ(t) dt = 1 / 12`
from Lemma `lem:exact-right-logarithmic-flow` and Proposition `prop:zero-field-filter-and-cubic-jet`. -/
def zeroFieldFilterFactor : ℝ := 1 / 12

/-- Explicit rational upper bound `1 / 96` for the first-moment integral
`∫_ℝ |t| κ(t) dt = ζ(3) / (4 π^3) < 1 / 96` of the right-logarithmic filter kernel. -/
def zeroFieldFirstMomentBound : ℝ := 1 / 96

/-- Zero-field diagonal commutator core-loss factor `4 * Δ * T / (e * σ)`
from Eq. `eq:zero-field-filter-core-bounds` of `sections/general_graph_normal_form.tex`. -/
def zeroFieldCommutatorFactor (Δ T σ : ℝ) : ℝ :=
  4 * Δ * T / (Real.exp 1 * σ)

/-- General core-norm commutator factor `2 / (e * σ₁ * σ₂ * (μ + σ₁ + σ₂))`. -/
def coreCommutatorFactor (μ σ₁ σ₂ : ℝ) : ℝ :=
  2 / (Real.exp 1 * σ₁ * σ₂ * (μ + σ₁ + σ₂))

/-- Zero-field Fréchet derivative core-norm factor
`1 / (24 * e * σ₁ * σ₂ * (μ + σ₁ + σ₂)) = (1 / 48) * coreCommutatorFactor μ σ₁ σ₂`. -/
def zeroFieldFrechetFactor (μ σ₁ σ₂ : ℝ) : ℝ :=
  1 / (24 * Real.exp 1 * σ₁ * σ₂ * (μ + σ₁ + σ₂))

/-- Core-norm budget for the third-order logarithmic flow coefficient `H_3` from
`3 H_3 = -C_{+,2} + (1/2)([2TL, C_{-,2}] + [H_1, C_{-,1}] + [H_2, C_{-,0}]) - W_2`
(Eq. `eq:third-order-flow-at-zero`). -/
def thirdOrderFlowCoreBudget
    (cPlus2 adL_cMinus2 comm_H1_cMinus1 comm_H2_cMinus0 w2 : ℝ) : ℝ :=
  (1 / 3) * (cPlus2 + (1 / 2) * (adL_cMinus2 + comm_H1_cMinus1 + comm_H2_cMinus0) + w2)

/-- Intensive core-norm budget for the third-order rotated jet
`Q_3 = H_3 + i [H_2, S] - (1/3) [[H_1, S], S]` combining Eq. `eq:third-order-flow-at-zero`
and Eq. `eq:cubic-jet-formula` in Proposition `prop:zero-field-filter-and-cubic-jet`. -/
def cubicJetCoreBudget
    (cPlus2 adL_cMinus2 comm_H1_cMinus1 comm_H2_cMinus0 w2 comm_H2_S doubleComm_H1_S : ℝ) : ℝ :=
  thirdOrderFlowCoreBudget cPlus2 adL_cMinus2 comm_H1_cMinus1 comm_H2_cMinus0 w2 +
    comm_H2_S + (1 / 3) * doubleComm_H1_S

end QuantumAlgorithmResearch.LCHSCommutatorScaling
