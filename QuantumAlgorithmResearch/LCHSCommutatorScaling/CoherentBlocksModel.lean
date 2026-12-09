import QuantumAlgorithmResearch.LCHSCommutatorScaling.PointwiseWindowModel
import Mathlib.Data.Finset.Lattice.Fold
/-!
# Coherent Frequency Blocks with a Common Decay Rate — Model

This module defines the direct-sum block conditioning quantities (`maxBlockRadius`,
`jointBlockConditionFactor`), the shared rational norm/pointwise proxies and dyadic
amplification window (`sharedMaxNormProxy`, `sharedMaxPointwiseProxy`,
`sharedCoherentWindowRatio`, `sharedCoherentWindowBits`, `sharedCoherentWindow`),
the attenuation flag parameter (`blockAttenuationParam`), the $J$-independent block error
decomposition budget (`blockErrorBudget`), and the multi-decay block conditioning
functional (`multiDecayBlockConditioning`) from Section `sec:coherent-blocks`
(`coherent_blocks.tex`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Maximum block radius `R_* = max_j R_j` across `J + 1` frequency blocks
(`coherent_blocks.tex`, line 20). -/
def maxBlockRadius {J : ℕ} (R : Fin (J + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty R

/-- Joint condition factor `χ_* = R_*²` of the coherent direct sum
(`coherent_blocks.tex`, line 20 and Lemma `blocks:conditioning`). -/
def jointBlockConditionFactor {J : ℕ} (R : Fin (J + 1) → ℝ) : ℝ :=
  (maxBlockRadius R) ^ 2

/-- Rational `ℓ₁` coefficient mass proxy `β_j = |c₀_j| + |c₁_j| + |d'_j|` for block `j`
(`coherent_blocks.tex`, line 60). -/
def blockNormProxy {J : ℕ} (c₀ c₁ d' : Fin (J + 1) → ℚ) (j : Fin (J + 1)) : ℚ :=
  rationalNormProxy (c₀ j) (c₁ j) (d' j)

/-- Shared maximum rational norm proxy `α = max_j β_j` across all `J + 1` blocks
(`coherent_blocks.tex`, Eq. `blocks:shared-parameters`). -/
def sharedMaxNormProxy {J : ℕ} (c₀ c₁ d' : Fin (J + 1) → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (blockNormProxy c₀ c₁ d')

/-- Shared maximum rational pointwise radius proxy `R̂ = max_j (2 + 2 |d'_j|)` across all
`J + 1` blocks (`coherent_blocks.tex`, Eq. `blocks:shared-parameters`). -/
def sharedMaxPointwiseProxy {J : ℕ} (d' : Fin (J + 1) → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => rationalPointwiseProxy (d' j))

/-- Shared rational window ratio `4 α R̂` driving the joint dyadic amplification window
(`coherent_blocks.tex`, Eq. `blocks:shared-parameters`). -/
def sharedCoherentWindowRatio {J : ℕ} (c₀ c₁ d' : Fin (J + 1) → ℚ) : ℚ :=
  4 * sharedMaxNormProxy c₀ c₁ d' * sharedMaxPointwiseProxy d'

/-- Shared coherent amplification window bit width `prec(4 α R̂)`
(`coherent_blocks.tex`, Eq. `blocks:shared-parameters`). -/
def sharedCoherentWindowBits {J : ℕ} (c₀ c₁ d' : Fin (J + 1) → ℚ) : ℕ :=
  rationalPrecisionBits (sharedCoherentWindowRatio c₀ c₁ d')

/-- Shared dyadic coherent amplification window `M = 2 ^ prec(4 α R̂)`
(`coherent_blocks.tex`, Eq. `blocks:shared-parameters`). -/
def sharedCoherentWindow {J : ℕ} (c₀ c₁ d' : Fin (J + 1) → ℚ) : ℕ :=
  2 ^ sharedCoherentWindowBits c₀ c₁ d'

/-- Attenuation flag parameter `q_j = 1 - (β_j / α)²` so that the zero-flag amplitude is
`√(1 - q_j) = β_j / α` (`coherent_blocks.tex`, Eq. `blocks:attenuation`). -/
def blockAttenuationParam (β α : ℝ) : ℝ :=
  1 - (β / α) ^ 2

/-- Three-term triangle-inequality budget for a single block `‖α a'_j A_j - F_j‖`
from `α (a'_j - β_j / α) A_j + β_j (A_j - G_j / β_j) + (G_j - F_j)`
(`coherent_blocks.tex`, Eq. `blocks:native-error`). -/
def blockErrorBudget (α err_att norm_Aj β_j err_A err_G : ℝ) : ℝ :=
  α * err_att * norm_Aj + β_j * err_A + err_G

/-- Pairwise conditioning factor `exp ((a_k - a_j) t) R_j R_k` for blocks with distinct
decay rates `a_j, a_k` (`coherent_blocks.tex`, Proposition `blocks:different-decays`,
Eq. `blocks:different-conditioning`). -/
def multiDecayBlockConditioning {K : ℕ} (a R : Fin (K + 1) → ℝ) (t : ℝ)
    (j k : Fin (K + 1)) : ℝ :=
  Real.exp ((a k - a j) * t) * R j * R k

/-- Time-uniform oscillatory block condition factor `((ω + a) / √(ω² - a²))² = (ω + a)² / (ω² - a²)`
for a single block with parameters `(a, ω)`. -/
def oscillatoryBlockConditionFactor (a ω : ℝ) : ℝ :=
  ((ω + a) ^ 2) / (ω ^ 2 - a ^ 2)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
