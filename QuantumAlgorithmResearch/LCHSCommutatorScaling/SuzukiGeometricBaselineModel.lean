import Mathlib.Data.Real.Basic
/-!
# Commutator-Sensitive Suzuki Compositions and Geometric Patching Model

This module defines the Suzuki stage counts, variation majorants, commutator-sensitive step
error bounds, local unitary increment adjoint-Taylor tail bounds, local MPF step bounds, and
patched graph-state error budgets from
`suzuki_commutator.tex`
and
`geometric_patching.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.SuzukiGeometricBaseline

/-! ## Section 1: Commutator-Sensitive Pure Suzuki Compositions (`suzuki_commutator.tex`) -/

/-- Elementary Strang stage count `L_s = 3 · 5^(s - 1)` for order-`2 s` Suzuki recursion
(`suzuki_commutator.tex`, Lemma `lem:suzuki-variation`, line 18). -/
def suzukiStageCount (s : ℕ) : ℝ :=
  3 * (5 : ℝ) ^ (s - 1)

/-- Rational variation majorant `D̄_s = ((s + 1) / 2) (5 / 3)^(s - 1)` bounding `D_s = ∑ |c_ν|`
(`suzuki_commutator.tex`, Eq. `eq:suzuki-variation`, line 17). -/
def suzukiVariationMajorant (s : ℕ) : ℝ :=
  ((s : ℝ) + 1) / 2 * (5 / 3 : ℝ) ^ (s - 1)

/-- Stage-variation product `L_s D̄_s = (3 / 2) (s + 1) (25 / 3)^(s - 1)`
(`suzuki_commutator.tex`, Eq. `eq:suzuki-variation`, line 18). -/
def suzukiStageVariationProduct (s : ℕ) : ℝ :=
  (3 / 2 : ℝ) * ((s : ℝ) + 1) * (25 / 3 : ℝ) ^ (s - 1)

/-- Disk transport seed bound `(d_budget / 8) (8 D + 32 q g |z| D²)` bounding `‖K_P(z)‖`
on `|z| ≤ (32 q g D)⁻¹` (`suzuki_commutator.tex`, Theorem `thm:suzuki-commutator`, lines 76–79). -/
def suzukiDiskTransportSeedBound (d_budget D q g abs_z : ℝ) : ℝ :=
  (d_budget / 8) * (8 * D + 32 * q * g * abs_z * D ^ 2)

/-- Commutator-sensitive pure Suzuki step error bound
`(2 d_budget D̄_s / (2 s + 1)) |h|^(2 s + 1) (32 q g D̄_s)^(2 s - 2)`
(`suzuki_commutator.tex`, Eq. `eq:suzuki-commutator-step`, lines 41–43). -/
def suzukiCommutatorStepBound (d_budget D_bar h q g : ℝ) (s : ℕ) : ℝ :=
  (2 * d_budget * D_bar / (2 * (s : ℝ) + 1)) * |h| ^ (2 * s + 1) *
    (32 * q * g * D_bar) ^ (2 * s - 2)

/-- Combined weighted ideal simulation and stage-rounding error sum
(`suzuki_commutator.tex`, lines 175–178). -/
def suzukiIdealAndRoundingSum (δ_sim stage_round_err : ℝ) : ℝ :=
  δ_sim + stage_round_err

/-! ## Section 2: Local Unitary Increments & Geometric Patching (`geometric_patching.tex`) -/

/-- Adjoint Taylor tail bound `2 g_* (2 q g_* s)^ℓ / (1 - 2 q g_* s)` for a restricted prefix
generator (`geometric_patching.tex`, Lemma `lem:local-increments`, line 58). -/
def patchedAdjointTaylorTail (g_star q s : ℝ) (ℓ : ℕ) : ℝ :=
  2 * g_star * (2 * q * g_star * s) ^ ℓ / (1 - 2 * q * g_star * s)

/-- Quarter-ratio majorant `(8 / 3) g_* 4⁻ℓ` bounding `patchedAdjointTaylorTail` when
`0 ≤ 2 q g_* s ≤ 1 / 4` (`geometric_patching.tex`, line 59). -/
def patchedAdjointQuarterMajorant (g_star : ℝ) (ℓ : ℕ) : ℝ :=
  (8 / 3) * g_star * (4 : ℝ)⁻¹ ^ ℓ

/-- Single local unitary increment error bound `4⁻ℓ / (3 q)`
(`geometric_patching.tex`, Lemma `lem:local-increments`, lines 35 and 62). -/
def patchedSingleIncrementBound (q : ℝ) (ℓ : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ ^ ℓ / (3 * q)

/-- Raw local MPF step bound `6 (6 m + 1) 8⁻(2 m + 1)` before `r = B` multiplication
(`geometric_patching.tex`, Proposition `prop:patched-mpf-word`, line 97). -/
def patchedLocalMPFRawStepBound (m : ℕ) : ℝ :=
  6 * (6 * (m : ℝ) + 1) * (8 : ℝ)⁻¹ ^ (2 * m + 1)

/-- Simplified local MPF increment error majorant `6 m B 4⁻ᵐ`
(`geometric_patching.tex`, Proposition `prop:patched-mpf-word`, line 94). -/
def patchedLocalMPFMajorant (m B : ℕ) : ℝ :=
  6 * (m : ℝ) * (B : ℝ) * (4 : ℝ)⁻¹ ^ m

/-- Combined uniform node error summing the `2 a N` local MPF exponential errors and the
geometric patching error (`geometric_patching.tex`, lines 100–102). -/
def patchedCombinedNodeError (twoAN_local_err geom_err : ℝ) : ℝ :=
  twoAN_local_err + geom_err

/-- Four-part patched graph-state block error sum (weighted node error, Gaussian grid error,
threshold-row error, and projective word synthesis error)
(`geometric_patching.tex`, Theorem `thm:patched-graph-state`, lines 148–163). -/
def patchedFourPartBlockError
    (weighted_node_err grid_err row_err synth_err : ℝ) : ℝ :=
  weighted_node_err + grid_err + row_err + synth_err

end QuantumAlgorithmResearch.LCHSCommutatorScaling.SuzukiGeometricBaseline
