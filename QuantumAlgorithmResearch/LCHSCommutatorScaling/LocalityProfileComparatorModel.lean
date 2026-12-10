import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
/-!
# Overlapping-Local Interaction Profile and Paid Suzuki Comparator Model

This module defines the overlapping-local termwise defect mass upper bound, transport majorant,
right-relative generator disk quadratic bound, bipartite graph nested-commutator budgets, and
growing-order paid Suzuki comparator step and stage perturbation bounds from
`locality_profile.tex`
and
`suzuki_comparison.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalityProfileComparator

/-! ## Section 1: Overlapping-Local Termwise Defect Mass & Transport Majorant -/

/-- Coarse cubic termwise double-commutator mass upper bound `24 N q² g³`
(`locality_profile.tex`, Eq. `eq:local-defect-mass`, line 46). -/
def localDefectMassUpperBound (N q : ℕ) (g : ℝ) : ℝ :=
  24 * (N : ℝ) * (q : ℝ) ^ 2 * g ^ 3

/-- Transport majorant `(2 q g)^j (j + 2)! / (2 (1 - 2 q g τ)^(j + 3))` for a seed supported on at
most `3 q` sites after total transport time `τ` and `j` fixed `ad_G` insertions
(`locality_profile.tex`, Lemma `lem:local-transport`, Eq. `eq:local-transport-majorant`, line 56). -/
def localTransportMajorant (q : ℕ) (g tau : ℝ) (j : ℕ) : ℝ :=
  ((2 * (q : ℝ) * g) ^ j * ((Nat.factorial (j + 2)) : ℝ)) /
    (2 * (1 - 2 * (q : ℝ) * g * tau) ^ (j + 3))

/-- Right-relative generator disk quadratic bound
`(d_budget / 8) (8 + 48 q g |z| + 64 q² g² |z|²)` on `|z| ≤ (64 q g)⁻¹`
(`locality_profile.tex`, Lemma `lem:local-generator-disk`, line 161). -/
def localGeneratorDiskQuadratic (d_budget : ℝ) (q : ℕ) (g z_abs : ℝ) : ℝ :=
  (d_budget / 8) * (8 + 48 * (q : ℝ) * g * z_abs + 64 * (q : ℝ) ^ 2 * g ^ 2 * z_abs ^ 2)

/-- Bipartite graph Hamiltonian double-commutator budget `D_H = 16 |E| ω²`
(`locality_profile.tex`, line 292). -/
def bipartiteDefectH (E : ℕ) (omega : ℝ) : ℝ :=
  16 * (E : ℝ) * omega ^ 2

/-- Bipartite graph Lindbladian double-commutator budget `D_L = 4 ω ∑_v deg(v)²`
(`locality_profile.tex`, line 293). -/
def bipartiteDefectL (degSqSum : ℕ) (omega : ℝ) : ℝ :=
  4 * omega * (degSqSum : ℝ)

/-! ## Section 2: Growing-Order Paid Suzuki Native Comparator (`suzuki_comparison.tex`) -/

/-- Unmerged elementary exponential count `L_s = 3 · 5^(s - 1)` for order-`2 s` Suzuki recursion
(`suzuki_comparison.tex`, line 23). -/
def suzukiElementaryCount (s : ℕ) : ℕ :=
  3 * 5 ^ (s - 1)

/-- Explicit growing-order Suzuki native comparator step error bound
`(3 L_s N g T / (2 s + 1)) (4 q g L_s T / r)^(2 s)`
(`suzuki_comparison.tex`, Proposition `prop:suzuki-native-comparator`,
Eq. `eq:suzuki-explicit-error`, lines 68–70). -/
def suzukiExplicitStepError (s N q : ℕ) (g T r : ℝ) : ℝ :=
  (3 * (suzukiElementaryCount s : ℝ) * (N : ℝ) * g * T / (2 * (s : ℝ) + 1)) *
    (4 * (q : ℝ) * g * (suzukiElementaryCount s : ℝ) * T / r) ^ (2 * s)

/-- Rational stage map `x ↦ (4 - x)⁻¹` on `[1, 2]` (`suzuki_comparison.tex`,
Lemma `lem:suzuki-rational-stages`, line 116). -/
def suzukiStageMap (x : ℝ) : ℝ :=
  (4 - x)⁻¹

/-- Center stage coefficient `q_j = 1 - 4 p_j` (`suzuki_comparison.tex`, lines 19 and 118). -/
def suzukiCenterStage (p : ℝ) : ℝ :=
  1 - 4 * p

/-- Rational stage tolerance `δ_c = η / (128 (1 + T) L_s Ω)`
(`suzuki_comparison.tex`, line 170). -/
def suzukiStageTolerance (eta T L_s Omega : ℝ) : ℝ :=
  eta / (128 * (1 + T) * L_s * Omega)

/-- Stage perturbation upper bound `T L_s Ω δ_c`
(`suzuki_comparison.tex`, Eq. `eq:suzuki-stage-perturbation`, line 107). -/
def suzukiStagePerturbation (T L_s Omega delta_c : ℝ) : ℝ :=
  T * L_s * Omega * delta_c

/-- Four-part Suzuki finite graph-state block error sum (grid error, row error, weighted ideal +
stage-rounding error, and selection-word synthesis error)
(`suzuki_comparison.tex`, Theorem `thm:suzuki-finite-graph-state`, line 245). -/
def suzukiFourPartBlockError
    (grid_err row_err sim_round_err synth_err : ℝ) : ℝ :=
  grid_err + row_err + sim_round_err + synth_err

end QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalityProfileComparator
