import Mathlib.Data.Real.Basic
/-!
# Weak-Coupling Interaction-Picture Star Patching Model

This module defines the interaction-picture star parameters, geometric commutator tail bound,
static local increment MPF split-norm and step budgets, four-part finite state-preparation
error budget, and dyadic weak-coupling parameters from
Theorem `thm:interaction-star-cutoff`, Theorem `thm:interaction-finite-state`, and
Corollary `cor:weak-coupling-bounded-degree` of
`interaction_star_patching.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.InteractionStarPatching

/-! ## Section 1: Interaction-Picture Star Parameters & Geometric Tail Cutoff -/

/-- Complete-star support size `q' = Δ + 1` for a graph of maximum degree `Δ`
(`interaction_star_patching.tex`, line 16). -/
def starSupportSize (Δ : ℕ) : ℕ :=
  Δ + 1

/-- Combined per-site star strength `g' = q' ω = (Δ + 1) ω`
(`interaction_star_patching.tex`, line 16). -/
def perSiteStarStrength (Δ : ℕ) (ω : ℝ) : ℝ :=
  (starSupportSize Δ : ℝ) * ω

/-- Slice time step `t = T / a` (`interaction_star_patching.tex`,
Eq. `eq:interaction-star-parameters`, line 31). -/
def sliceTime (T : ℝ) (a : ℕ) : ℝ :=
  T / (a : ℝ)

/-- Star commutator expansion ratio `χ = 2 q' g' t` on a single time slice of duration `t = T / a`
(`interaction_star_patching.tex`, Eq. `eq:interaction-star-parameters`, line 31). -/
def starExpansionRatio (Δ : ℕ) (ω T : ℝ) (a : ℕ) : ℝ :=
  2 * (starSupportSize Δ : ℝ) * perSiteStarStrength Δ ω * sliceTime T a

/-- Original-graph ball radius `2 ℓ + 1` for truncation order `ℓ`
(`interaction_star_patching.tex`, lines 39 and 57). -/
def starCutoffRadius (ℓ : ℕ) : ℕ :=
  2 * ℓ + 1

/-- Geometric commutator tail bound `2 N ω T χ^(ℓ + 1) / (1 - χ)` over all `a N` increments
(`interaction_star_patching.tex`, Eq. `eq:interaction-star-cutoff`, line 36). -/
def starCutoffTail (N : ℕ) (ω T χ : ℝ) (ℓ : ℕ) : ℝ :=
  2 * (N : ℝ) * ω * T * χ ^ (ℓ + 1) / (1 - χ)

/-- Quarter-ratio majorant `(8 / 3) N ω T (1 / 4)^(ℓ + 1)` bounding `starCutoffTail` when
`0 ≤ χ ≤ 1 / 4` (`1 / (1 - χ) ≤ 4 / 3`). -/
def starCutoffQuarterMajorant (N : ℕ) (ω T : ℝ) (ℓ : ℕ) : ℝ :=
  (8 / 3) * (N : ℝ) * ω * T * (1 / 4 : ℝ) ^ (ℓ + 1)

/-! ## Section 2: Static Local Increment MPF Budget & Combined Uniform Node Error -/

/-- Local cutoff-ball Hamiltonian split norm `M_* = B (ω + Δ R_grid)`
(`interaction_star_patching.tex`, Eq. `eq:interaction-local-mpf`, line 104). -/
def localBallSplitNorm (B Δ : ℕ) (ω R_grid : ℝ) : ℝ :=
  (B : ℝ) * (ω + (Δ : ℝ) * R_grid)

/-- Elementary MPF step error upper bound `6 m r 4⁻ᵐ` for a single static local exponential
(`interaction_star_patching.tex`, line 114). -/
def localStepUpperBound (m r : ℕ) : ℝ :=
  6 * (m : ℝ) * (r : ℝ) * (1 / 4 : ℝ) ^ m

/-- Target per-exponential error budget `3 δ / (64 a N)` across the `2 a N` static exponentials
(`interaction_star_patching.tex`, line 114). -/
def singleStaticExpErrorBudget (δ : ℝ) (a N : ℕ) : ℝ :=
  (3 * δ) / (64 * (a : ℝ) * (N : ℝ))

/-- Combined uniform node error summing the `2 a N` static exponential errors and the geometric
star-cutoff tail error (`interaction_star_patching.tex`, lines 117–119). -/
def combinedNodeError (twoAN_local_err tail_err : ℝ) : ℝ :=
  twoAN_local_err + tail_err

/-- Core native gate count expression `a N r B K_m d_node + (E + 1) d_node`
(`interaction_star_patching.tex`, Eq. `eq:interaction-native-cost`, line 126). -/
def nativeGateCoreCount (a N r B K_m d_node E : ℕ) : ℕ :=
  a * N * r * B * K_m * d_node + (E + 1) * d_node

/-! ## Section 3: Finite State-Preparation Error Budget & Weak-Coupling Dyadic Choice -/

/-- Target block-accuracy parameter `η = ε τ_0 / 2¹⁶ = ε τ_0 / 65536`
(`interaction_star_patching.tex`, Theorem `thm:interaction-finite-state`, line 141). -/
def finiteStatePrecisionEta (ε τ_0 : ℝ) : ℝ :=
  ε * τ_0 / 65536

/-- Node accuracy parameter `δ = η / 128`
(`interaction_star_patching.tex`, Theorem `thm:interaction-finite-state`, line 141). -/
def finiteStateNodeDelta (η : ℝ) : ℝ :=
  η / 128

/-- Four-part scaled block error summing weighted node error, grid error, row error, and
projective synthesis error (`interaction_star_patching.tex`, lines 159–169). -/
def scaledBlockTotalError (weighted_node_err grid_err row_err synth_err : ℝ) : ℝ :=
  weighted_node_err + grid_err + row_err + synth_err

/-- Explicit dyadic weak-coupling value `ω = 2⁻ᵉ`
(`interaction_star_patching.tex`, Corollary `cor:weak-coupling-bounded-degree`, line 202). -/
def dyadicCouplingValue (e : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ e

end QuantumAlgorithmResearch.LCHSCommutatorScaling.InteractionStarPatching
