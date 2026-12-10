module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetPurification
import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetFourRailDomination
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.NormalizedTargetPurificationRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped ComplexOrder

/-- Any pure joint-input error bound for the actual one-eighth paid
four-rail return holds on the original mixed joint input. Purification
preserves both masses and the dark target still has leakage one sixteenth. -/
theorem paid_four_rail_mixed_precision_of_pure
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (route : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (r : ℕ) (X : Matrix (Fin r × Fin 8) (Fin r × Fin 8) ℂ)
    (hX : X.PosSemidef) (htr : Matrix.trace X = 1) (ε : ℝ) :
    let S := fourRailIntermittentSuccess G hG route a b hn hc (1 / 8)
    let M := conjBranch (fourRailOriginalPhase G route a b)
    let A := ChannelAmplification S r X
    let B := ChannelAmplification M r X
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    (∀ (n : ℕ) (ψ : Fin n × Fin 8 → ℂ),
      let Y := Matrix.vecMulVec ψ (fun i => star (ψ i))
      Matrix.trace Y = 1 →
      Matrix.traceNorm (normalizedPositiveBranch (ChannelAmplification S n Y) -
        normalizedPositiveBranch (ChannelAmplification M n Y)) / 2 ≤ ε) →
    p ≤ 1 ∧ p = (7 / 8 : ℝ) * q + 1 / 16 ∧
    (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p = 1 / 16) ∧
    Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤ ε := by
  intro S M A B p q hPure
  obtain ⟨hCP, hTNI⟩ :=
    four_rail_intermittent_cptni G hG route a b hn hc (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨ψ, _, _, hTrY, _, _, hCap, hBoundary, hContract⟩ :=
    purification_transports_target_precision S M hCP hTNI
      (completelyPositive_conjBranch (fourRailOriginalPhase G route a b)) X hX
  obtain ⟨hMass, _, _⟩ :=
    four_rail_intermittent_reference_precision G hG route a b hn hc
      (1 / 8) (by norm_num) (by norm_num) r X hX htr
  change p = (1 - (1 / 8 : ℝ)) * q + (1 / 8 : ℝ) / 2 at hMass
  have hp : p = (7 / 8 : ℝ) * q + 1 / 16 := by
    rw [hMass]
    norm_num
  have hCap' : p ≤ 1 := by
    rw [htr, Complex.one_re] at hCap
    exact hCap
  have hLift := pure_amplified_bound_with_spectator S M ε hPure ψ (hTrY.trans htr)
  refine ⟨hCap', hp, ?_, hContract.trans hLift⟩
  intro hq
  obtain ⟨hzero, _⟩ := hBoundary hq
  refine ⟨hzero, ?_, ?_⟩
  · change B = 0 at hzero
    rw [hzero]
    simp [normalizedPositiveBranch]
  · rw [hp, hq, mul_zero, zero_add]

run_cmd do
  for n in [``purification_transports_target_precision, ``paid_four_rail_mixed_precision_of_pure] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses {a}"

end Qatlib.Tests.NormalizedTargetPurificationRegression
