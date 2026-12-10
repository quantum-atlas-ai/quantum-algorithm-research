module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFIndexedPhase
public import Qatlib.Concepts.CoherentSim.CoherentOAA.RobustCoherentImplementation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFIndexedPhase

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- Cartesian comparator thresholds for the collective frequency phase
give an error bound for the actual three-query cubic word. A signed
integer configuration label permits either a loss count or a field count. -/
theorem collective_frequency_phase_cubic_error {H I : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (U : Matrix H H ℂ) (R : Matrix H I ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hR : IsIsometry R)
    (energy : I → ℤ) (j : ℤ) (θ : ℝ)
    (p : ℕ) (r s : I → ℕ) (nr ns : I → Bool)
    (hr : ∀ i, r i ≤ 2 ^ p) (hs : ∀ i, s i ≤ 2 ^ p)
    (hblock : compress R U R = (1 / 2 : ℝ) • thresholdPhaseDiagonal p r s nr ns) :
    let z (i : I) := Complex.exp (((θ * (j : ℝ) * (energy i : ℝ) : ℝ) : ℂ) * Complex.I)
    let δ := 2 * (1 / 2 : ℝ) ^ p
    (∀ i, |(z i).re - thresholdPhaseSign (nr i) * (↑(r i) / (2 : ℝ) ^ p)| ≤
      (1 / 2 : ℝ) ^ p) →
    (∀ i, |(z i).im - thresholdPhaseSign (ns i) * (↑(s i) / (2 : ℝ) ^ p)| ≤
      (1 / 2 : ℝ) ^ p) →
    adjointQueryCount (coherentOAAWord R) = 3 ∧
      ‖compress R (coherentOAAOperator U R) R - Matrix.diagonal z‖ ≤ coherentOAAError δ := by
  intro z δ hre him
  have hz : Matrix.diagonal z ∈ Matrix.unitaryGroup I ℂ := by
    apply diagonal_mem_unitaryGroup
    intro i
    exact Complex.norm_exp_ofReal_mul_I (θ * (j : ℝ) * (energy i : ℝ))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hscale : (2 : ℝ) • compress R U R = thresholdPhaseDiagonal p r s nr ns := by
    rw [hblock, smul_smul]
    norm_num
  have henc : BlockEncoding (Matrix.diagonal z) U R R 2 δ := by
    refine ⟨hU, hR, hR, by norm_num, hδ, ?_⟩
    rw [hscale]
    exact thresholdPhaseDiagonal_error z p r s nr ns hr hs hre him
  exact ⟨(coherent_oaa_word_correct U R hR hU).2.1,
    (coherent_oaa_compressed_error (Matrix.diagonal z) U R δ hz henc).2⟩

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
