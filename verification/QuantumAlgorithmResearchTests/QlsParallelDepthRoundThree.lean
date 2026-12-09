module

import QuantumAlgorithmResearch.QlsParallelDepth.ContractiveHistory

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open QuantumAlgorithmResearch.QlsParallelDepth.Contractive

namespace QuantumAlgorithmResearchTests.QlsParallelDepthRoundThree

/-- A real contraction bounds the norm after one step, including signed entries. -/
theorem realStep {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (x : J → ℝ)
    (row : ∀ i, ∑ j, |C i j| ≤ 1) (col : ∀ j, ∑ i, |C i j| ≤ 1) :
    (∑ i, (∑ j, C i j * x j) ^ 2) ≤ ∑ j, (x j) ^ 2 :=
  schurContraction C x row col

/-- The complex transition keeps phases and allows independent finite row and column types. -/
theorem complexStep {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℂ) (x : J → ℂ)
    (row : ∀ i, ∑ j, ‖C i j‖ ≤ 1) (col : ∀ j, ∑ i, ‖C i j‖ ≤ 1) :
    (∑ i, ‖∑ j, C i j * x j‖ ^ 2) ≤ ∑ j, ‖x j‖ ^ 2 :=
  schurContractionComplex C x row col

/-- The compensated clock amplitude recovers the damped result after every bridge. -/
theorem branchAmplitude {d ρ : ℝ} (hd : 0 < d) (r j : ℕ) (z : ℝ) :
    (ρ ^ j * d ^ ((j - 1) / r)) * (d ^ ((j - 1) / r))⁻¹ * z = ρ ^ j * z :=
  bellPreweight hd r j z

/-- The segment budget dominates each compensated weight by a geometric term. -/
theorem branchBudget {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (r j : ℕ) (pay : b * ρ ^ r ≤ 1) :
    b ^ ((j - 1) / r) * (ρ ^ j) ^ 2 ≤ ρ ^ j :=
  compensatedEnvelope hb hρ hρ₁ r j pay

/-- The lower bound applies to the normalized mass including the initial unit branch. -/
theorem trialSuccess {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (r T : ℕ) (hT : 0 < T) (pay : b * ρ ^ r ≤ 1)
    (g : ℕ → ℝ) (g0 : g 0 = 1) (hg : ∀ j, 0 ≤ g j) :
    1 - ρ ≤ (∑ j ∈ Finset.range T, (ρ ^ j) ^ 2 * g j) /
      (∑ j ∈ Finset.range T, b ^ ((j - 1) / r) * (ρ ^ j) ^ 2) :=
  contractiveSuccess hb hρ hρ₁ r T hT pay g g0 hg

/-- Successful joins cancel the speculative multiplier in each tail clock mass. -/
theorem acceptedTailMass {d ρ Z : ℝ} (hd : 0 < d) (r j : ℕ) :
    (d ^ ((j - 1) / r) * (ρ ^ j) ^ 2 / Z) * (d ^ ((j - 1) / r))⁻¹ =
      (ρ ^ j) ^ 2 / Z :=
  classicalProposalMass hd r j

/-- The remaining probability times the conditional head law gives the target head mass. -/
theorem assignedHeadMass (head tail w : ℝ) (hh : 0 < head) (ht : 0 ≤ tail) :
    (1 - tail / (head + tail)) * (w / head) = w / (head + tail) :=
  classicalFallbackMass head tail w hh ht

/-- The squared mass of the shifted tail is controlled even when later branches lose mass. -/
theorem omittedClockMass (ρ : ℝ) (M H : ℕ)
    (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (hmono : Antitone g) :
    (∑ j ∈ Finset.range H, (ρ ^ (M + j)) ^ 2 * g (M + j)) ≤
      (ρ ^ M) ^ 2 * ∑ j ∈ Finset.range (M + H), (ρ ^ j) ^ 2 * g j :=
  shiftedTail ρ M H g hg hmono

example : links 4 0 = 0 ∧ links 4 4 = 0 ∧ links 4 5 = 1 ∧ links 4 9 = 2 := by
  decide

#print axioms realStep
#print axioms complexStep
#print axioms branchAmplitude
#print axioms branchBudget
#print axioms trialSuccess
#print axioms acceptedTailMass
#print axioms assignedHeadMass
#print axioms omittedClockMass

#print axioms schurContraction
#print axioms schurContractionComplex
#print axioms bellPreweight
#print axioms compensatedEnvelope
#print axioms contractiveSuccess
#print axioms classicalProposalMass
#print axioms classicalFallbackMass
#print axioms shiftedTail

end QuantumAlgorithmResearchTests.QlsParallelDepthRoundThree
