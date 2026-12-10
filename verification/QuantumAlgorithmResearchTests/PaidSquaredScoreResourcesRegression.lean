import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScoreResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) :
    ∃ last : PaidSquaredScore.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSquaredScore.program (PaidSquaredScore.initial A B) last
        (4 * PaidEntryFromCoordinates.inputBudget b c +
          2 * PaidFractionAdditionFromCodecs.inputBudget
            (4 * b + 4 * c + 12) (4 * b + 4 * c + 12) +
          PaidFractionAdditionFromCodecs.inputBudget
            (8 * b + 8 * c + 26) (8 * b + 8 * c + 26) + 1) ∧
      last.l = none ∧
      last.stk (.final (.addition (.emit .output))) =
        (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse ∧
      (last.stk (.final (.addition (.emit .output)))).length ≤
        128 * b + 128 * c + 444 := by
  refine ⟨⟨none, default, PaidSquaredScore.finalState A B⟩, ?_, rfl, ?_, ?_⟩
  · simpa only [PaidSquaredScoreResources.inputBudget, PaidSquaredScoreResources.entryBound,
      PaidSquaredScoreResources.partialBound] using
      PaidSquaredScoreResources.source_exec_bound hA hB
  · simpa only [PaidSquaredScore.outputSlot, PaidFractionAdditionFromCodecs.outputSlot] using
      PaidSquaredScore.output A B
  · simpa only [PaidSquaredScore.outputSlot, PaidFractionAdditionFromCodecs.outputSlot] using
      PaidSquaredScoreResources.output_length_bound hA hB

-- Only the materialized candidate coordinates are machine input here. Their
-- production from the physical index is still a distinct obligation.
example {b : ℕ} (k : ℕ) {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A) (i : PellRationalSelection.Index k) :
    ∃ last : PaidSquaredScore.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSquaredScore.program
        (PaidSquaredScore.initial A (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1))) last
        (PaidSquaredScoreResources.inputBudget b
          (RedundantGridTable.gridPolynomial (PellGateParameters.denominator k))) ∧
      last.l = none ∧
      last.stk (.final (.addition (.emit .output))) =
        (RedundantGridTable.encode (RedundantPellSelection.scores k A i)).reverse := by
  refine ⟨⟨none, default, PaidSquaredScore.finalState A
    (RedundantPellSelection.signed i.2 (RedundantGridTable.certifiedTable k i.1))⟩,
    ?_, rfl, ?_⟩
  · simpa only [PaidSquaredScoreResources.candidateBudget] using
      PaidSquaredScoreResources.candidate_source_exec k hA i
  · simpa only [PaidSquaredScore.outputSlot, PaidFractionAdditionFromCodecs.outputSlot,
      RedundantPellSelection.scores] using PaidSquaredScore.output A
      (RedundantPellSelection.signed i.2 (RedundantGridTable.certifiedTable k i.1))
