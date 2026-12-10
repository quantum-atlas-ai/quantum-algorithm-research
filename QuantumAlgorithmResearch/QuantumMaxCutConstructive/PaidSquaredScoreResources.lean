import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScore
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Whole-producer budgets for the actual squared-distance machine.

Each bound includes four coordinate-entry executions and all three physical
codec additions. Candidate specialization still assumes materialized matrices;
it does not generate the certified table from an index tape.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScoreResources

def entryBound (b c : ℕ) : ℕ := 4 * b + 4 * c + 12
def partialBound (b c : ℕ) : ℕ := 8 * b + 8 * c + 26
def inputBudget (b c : ℕ) : ℕ :=
  4 * PaidEntryFromCoordinates.inputBudget b c +
    2 * PaidFractionAdditionFromCodecs.inputBudget (entryBound b c) (entryBound b c) +
    PaidFractionAdditionFromCodecs.inputBudget (partialBound b c) (partialBound b c) + 1

theorem leaf_budget_bound {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) (row col : Bool) :
    PaidSquaredScore.leafBudget A B row col ≤ PaidEntryFromCoordinates.inputBudget b c :=
  PaidEntryFromCoordinates.budget_bound
    (hA (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)).1
    (hA (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)).2
    (hB (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)).1
    (hB (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)).2

theorem entry_value_bound {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) (row col : Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound
      (entryBound b c) (PaidSquaredScore.entryValue A B row col) :=
  RedundantPellSelection.entry_bound hA hB (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)

theorem partial_value_bound {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) (row : Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound
      (partialBound b c) (PaidSquaredScore.partialValue A B row) := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound
    (entry_value_bound hA hB row false) (entry_value_bound hA hB row true)
  have he : entryBound b c + entryBound b c + 2 = partialBound b c := by
    dsimp [entryBound, partialBound]
    omega
  simpa only [he, PaidSquaredScore.partialValue] using h

theorem budget_bound {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) :
    PaidSquaredScore.budget A B ≤ inputBudget b c := by
  have h00 := leaf_budget_bound hA hB false false
  have h01 := leaf_budget_bound hA hB false true
  have h10 := leaf_budget_bound hA hB true false
  have h11 := leaf_budget_bound hA hB true true
  have hp0 := PaidFractionAdditionFromCodecs.budget_bound
    (entry_value_bound hA hB false false) (entry_value_bound hA hB false true)
  have hp1 := PaidFractionAdditionFromCodecs.budget_bound
    (entry_value_bound hA hB true false) (entry_value_bound hA hB true true)
  have hf := PaidFractionAdditionFromCodecs.budget_bound
    (partial_value_bound hA hB false) (partial_value_bound hA hB true)
  dsimp only [PaidSquaredScore.budget, inputBudget]
  omega

theorem source_exec_bound {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSquaredScore.program (PaidSquaredScore.initial A B)
      ⟨none, default, PaidSquaredScore.finalState A B⟩ (inputBudget b c) :=
  (PaidSquaredScore.source_exec A B).mono (budget_bound hA hB)

theorem output_length_bound {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) :
    (PaidSquaredScore.finalState A B PaidSquaredScore.outputSlot).length ≤
      128 * b + 128 * c + 444 := by
  rw [PaidSquaredScore.output, List.length_reverse]
  have h := RedundantGridTable.encode_length (RedundantPellSelection.squared_bound hA hB)
  omega

def candidateBudget (b k : ℕ) : ℕ :=
  inputBudget b (RedundantGridTable.gridPolynomial (PellGateParameters.denominator k))

theorem candidate_source_exec {b : ℕ} (k : ℕ) {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A) (i : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSquaredScore.program
      (PaidSquaredScore.initial A (RedundantPellSelection.signed i.2
        (RedundantGridTable.certifiedTable k i.1)))
      ⟨none, default, PaidSquaredScore.finalState A (RedundantPellSelection.signed i.2
        (RedundantGridTable.certifiedTable k i.1))⟩ (candidateBudget b k) :=
  source_exec_bound hA (RedundantPellSelection.signed_bound
    (fun u v => RedundantGridTable.certified_bound k i.1 u v) i.2)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScoreResources
