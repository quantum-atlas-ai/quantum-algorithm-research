module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BitonicWords
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.GuardedProcess
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.CartesianHardGraph

/-!
oq_verifies: explicit-qls-query-to-gate-gap

Strict consumers of the padded batch word and of the query lower bound on the
complete fixed-weight product. The same output decoder is used at both ends
of the lower-bound edge law.
-/

@[expose] public section

open ExplicitQLS
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.ExplicitQLSFixedModel

/-- The resource statement for the generated sort word holds uniformly over
all record tables and all target bits supported by the padded batch. -/
theorem uniformBatchConsumer (m keyWidth payloadWidth : ℕ) :
    let circuit := BitonicWords.compileSort m keyWidth payloadWidth
    (circuit ++ circuit.reverse).length =
      (m * (m + 1) * 2 ^ (m - 1)) * (10 * keyWidth + 1 + 3 * payloadWidth) ∧
    (∀ (records : Fin (2 ^ m) → PaidScan.Record) (target : Fin (2 ^ m) → Bool) (i : Fin (2 ^ m)),
      let p := (PaidScan.sortRecord records (BitonicWords.comparators m) (Equiv.refl _)).1
      let sorted := fun j : ℕ => if hj : j < 2 ^ m then records (p ⟨j, hj⟩)
        else ⟨0, false, false⟩
      BitonicWords.readBatch m records target i =
        Bool.xor (target i) (if (records i).table then false
          else PaidScan.prefixBit sorted (p.symm i).val)) ∧
    (PaidScan.word (2 ^ m)).length = 3 * 2 ^ m :=
  ⟨BitonicWords.compileSort_roundtrip_count m keyWidth payloadWidth,
    fun records target i => (BitonicWords.readBatch_schedule m records target i).1,
    PaidScan.word_length _⟩

/-- The actual uniform batch resource count and the hard family's binary query
lower bound. The lower bound uses the fixed circuit's measured top-row sign
error on the full product, including inputs that may violate the spectrum promise. -/
theorem batchAndHardQueryConsumer (width keyWidth payloadWidth : ℕ)
    {blocks m low high : ℕ} (hb : 0 < blocks) (hl : low < high) (hs : high + low = m)
    [Nonempty (SparseHardFamily.Input blocks m low high)]
    {H : Type} [Fintype H] [DecidableEq H]
    (address : H → Option (SparseHardFamily.Index blocks m × Fin m)) (C : Circuit H)
    (hC : IsUnitaryCircuit C) (start : QState H) (hstart : Normalized start)
    (estimate : H → SparseHardFamily.Index blocks m → ℝ)
    (error : ℝ) (herror : error ≤ 3 / 8)
    (hr : (∑ q ∈ QueryProgress.directedEdges (@CartesianHardGraph.edge blocks m low high),
      QueryProgress.outcomeMass (Run (QueryProgress.oracle (CartesianHardGraph.phaseInput address) q.1)
        C start) (CartesianHardGraph.wrongAt estimate q)) /
          (QueryProgress.directedEdges (@CartesianHardGraph.edge blocks m low high)).card = error) :
    let circuit := BitonicWords.compileSort width keyWidth payloadWidth
    (circuit ++ circuit.reverse).length =
      (width * (width + 1) * 2 ^ (width - 1)) * (10 * keyWidth + 1 + 3 * payloadWidth) ∧
    (PaidScan.word (2 ^ width)).length = 3 * 2 ^ width ∧
    blocks * m * high ≤ 64 * QueryCount C * (high - low) :=
  ⟨(uniformBatchConsumer width keyWidth payloadWidth).1,
    (uniformBatchConsumer width keyWidth payloadWidth).2.2,
    CartesianHardGraph.hard_query_budget hb hl hs address C hC start hstart estimate error herror hr⟩

#print axioms BooleanSynthesis.Gate
#print axioms BooleanSynthesis.step
#print axioms BooleanSynthesis.run
#print axioms BooleanSynthesis.run_append
#print axioms BooleanSynthesis.step_involutive
#print axioms BooleanSynthesis.run_reverse
#print axioms BooleanSynthesis.Wire
#print axioms BooleanSynthesis.borrowBit
#print axioms BooleanSynthesis.borrowCell
#print axioms BooleanSynthesis.borrowCell_eval
#print axioms BooleanSynthesis.borrowWord
#print axioms BooleanSynthesis.borrowWord_count
#print axioms BooleanSynthesis.borrowPrefix
#print axioms BooleanSynthesis.borrowWord_preserves
#print axioms BooleanSynthesis.borrowWord_output
#print axioms BooleanSynthesis.natPrefix
#print axioms BooleanSynthesis.natPrefix_lt
#print axioms BooleanSynthesis.borrowPrefix_lt
#print axioms BooleanSynthesis.compareWord
#print axioms BooleanSynthesis.compareWord_eval
#print axioms BooleanSynthesis.compareWord_count
#print axioms BooleanSynthesis.swapCell
#print axioms BooleanSynthesis.swapCell_eval
#print axioms BooleanSynthesis.swapWord_eval
#print axioms BooleanSynthesis.comparatorWord
#print axioms BooleanSynthesis.comparatorWord_count
#print axioms BooleanSynthesis.comparatorWord_eval
#print axioms BitonicWords.lowerIndex
#print axioms BitonicWords.directedPair
#print axioms BitonicWords.compareLayer
#print axioms BitonicWords.compareStage
#print axioms BitonicWords.sortNetwork
#print axioms BitonicWords.pair_positions
#print axioms BitonicWords.network_positions
#print axioms BitonicWords.comparators
#print axioms BitonicWords.comparators_length
#print axioms BitonicWords.readBatch
#print axioms BitonicWords.network_count
#print axioms BitonicWords.NetworkWire
#print axioms BitonicWords.placeWire
#print axioms BitonicWords.placeGate
#print axioms BitonicWords.placed_run
#print axioms BitonicWords.compileSort
#print axioms BitonicWords.compileSort_count
#print axioms BitonicWords.compileSort_roundtrip_count
#print axioms BitonicWords.readBatch_schedule
#print axioms AdaptiveReadout.mass
#print axioms AdaptiveReadout.goodLaw
#print axioms AdaptiveReadout.mass_total
#print axioms AdaptiveReadout.mass_mono
#print axioms AdaptiveReadout.adaptive_good_mass
#print axioms AdaptiveReadout.adaptive_success_mass
#print axioms AdaptiveReadout.qpeLaw
#print axioms AdaptiveReadout.qpe_joint_windows
#print axioms GuardedProcess.History
#print axioms GuardedProcess.iterate
#print axioms GuardedProcess.iterate_congr
#print axioms GuardedProcess.Accurate
#print axioms GuardedProcess.guarded
#print axioms GuardedProcess.guarded_joint_accuracy
#print axioms SparseHardFamily.Index
#print axioms SparseHardFamily.Input
#print axioms SparseHardFamily.signBit
#print axioms SparseHardFamily.valueTag
#print axioms SparseHardFamily.decode
#print axioms SparseHardFamily.signBlock
#print axioms SparseHardFamily.decode_offDiagonal
#print axioms SparseHardFamily.top_support
#print axioms SparseHardFamily.ValueOp
#print axioms SparseHardFamily.valueWord
#print axioms SparseHardFamily.runValue
#print axioms SparseHardFamily.valueWord_simulates
#print axioms SparseHardFamily.bottomRhs
#print axioms SparseHardFamily.hard_solution
#print axioms SparseHardFamily.highLabel
#print axioms SparseHardFamily.signal
#print axioms SparseHardFamily.solution_label
#print axioms SparseHardFamily.hard_sign_error
#print axioms CartesianHardGraph.Slice
#print axioms CartesianHardGraph.RowEdge
#print axioms CartesianHardGraph.ChangesAt
#print axioms CartesianHardGraph.edge
#print axioms CartesianHardGraph.edge_symm
#print axioms CartesianHardGraph.full_degree
#print axioms CartesianHardGraph.masked_degree
#print axioms CartesianHardGraph.phaseInput
#print axioms CartesianHardGraph.edge_flips_label
#print axioms CartesianHardGraph.edgeRow
#print axioms CartesianHardGraph.wrongAt
#print axioms CartesianHardGraph.wrongAt_swap
#print axioms CartesianHardGraph.hard_query_budget
#print axioms uniformBatchConsumer
#print axioms batchAndHardQueryConsumer

end QuantumAlgorithmResearchTests.ExplicitQLSFixedModel
