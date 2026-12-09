module

public import QuantumAlgorithmResearch.QlsParallelDepth.AsymptoticEndpoint
public import QuantumAlgorithmResearch.QlsParallelDepth.NativeRefinement
public import QuantumAlgorithmResearch.QlsParallelDepth.PackedRouter
public import QuantumAlgorithmResearch.QlsParallelDepth.SwapWord
public import QuantumAlgorithmResearch.QlsParallelDepth.GuardedBell
meta import QuantumAlgorithmResearch.QlsParallelDepth.TicketDecoder
meta import QuantumAlgorithmResearch.QlsParallelDepth.NativePlan
meta import QuantumAlgorithmResearch.QlsParallelDepth.NativeTicket
meta import QuantumAlgorithmResearch.QlsParallelDepth.RationalSinc

/-!
oq_verifies: qls-high-precision-parallel-depth

The native upper-block correctness and the high-precision lower
window share the same strict dependency closure.
-/

@[expose] public section

open QuantumAlgorithmResearch.QlsParallelDepth

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.QlsParallelDepthNative

#guard NativeTicket.ticket 4 (3 / 8) == 6
#guard NativePlan.rate 1 1 == 9
#guard TicketDecoder.lookup 5 (TicketDecoder.intervals 0 [(0, 2), (1, 0), (2, 4)]) == some 2
#guard RationalSinc.lowerMagnitude 0 1 == 1

-- The successful vector and final density use the same generated block.
#check NativeRefinement.uniform_native
-- The explicit external comparison is called at the actual width.
#check AsymptoticEndpoint.window_lower_unheralded

#print axioms AsymptoticEndpoint.dampingBits
#print axioms AsymptoticEndpoint.tail
#print axioms AsymptoticEndpoint.chain
#print axioms AsymptoticEndpoint.addressBits
#print axioms AsymptoticEndpoint.dimension
#print axioms AsymptoticEndpoint.width
#print axioms AsymptoticEndpoint.scales
#print axioms AsymptoticEndpoint.ChiaOnFamily
#print axioms AsymptoticEndpoint.numeric_gap
#print axioms AsymptoticEndpoint.eventual_numeric_gap
#print axioms AsymptoticEndpoint.dimension_card
#print axioms AsymptoticEndpoint.window_lower
#print axioms AsymptoticEndpoint.window_lower_unheralded
#print axioms EndpointLower.wholeOutput
#print axioms EndpointLower.hit_whole
#print axioms EndpointLower.unheralded_hit
#print axioms EndpointLower.depth_of_hit
#print axioms AsymptoticEndpoint.input_window
#print axioms RationalSinc.imagSign
#print axioms RationalSinc.sinSum
#print axioms RationalSinc.remainder
#print axioms RationalSinc.sin_error
#print axioms RationalSinc.lowerMagnitude
#print axioms RationalSinc.lowerMagnitude_error
#print axioms RationalSinc.square_error
#print axioms NativeWeights.piInterval
#print axioms NativeWeights.piInterval_contains
#print axioms NativeWeights.boxArgument
#print axioms NativeWeights.windowArgument
#print axioms NativeWeights.boxLower
#print axioms NativeWeights.product
#print axioms NativeWeights.weight
#print axioms NativeWeights.EnoughTerms
#print axioms NativeWeights.boxLower_le
#print axioms NativeWeights.weight_le
#print axioms NativeWeights.boxLoss
#print axioms NativeWeights.boxLoss_bound
#print axioms NativeWeights.factorLoss
#print axioms NativeWeights.sum
#print axioms NativeWeights.weightLoss
#print axioms NativeWeights.weightLoss_bound
#print axioms NativeWeights.factorLoss_decay
#print axioms TicketDecoder.intervalWord
#print axioms TicketDecoder.interval_correct
#print axioms TicketDecoder.interval_resources
#print axioms TicketDecoder.intervals
#print axioms TicketDecoder.lookup
#print axioms TicketDecoder.lookup_eq
#print axioms TicketDecoder.interval_bounds
#print axioms TicketDecoder.decoderWords
#print axioms TicketDecoder.decoder_work
#print axioms TicketDecoder.flagAmplitude
#print axioms TicketDecoder.flagAmplitude_eq
#print axioms TicketDecoder.controlledBlock
#print axioms TicketDecoder.controlledBlock_eq
#print axioms NativeTicket.ticket
#print axioms NativeTicket.counts
#print axioms NativeTicket.ticket_eq
#print axioms NativeTicket.counts_eq
#print axioms NativeTicket.success
#print axioms NativeTicket.success_bound
#print axioms NativeTicket.frequency
#print axioms NativeTicket.signed_weight
#print axioms NativeFilter.frequencyEquiv
#print axioms NativeFilter.weightAt
#print axioms NativeFilter.loss
#print axioms NativeFilter.loss_eq
#print axioms NativeFilter.branch_norm
#print axioms NativeFilter.block
#print axioms NativeFilter.block_bound
#print axioms NativeSparse.block
#print axioms NativeSparse.block_bound
#print axioms NativePlan.argumentBound
#print axioms NativePlan.stages
#print axioms NativePlan.bits
#print axioms NativePlan.certified
#print axioms NativePlan.rate
#print axioms NativePlan.rate_support
#print axioms NativePlan.rate_le
#print axioms NativePlan.decoder
#print axioms NativePlan.decoder_work
#print axioms NativeRefinement.gap
#print axioms NativeRefinement.gap_eq
#print axioms NativeRefinement.block
#print axioms NativeRefinement.block_bound
#print axioms NativeRefinement.coarse
#print axioms NativeRefinement.uniform_native
#print axioms SparseRefinement.binary
#print axioms SparseRefinement.layout
#print axioms SparseRefinement.address
#print axioms SparseRefinement.uniform_ideal_at_rate
#print axioms SparseCoarse.uniform_coarse_block_at_rate
#print axioms PackedRouter.sectors
#print axioms PackedRouter.step
#print axioms PackedRouter.step_address
#print axioms PackedRouter.step_involutive
#print axioms SwapWord.word
#print axioms SwapWord.run_word
#print axioms SwapWord.resources
#print axioms ControlHadamard.align
#print axioms ControlHadamard.word
#print axioms ControlHadamard.word_length
#print axioms ControlHadamard.resources
#print axioms ControlHadamard.run_word
#print axioms GuardedBell.word
#print axioms GuardedBell.resources
#print axioms GuardedBell.run_clean
#print axioms GuardedBell.adjoint_restores

end QuantumAlgorithmResearchTests.QlsParallelDepthNative
