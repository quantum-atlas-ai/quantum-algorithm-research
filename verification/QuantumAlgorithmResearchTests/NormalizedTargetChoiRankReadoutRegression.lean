module

import QuantumAlgorithmResearch.Concepts.QuantumCircuit.SuccessReadoutRank

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetChoiRankReadoutRegression

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

example {D M : ℕ} (U : Matrix (Fin M × Fin D) (Fin M × Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin D) ℂ)
    (seed : Fin M) (accept : Fin M → Bool) (reject : Fin M)
    (hreject : accept reject = false) :
    (ChoiMatrix (((readoutInstrument U hU seed).coarsen accept).branch true)).rank + 1 ≤ M :=
  choi_rank_add_one_le_physical_readout U hU seed accept reject hreject

end Qatlib.Tests.NormalizedTargetChoiRankReadoutRegression
