module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetFourRailFramedReturn
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.NormalizedTargetFourRailFramedRankRegression

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

private theorem identityFramesUnitary :
    ∀ u : Fin 4, IsUnitaryMatrix ((fun _ => (1 : Operator 2)) u) :=
  fun _ => ⟨by simp, by simp⟩

example (s : Bool) :
    (ChoiMatrix ((fourRailFramedInstrument (fun _ => 1) identityFramesUnitary
      (Equiv.refl (Fin 4)) 1 0 (by simp) (by simp)).branch s)).rank = 16 :=
  four_rail_framed_choi_rank (fun _ => 1) identityFramesUnitary
    (Equiv.refl (Fin 4)) 1 0 (by simp) (by simp) s

run_cmd do
  for target in [``four_rail_framed_reference_flags_eq, ``four_rail_framed_reference_trace,
      ``four_rail_framed_choi_rank, ``four_rail_framed_needs_sixteen_labels] do
    for axiomName in ← Lean.collectAxioms target do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{target} uses {axiomName}"

end Qatlib.Tests.NormalizedTargetFourRailFramedRankRegression
