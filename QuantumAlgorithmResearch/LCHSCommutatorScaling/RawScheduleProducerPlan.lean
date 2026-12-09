import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleDAGExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePayloadProperties
set_option backward.isDefEq.respectTransparency false
/-! Composition of the fixed original-input producer. All definitions below
name proof-only command lists, frames and source-step bounds; the machine
program is the previously frozen `rawScheduleCompiled`. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

def rawScheduleCommandList : List Command :=
  ordinarySegmentCommands 10 23 ++
    [precision (fraction 32) (reg 138),bracket,promoteBracket false 33] ++
  ordinarySegmentCommands 34 4 ++ [precision (fraction 37) (reg 139)] ++
  ordinarySegmentCommands 38 3 ++ [precision (fraction 40) (reg 140),phasePrecision] ++
  ordinarySegmentCommands 41 4 ++ [precision (fraction 44) (reg 141),promoteBracket true 45] ++
  ordinarySegmentCommands 46 6 ++ [precision (fraction 51) (reg 142)] ++
  ordinarySegmentCommands 52 1 ++ [precision (fraction 52) (reg 143),retryFuel]

theorem raw_schedule_commands_exact : rawScheduleCommands=seqs rawScheduleCommandList := rfl

def ordinaryDAGCost (s : SchedulePayloads) : ℕ :=
  ordinarySegmentBudget s 10 23 + ordinarySegmentBudget s 34 4 +
  ordinarySegmentBudget s 38 3 + ordinarySegmentBudget s 41 4 +
  ordinarySegmentBudget s 46 6 + ordinarySegmentBudget s 52 1

def precisionDAGCost (s : SchedulePayloads) : ℕ :=
  (List.ofFn (fun j : Fin 6 =>
    let x := s.fractions (precisionFraction j)
    precisionMacroBound x.num x.den.toNat)).sum

def promotionCost (N D : ℕ) : ℕ := 5*N.bits.length+5*D.bits.length+13

def auxiliaryDAGCost (s : SchedulePayloads) : ℕ :=
  bracketMacroBound (s.fractions 28).num.toNat (s.fractions 28).den.toNat (s.precisions 0) +
  promotionCost s.bracket.high.toNat s.bracket.scale.toNat +
  promotionCost s.bracket.low.toNat s.bracket.scale.toNat +
  phasePrecisionMacroBound (s.precisions 1) (s.precisions 2) +
  retryFuelMacroBound (s.precisions 5)

def completeDAGCost (s : SchedulePayloads) : ℕ :=
  ordinaryDAGCost s + precisionDAGCost s + auxiliaryDAGCost s

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
