module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReplay

/-! # Strict consumer of the raw compiler and the resident tape's actual output -/

public section

namespace QuantumAlgorithmResearchTests.G14SprintReplayRegression

open Matrix
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.LCHSNormalizedPreparation G14SprintSetup SprintExecution.ThreeTerm G14SprintReplay Turing

/-- The same output word from a bounded rational compile determines the
restored resident scan, actual native dispatch, query and gate counts. -/
theorem raw_word_and_cache (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (h : compileRawBounded raw depth = some out)
    (B : Matrix (Reg out.wires) (Reg out.wires) ℂ) (source : QState (Reg out.wires)) :
    SourceTrace sequentialCacheProgram (sequentialCacheEntry (nativeWordBits out.forward))
      (sequentialCacheEntry (nativeWordBits out.forward))
      (2 * (nativeWordBits out.forward).length + 2) 0 ∧
      nativeCachedAttempt out.wires
        (sequentialCacheReads (2 * (nativeWordBits out.forward).length + 2)
          (sequentialCacheEntry (nativeWordBits out.forward))) =
        some (Step.query :: finiteCodeCircuit out.wires out.forward) ∧
      QueryCount (Step.query :: finiteCodeCircuit out.wires out.forward) = 1 ∧
      GateCount (Step.query :: finiteCodeCircuit out.wires out.forward) = out.forward.length ∧
      Run B (Step.query :: finiteCodeCircuit out.wires out.forward) source =
        nativeBlockMatrix out.wires out.prepare out.select *ᵥ (B *ᵥ source) ∧
      finiteCodeWordMatrix out.wires out.inverse = (finiteCodeWordMatrix out.wires out.forward)ᴴ :=
  g14BoundedRawReplay raw depth out h B source

end QuantumAlgorithmResearchTests.G14SprintReplayRegression
