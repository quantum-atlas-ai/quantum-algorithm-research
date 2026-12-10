module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.SequentialCacheTape

/-! # Two real passes on one resident word -/

public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepSequentialReplay

open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open QuantumAlgorithmResearch.LCHSNormalizedPreparation

/-- The two chronological copies are read from the same three-bit tape
with a closed source trace and a bounded physical trace. -/
theorem existing_tape_replays_twice :
    let first := sequentialCacheEntry [true, false, true]
    SourceTrace sequentialCacheProgram first first 16 0 ∧
      sequentialCacheReads 16 first = [true, false, true, true, false, true] ∧
      ∃ ticks, 16 ≤ ticks ∧ ticks ≤ 48 ∧
        Trace (tm1Machine sequentialCacheProgram)
          (tm1Cfg sequentialCacheProgram first) (tm1Cfg sequentialCacheProgram first) ticks 0 :=
  sequentialCache_replay [true, false, true] 2

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepSequentialReplay
