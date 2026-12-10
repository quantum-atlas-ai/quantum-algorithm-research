module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeStaticFrameCost

/-! # Occupied destination cost for the actual read-only FrameCopy -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepStaticFrame

open Turing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeStaticFrameCost

/-- A three-bit framed copy retains the actual source and the two-bit
destination suffix. Those live bits add 32 shared-head clocks. -/
theorem frame_copy_retains_occupied_suffix (v : Symbol) :
    let payload : Bits := [false, true, true]
    (∃ ticks,
      stackRun FrameCopy.program ticks
          ⟨some (.copy false .emit), v, FrameCopy.store payload.reverse [] [] [] [] []⟩ =
        some ⟨none, none, FrameCopy.store payload.reverse [] [] [] [] (framed payload)⟩ ∧
      stackRunClock FrameCopy.program ticks
          ⟨some (.copy false .emit), v, FrameCopy.store payload.reverse [] [] [] [] []⟩ = 548) ∧
    (∃ ticks,
      stackRun FrameCopy.program ticks
          ⟨some (.copy false .emit), v, FrameCopy.store payload.reverse [] [] [] [] [true, false]⟩ =
        some ⟨none, none, FrameCopy.store payload.reverse [] [] [] []
          (framed payload ++ [true, false])⟩ ∧
      stackRunClock FrameCopy.program ticks
          ⟨some (.copy false .emit), v, FrameCopy.store payload.reverse [] [] [] [] [true, false]⟩ =
        580) := by
  let payload : Bits := [false, true, true]
  have h0 : frameBill payload.length ([] : Bits).length = 548 := by decide
  have h2 : frameBill payload.length ([true, false] : Bits).length = 580 := by decide
  constructor
  · simpa only [h0, List.append_nil] using frame_copy_exact payload [] v
  · simpa only [h2] using frame_copy_exact payload [true, false] v

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepStaticFrame
