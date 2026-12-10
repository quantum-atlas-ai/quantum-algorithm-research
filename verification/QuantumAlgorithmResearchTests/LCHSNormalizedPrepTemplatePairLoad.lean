module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeTemplatePairLoad

/-! # Strict physical consumer of the disjoint SELECT staging loader -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepTemplatePairLoad

open Turing.TM2to1
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeSelectInstallation

/-- Loading unequal words preserves both occupied suffixes at the physical
continuation and costs exactly 113 shared-head units. -/
theorem asymmetric_load_preserves_suffixes (first : PhysicalConfig)
    (hFirst : TrCfg (⟨some 0, some true,
      store [true, false, false] [true, true, false, false] [false] [true, false]⟩ : Config) first) :
    ∃ last, TrCfg (⟨some 2, none,
        store [] [] [false, false, true, false] [false, false, true, true, true, false]⟩ : Config) last ∧
      SourceTrace (tr program) first last 113 0 := by
  exact load_physical [true, false, false] [true, true, false, false] [false] [true, false]
    (some true) first hFirst

/-- The same input pays only 42 head units at the forward-only continuation
and preserves the complete staged backward word for a later first use. -/
theorem forward_only_keeps_the_backward_word (first : PhysicalConfig)
    (hFirst : TrCfg (⟨some 0, some true,
      store [true, false, false] [true, true, false, false] [false] [true, false]⟩ : Config) first) :
    ∃ last, TrCfg (⟨some 1, none,
        store [] [true, true, false, false] [false, false, true, false] [true, false]⟩ : Config) last ∧
      SourceTrace (tr program) first last 42 0 := by
  obtain ⟨hRun, hClock⟩ :=
    load_forward_exact [true, false, false] [true, true, false, false] [false] [true, false] (some true)
  obtain ⟨last, hLinked, hTrace⟩ := stack_execution_trace program 4 _ _ first hFirst hRun
  refine ⟨last, hLinked, ?_⟩
  change stackRunClock program 4 _ = 42 at hClock
  rw [hClock] at hTrace
  exact hTrace

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepTemplatePairLoad
