module

public import QuantumAlgorithmResearch.Concepts.BitWordCompiler.PaidPointwiseScale
import Lean.Elab.Tactic.Omega

/-! # Physical scale receipt for the nontrivial pointwise fixture -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepPointwiseScale

open Turing.TM2to1
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.PaidPointwiseScale

/-- The scale shift of the actual positive magnitude thirty and binary
precision two produces the signed scale 120 on the occupied bank. It clears
its scratch, and does not change the mass and last-weight words. -/
theorem physical_fixture (first : PhysicalConfig (Fin 2))
    (linked : TrCfg (⟨some (.count .borrow), (false, none),
      store (2 : ℕ).bits [] (30 : ℕ).bits (stackPair (600 : ℕ).bits (240 : ℕ).bits)⟩ :
        Config (Fin 2)) first) :
    ∃ last, SourceTrace (tr program) first last 164 0 ∧
      TrCfg (⟨none, (false, none),
        store [] [] (false :: (120 : ℕ).bits) (stackPair (600 : ℕ).bits (240 : ℕ).bits)⟩ :
          Config (Fin 2)) last := by
  obtain ⟨last, clock, htrace, hlinked, _, hcost⟩ := shift_physical 30 2 (by omega)
    (stackPair (600 : ℕ).bits (240 : ℕ).bits) (false, none) first linked
  change clock + 18 = 182 at hcost
  have hclock : clock = 164 := by omega
  exact ⟨last, hclock ▸ htrace, hlinked⟩

/-- The materialized G106 magnitude and precision publish the original scale
at its exact charge while retaining every caller bank. -/
theorem g106_scale {K : Type} [DecidableEq K] (keep : K → Bits) (first : PhysicalConfig K)
    (linked : TrCfg (⟨some (.count .borrow), (false, none),
      store (11 : ℕ).bits [] (32800 : ℕ).bits keep⟩ : Config K) first) :
    ∃ last, SourceTrace (tr program) first last 1233 0 ∧
      TrCfg (⟨none, (false, none),
        store [] [] (false :: (67174400 : ℕ).bits) keep⟩ : Config K) last := by
  obtain ⟨last, clock, htrace, hlinked, _, hcost⟩ :=
    shift_physical 32800 11 (by omega) keep (false, none) first linked
  change clock + 78 = 1311 at hcost
  have hclock : clock = 1233 := by omega
  exact ⟨last, hclock ▸ htrace, hlinked⟩

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepPointwiseScale
