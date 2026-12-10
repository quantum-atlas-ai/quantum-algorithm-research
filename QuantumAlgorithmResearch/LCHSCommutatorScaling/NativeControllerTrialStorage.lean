import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTerminal
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialBoundary
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
/-! A single stable height bound survives each actual short trial endpoint.
In particular neither the native H^12 peak nor an accumulating per-attempt
height is used as the input to quadratic retry/terminal drains. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialStorage
open Turing

open scoped Classical BigOperators

def Bounded (S : Store) (bound : ℕ) : Prop := ∀ b,(S b).length ≤ bound

theorem sampled_bounded (S : Store) (bits : Bits) (active : Bool) (bound : ℕ)
    (hS : Bounded S bound) (hr : (samplerRound bits active).bits.length ≤ bound) :
    Bounded (TrialWord.sampledStore S bits active) bound := by
  intro b
  cases b <;> simp [TrialWord.sampledStore,samplerSelectedStore,samplingAfterCoinStore,
    SamplerTree.finalStore] <;> first | exact hS _ | exact hr

theorem sampled_round_length (w : ℕ) (bits : Bits) (active : Bool)
    (hlen : bits.length=w) : (samplerRound bits active).bits.length ≤ w := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (sampling_round_lt w bits active hlen)

theorem word_post_bounded (S : Store) (raw chronological : Bits) (bound : ℕ)
    (hS : Bounded S bound) (hraw : raw.length ≤ bound) (hc : chronological.length ≤ bound) :
    Bounded (WordPipeline.wordPost S raw chronological) bound := by
  have hN : Bounded (WordPipeline.nativePost S raw) bound := by
    intro b
    cases b <;> first
      | exact hS _
      | (simp only [WordPipeline.nativePost]; split
         · simpa only [List.length_reverse] using hraw
         · exact Nat.zero_le _)
  have hR := TrialResources.update_lengths_le (WordPipeline.nativePost S raw) .rawSnapshot raw
    bound hN hraw
  have hQ := TrialResources.frame_lengths_le parserCode WordPipeline.parser_ports_injective
    (Function.update (WordPipeline.nativePost S raw) .rawSnapshot raw)
    (Function.update (fun _ : NativeChronology.Parser.Bank => []) .output chronological.reverse)
    bound hR (by
      intro b
      by_cases hb : b=NativeChronology.Parser.Bank.output
      · subst b
        simpa only [Function.update_self,List.length_reverse] using hc
      · simp only [Function.update_of_ne hb,List.length_nil]
        exact Nat.zero_le _)
  exact TrialResources.update_lengths_le _ .chronologicalSnapshot chronological bound hQ hc

theorem dispatch_bounded (S : Store) (bound : ℕ) (hS : Bounded S bound) :
    Bounded (dispatchClearedStore S) bound := by
  intro b
  exact (dispatch_cleared_lengths S b).trans (hS b)

theorem readout_bounded (S : Store) (bound : ℕ) (hS : Bounded S bound) (h1 : 1 ≤ bound) :
    Bounded (Readout.finalStore S) bound :=
  TrialResources.update_lengths_le S (.operand 0) [true] bound hS h1

theorem after_trial_bounded (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (bound : ℕ) (h1 : 1 ≤ bound)
    (hS : Bounded S bound) (hr : (samplerRound bits active).bits.length ≤ bound)
    (hraw : raw.length ≤ bound) (hc : chronological.length ≤ bound) :
    Bounded (TrialBoundary.afterTrial S bits active raw chronological) bound := by
  exact readout_bounded _ bound
    (dispatch_bounded _ bound
      (word_post_bounded _ raw chronological bound (sampled_bounded S bits active bound hS hr)
        hraw hc)) h1

theorem after_remaining_bounded (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (left bound : ℕ)
    (hS : Bounded (TrialBoundary.afterTrial S bits active raw chronological) bound)
    (hl : left.bits.length ≤ bound) :
    Bounded (TrialBoundary.afterRemaining S bits active raw chronological left) bound :=
  TrialResources.update_lengths_le _ .remaining left.bits bound hS hl

theorem real_cleanup_prices (S : Store) (bound : ℕ) (hS : Bounded S bound) :
    trialPrefixCost S trialCleanup.length ≤ 17*(bound^2+3*bound+3) ∧
    terminalPrefixCost S finalCleanup.length ≤ finalCleanup.length*(bound^2+3*bound+3) :=
  ⟨trial_cleanup_cost_le S bound (fun b _ => hS b),terminal_cleanup_cost_le S bound hS⟩

theorem cleanup_quadratic (H k : ℕ) (hH : 1 ≤ H) :
    (k*H)^2+3*(k*H)+3 ≤ (k^2+3*k+3)*H^2 := by
  have h2 : H ≤ H^2 := by nlinarith only [hH]
  have h1 : 1 ≤ H^2 := Nat.one_le_pow 2 H hH
  have hm := Nat.mul_le_mul_left (3*k) h2
  have hc := Nat.mul_le_mul_left 3 h1
  nlinarith only [hm,hc]

theorem actual_cleanup_uniform (S : Store) (H k : ℕ) (hH : 1 ≤ H)
    (hS : Bounded S (k*H)) :
    trialPrefixCost S trialCleanup.length ≤ (17*(k^2+3*k+3))*H^2 ∧
    terminalPrefixCost S finalCleanup.length ≤
      (finalCleanup.length*(k^2+3*k+3))*H^2 := by
  obtain ⟨ht,hf⟩ := real_cleanup_prices S (k*H) hS
  have hq := cleanup_quadratic H k hH
  constructor
  · exact ht.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 17 hq)
  · exact hf.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left finalCleanup.length hq)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialStorage
