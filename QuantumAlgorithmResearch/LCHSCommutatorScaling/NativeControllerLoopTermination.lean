import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialForest
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerLoopContinuation
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetupTransport
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Complete true termination of the fixed capped controller on original
inputs. This theorem does not yet assert the uniform polynomial exponent,
reference output equality, event legality, dataflow or success probability.
It executes every retry and reaches a true success/failure halt with all
classical banks empty, on every retained branch and every incoming matrix.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopTermination
open Matrix Turing

open scoped Classical

abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

def forestLeaves {n : ℕ} (w : ℕ)
    (paths : Bits → Bits → Bool → FineLabel.Outcome → Leaf n) : List (Leaf n) :=
  (SamplerTree.histories (localPhysicalQubits n)).flatMap fun resetBits =>
    (SamplerTree.histories w).flatMap fun bits => [false,true].flatMap fun active =>
      TrialCompletion.outcomes.map fun z => paths resetBits bits active z

theorem dirty_loop_stabilizes (A Ω T E Z : BinaryRationalInput)
    (hA : 0<A.value) (hAΩ : A.value<Ω.value) (hE : 0<E.value) (hE1 : E.value ≤ 1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) :
    ∀ (left cap : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
      0<left → TrialReentry.DirtyTrial S (originalFields A Ω T E Z n p q i₀)
        (NativeInitialized.windowBits A Ω T E Z) cap left n →
      HybridController.Frontier.Stabilizes lowered B LoopContinuation.Finished
        (samplerConfig trialEntry v S X) := by
  obtain ⟨D,_hD,hTrial⟩ := TrialForest.trial_forest_execution
  obtain ⟨e,hTrial⟩ := hTrial n
  let w := NativeInitialized.windowBits A Ω T E Z
  let fields := originalFields A Ω T E Z n p q i₀
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro cap v S X hpositive hDirty
    obtain ⟨left,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpositive)
    obtain ⟨initialU,initialPaths,wordU,wordPaths,_hInitialGood,hGood,hRun⟩ :=
      hTrial A Ω T E Z hA hAΩ hE hE1 hZ hZ1 p q i₀ B cap (left+1) v S X hDirty
    let paths := fun resetBits bits active z =>
      HybridController.Frontier.appendLeaf (initialPaths resetBits bits active)
        (wordPaths resetBits bits active z)
    let leaves := forestLeaves w paths
    let bound := TrialReentry.reentryBudget S n w+D*H^12
    apply HybridController.Frontier.finish_frontier lowered B LoopContinuation.Finished
      (samplerConfig trialEntry v S X) leaves bound
    · intro u hu
      simp only [leaves,forestLeaves,List.mem_flatMap,List.mem_map] at hu
      obtain ⟨resetBits,hreset,bits,hbits,active,_hactive,z,_hz,rfl⟩ := hu
      obtain ⟨b,rfl⟩ := TrialInitialization.history_register (localPhysicalQubits n) resetBits hreset
      exact (hGood b bits hbits active z).2.elapsed_le
    · intro fuel hf
      simpa only [leaves,forestLeaves,List.flatMap_assoc,List.flatMap_map] using hRun fuel hf
    · intro u hu
      simp only [leaves,forestLeaves,List.mem_flatMap,List.mem_map] at hu
      obtain ⟨resetBits,hreset,bits,hbits,active,_hactive,z,_hz,rfl⟩ := hu
      obtain ⟨b,rfl⟩ := TrialInitialization.history_register (localPhysicalQubits n) resetBits hreset
      have hg := (hGood b bits hbits active z).2
      rw [hg.last_eq]
      let P := TrialForest.packBase fields w cap (left+1) n
      let r := samplerRound bits active
      let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
      let chronological := NativeChronology.Parser.chronologicalBytes n
        (NativeWord.expectedOps A Ω T E Z n p q i₀ r)
      let Y := (1/(2:ℂ)^(w+1)) • NativeInitialized.initializedBranch
        A Ω T E Z n p q i₀ B r (e b) z X
      have hP : TrialReentry.DirtyTrial P fields w cap (left+1) n :=
        TrialForest.pack_base_protected fields w cap (left+1) n
      apply LoopContinuation.after_trial_stabilizes B (Readout.finalLocal (wordU (List.ofFn b) bits active) z)
        P Y bits active raw chronological fields w cap left z
        (TrialForest.pack_base_fresh fields w cap (left+1) n) (by rfl) hP
      intro hleft nextLocal
      have hNextDirty := TrialBoundary.dirty_trial P bits active raw chronological
        fields w cap (left+1) left n (TrialForest.pack_base_fresh fields w cap (left+1) n) hP
      exact ih left (Nat.lt_succ_self left) cap nextLocal _ Y hleft hNextDirty

private theorem singleton_stabilizes {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (ticks : ℕ)
    (c : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (paid : SamplerTree.Receipt n) (hRun : HybridController.run lowered B ticks c=[paid])
    (hNext : HybridController.Frontier.Stabilizes lowered B LoopContinuation.Finished paid.last) :
    HybridController.Frontier.Stabilizes lowered B LoopContinuation.Finished c :=
  HybridController.Frontier.stabilizes_of_continuation lowered B LoopContinuation.Finished
    c paid.last paid ticks ticks le_rfl
    (HybridController.Frontier.singleton_continuation lowered B ticks c paid hRun) hNext

/-- All five raw input fields, real setup, checkpoint, and every capped retry
are included. No supplied run, parsed word, numerical width or success flag is
an additional caller premise. Even X=0 retains the full terminating tree. -/
theorem original_input_stabilizes (A Ω T E Z : BinaryRationalInput)
    (hA : 0<A.value) (hAΩ : A.value<Ω.value) (hE : 0<E.value) (hE1 : E.value ≤ 1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)) :
    HybridController.Frontier.Stabilizes lowered B LoopContinuation.Finished
      (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X) := by
  obtain ⟨C,_hC,hSetup⟩ := setup_hybrid_execution
  obtain ⟨ticks,v,hRun,_hClock⟩ := hSetup A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B X
  let fields := originalFields A Ω T E Z n p q i₀
  let schedule := (computedRawSchedule A Ω T E Z).value
  let S := setupFrame fields schedule.windowBits schedule.retryFuel n
  have hFrame : TrialReentry.retryFrame fields schedule.windowBits schedule.retryFuel
      schedule.retryFuel n=S := by
    unfold TrialReentry.retryFrame
    exact Function.update_eq_self _ _
  have hDirty : TrialReentry.DirtyTrial S fields schedule.windowBits schedule.retryFuel
      schedule.retryFuel n := by
    intro bank _
    rw [hFrame]
  have hTrial := dirty_loop_stabilizes A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B
    schedule.retryFuel schedule.retryFuel v S X (ReferenceLaw.original_cap_pos A Ω T E Z hZ hZ1) hDirty
  have hDone : HybridController.Frontier.Stabilizes lowered B LoopContinuation.Finished
      (samplerConfig .setupDone v S X) := by
    apply singleton_stabilizes B 1 _ (controllerNoteReceipt trialEntry .setupDone v S X)
      (setup_done_note B v S X)
    exact hTrial
  exact singleton_stabilizes B ticks _ _ hRun hDone

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopTermination
