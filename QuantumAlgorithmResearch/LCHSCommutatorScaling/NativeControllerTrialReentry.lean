import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialEntry
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerMaskBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.GroverAES15.GroverLedger
open Qatlib.Papers.GroverAES15.GroverLedger
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Retry entry keeps the original cap and changes only remaining. Its dirty
trial tapes are cleared by the real paid drains. Generic source-frame
assemblers reuse the actual copy/reset/mask/sampler programs and preserve the
remaining tape; no whole-program remaining-update transport is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialReentry
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n
abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

def retryFrame (fields : Fin 5 → Bits) (w cap left n : ℕ) : Store :=
  Function.update (setupFrame fields w cap n) .remaining left.bits

/-- This internal boundary is discharged by the actual preceding word,
readout and decrement traces. Dirty trial banks may have arbitrary contents. -/
def DirtyTrial (S : Store) (fields : Fin 5 → Bits) (w cap left n : ℕ) : Prop :=
  ∀ b,b ∉ trialCleanup → S b = retryFrame fields w cap left n b

theorem retry_cap (fields : Fin 5 → Bits) (w cap left n : ℕ) :
    retryFrame fields w cap left n .cap = cap.bits := rfl

theorem retry_remaining (fields : Fin 5 → Bits) (w cap left n : ℕ) :
    retryFrame fields w cap left n .remaining = left.bits := by
  simp only [retryFrame,Function.update_self]

theorem retry_trial_empty (fields : Fin 5 → Bits) (w cap left n : ℕ) :
    ∀ b ∈ trialCleanup,retryFrame fields w cap left n b = [] := by
  intro b hb
  have hne : b ≠ Bank.remaining := by
    intro he
    have hnot : Bank.remaining ∉ trialCleanup := by decide
    exact hnot (he ▸ hb)
  rw [retryFrame,Function.update_of_ne hne]
  exact setup_frame_trial_empty fields w cap n b hb

theorem dirty_cleanup_frame (S : Store) (fields : Fin 5 → Bits) (w cap left n : ℕ)
    (hS : DirtyTrial S fields w cap left n) :
    trialPrefixStore S trialCleanup.length = retryFrame fields w cap left n := by
  funext b
  rw [trial_cleanup_store]
  by_cases hb : b ∈ trialCleanup
  · rw [if_pos hb,retry_trial_empty fields w cap left n b hb]
  · rw [if_neg hb]
    exact hS b hb

/-- The cost uses the actual current contents after each previous drain.
There is no reuse of the first trial's empty-drain cost of 51. -/
theorem dirty_cleanup_source (v : Local) (S : Store) (fields : Fin 5 → Bits)
    (w cap left n : ℕ) (hS : DirtyTrial S fields w cap left n) :
    ∃ u : Local,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig trialEntry v S)
      (sourceConfig .trialBegin u (retryFrame fields w cap left n))
      (trialPrefixCost S trialCleanup.length) := by
  obtain ⟨u,he⟩ := trial_cleanup_execution v S
  rw [dirty_cleanup_frame S fields w cap left n hS] at he
  exact ⟨u,he⟩

/-- Source-frame conditions shared by the real reset, mask and sampler.
All are proved from retryFrame below; none becomes an original-input premise. -/
structure Ready (S : Store) (w n : ℕ) (i₀ : Reg n) : Prop where
  window : S .window = w.bits
  qubits : S .qubits = (localPhysicalQubits n).bits
  reset : S .resetCount = []
  copy : S .copyTemporary = []
  counter : S .counterTemporary = []
  address : S (.operand 0) = []
  basis : S (.original 4) = (NativeWord.basisBits i₀).reverse
  mask : S .maskScan = []
  coin : S .coinCount = []
  fresh : SamplingFresh S

theorem retry_ready (fields : Fin 5 → Bits) (w cap left n : ℕ) (i₀ : Reg n)
    (hbasis : fields 4 = NativeWord.basisBits i₀) :
    Ready (retryFrame fields w cap left n) w n i₀ := by
  constructor
  · rfl
  · simpa only [retryFrame,Function.update_of_ne (by decide :
      Bank.qubits ≠ Bank.remaining)] using TrialEntry.setup_frame_qubits fields w cap n
  · rfl
  · rfl
  · rfl
  · rfl
  · change (fields 4).reverse = _
    rw [hbasis]
  · rfl
  · rfl
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def resetBeginBudget (n : ℕ) : ℕ :=
  1+TrialEntry.copyBudget (localPhysicalQubits n)+
    ResetTree.budget (localPhysicalQubits n) (localPhysicalQubits n).bits.length
      (localPhysicalQubits n)

structure ResetGood (n : ℕ) (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n)
    (S : Store) (u : Local) (X : Operator (HybridController.Dimension n))
    (b : Reg (localPhysicalQubits n)) (path : Leaf n) : Prop where
  last_eq : path.receipt.last = samplerConfig .maskInitialize (ResetTree.finalLocal u) S
    ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X)
  public_eq : path.receipt.charge.public =
    ⟨0,0,0,(observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).gates,
      (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).measurements⟩
  elapsed_le : path.elapsed ≤ resetBeginBudget n
  classical_le : path.receipt.charge.classical ≤ resetBeginBudget n

/-- Generic clean source frame. It preserves the actual remaining/cap tapes
without equating their values. The prefix note and copy are genuine runs. -/
theorem trial_begin_reset (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (S : Store) (w : ℕ) (i₀ : Reg n)
      (v : Local) (X : Operator (HybridController.Dimension n)),Ready S w n i₀ →
    ∃ (u : Local) (paths : Bits → Leaf n),
      (∀ b : Reg (localPhysicalQubits n),ResetGood n e S u X b (paths (List.ofFn b))) ∧
      ∀ fuel : ℕ,resetBeginBudget n ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .trialBegin v S X) =
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun bits =>
          (HybridController.run lowered B (fuel-(paths bits).elapsed) (paths bits).receipt.last).map
            (HybridController.Frontier.appendReceipt (paths bits).receipt)) := by
  obtain ⟨e,hreset⟩ := ResetBridge.execution n
  refine ⟨e,?_⟩
  intro B S w i₀ v X hS
  let m := localPhysicalQubits n
  obtain ⟨u,ticks,hticks,hprefix,hprice⟩ := TrialEntry.trial_begin_reset_execution B m v S X
    hS.qubits hS.reset hS.copy
  let paid := HybridController.Frontier.appendReceipt
    (controllerNoteReceipt (.copy .resetCount none) .trialBegin v S X)
    (TrialEntry.copyReceipt m ticks v u S X)
  obtain ⟨resetPaths,hgood,hcontinue⟩ := hreset B u (TrialEntry.countStore S m) m.bits X
    (by simp [TrialEntry.countStore])
    (by simpa only [TrialEntry.countStore,Function.update_of_ne (by decide :
      Bank.operand 0 ≠ Bank.resetCount)] using hS.address)
    (by simpa only [TrialEntry.countStore,Function.update_of_ne (by decide :
      Bank.counterTemporary ≠ Bank.resetCount)] using hS.counter)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits m)
  let paths := fun bits => HybridController.FrontierCalls.prepend (1+ticks) paid (resetPaths bits)
  refine ⟨u,paths,?_,?_⟩
  · intro b
    have hg := hgood b
    constructor
    · change (resetPaths (List.ofFn b)).receipt.last = _
      rw [hg.last_eq]
      change samplerConfig .maskInitialize (ResetTree.finalLocal u)
        (ResetTree.clearedStore (TrialEntry.countStore S m)) _ = _
      rw [TrialEntry.count_store_cleared S m hS.reset hS.address]
    · change paid.charge.public.add (resetPaths (List.ofFn b)).receipt.charge.public = _
      have hp : paid.charge.public = HybridController.zeroPublic := rfl
      rw [hp,hg.public_eq]
      simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,Nat.zero_add]
    · change (1+ticks)+(resetPaths (List.ofFn b)).elapsed ≤
        1+TrialEntry.copyBudget m+ResetTree.budget m m.bits.length m
      have hr : (resetPaths (List.ofFn b)).elapsed ≤ ResetTree.budget m m.bits.length m := hg.elapsed_le
      exact Nat.add_le_add (Nat.add_le_add_left hticks 1) hr
    · change paid.charge.classical+(resetPaths (List.ofFn b)).receipt.charge.classical ≤
        1+TrialEntry.copyBudget m+ResetTree.budget m m.bits.length m
      exact Nat.add_le_add hprice hg.classical_le
  · intro fuel hfuel
    change 1+TrialEntry.copyBudget m+ResetTree.budget m m.bits.length m ≤ fuel at hfuel
    have htime : 1+ticks ≤ fuel := by omega
    have hroom : ResetTree.budget m m.bits.length m ≤ fuel-(1+ticks) := by omega
    conv_lhs => rw [show fuel = (1+ticks)+(fuel-(1+ticks)) by omega]
    rw [HybridController.run_add,hprefix]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B (fuel-(1+ticks))
      (samplerConfig (.decrement .resetCount .borrow) u (TrialEntry.countStore S m) X)).map
        (HybridController.Frontier.appendReceipt paid) = _
    rw [hcontinue (fuel-(1+ticks)) hroom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro bits _
    change (HybridController.run lowered B ((fuel-(1+ticks))-(resetPaths bits).elapsed)
      (resetPaths bits).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt paid
          (HybridController.Frontier.appendReceipt (resetPaths bits).receipt rest)) =
      (HybridController.run lowered B (fuel-((1+ticks)+(resetPaths bits).elapsed))
        (resetPaths bits).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt paid (resetPaths bits).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc paid (resetPaths bits).receipt rest).symm

def afterMask (S : Store) (n : ℕ) : Store := Mask.finalStore S (2+n)

def packedFrame (S : Store) (n : ℕ) (bits : Bits) (active : Bool) : Store :=
  samplerSelectedStore (afterMask S n) bits active

theorem packed_remaining (S : Store) (n : ℕ) (bits : Bits) (active : Bool) :
    packedFrame S n bits active .remaining = S .remaining := rfl

theorem packed_cap (S : Store) (n : ℕ) (bits : Bits) (active : Bool) :
    packedFrame S n bits active .cap = S .cap := rfl

theorem packed_original (S : Store) (n : ℕ) (bits : Bits) (active : Bool) (i : Fin 5) :
    packedFrame S n bits active (.original i) = S (.original i) := rfl

def maskSamplingBudget (n w : ℕ) : ℕ := 4096*(n+1)^3+samplingExecutionBudget w

structure SampleGood (n : ℕ) (S : Store) (w : ℕ) (i₀ : Reg n) (u : Local)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool)
    (path : Leaf n) : Prop where
  last_eq : path.receipt.last =
    samplingPackConfig u (Function.update (afterMask S n) .coinCount w.bits)
      (conjBranch (NativeInitialized.sourceMask n i₀) X) bits active
  quantum_eq : path.receipt.last.quantum =
    ((1/2 : ℂ)^(w+1)) • (conjBranch (NativeInitialized.sourceMask n i₀) X)
  public_eq : path.receipt.charge.public = ⟨w+1,0,0,Mask.ones (NativeWord.basisBits i₀),0⟩
  elapsed_le : path.elapsed ≤ maskSamplingBudget n w
  classical_le : path.receipt.charge.classical ≤ maskSamplingBudget n w

/-- Generic S version of the mask/sampling assembler. Its remaining and cap
tapes may differ arbitrarily. All machine facts are the existing generic
basis_complete and sampling_execution endpoints; no machine is re-proved. -/
theorem mask_sampling_ready {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (S : Store) (w : ℕ) (i₀ : Reg n) (v : Local)
    (X : Operator (HybridController.Dimension n)) (hS : Ready S w n i₀) :
    ∃ (u : Local) (paths : Bits → Bool → Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        SampleGood n S w i₀ u X bits active (paths bits active)) ∧
      ∀ fuel : ℕ,maskSamplingBudget n w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .maskInitialize v S X) =
        (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
          (HybridController.run lowered B (fuel-(paths bits active).elapsed)
            (paths bits active).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits active).receipt))) := by
  let T := afterMask S n
  let Y := conjBranch (NativeInitialized.sourceMask n i₀) X
  obtain ⟨maskTicks,maskPaid,hmaskLast,hmaskPublic,_hmaskRequests,hmaskTicks,hmaskPrice,
      _hmaskRun,hmaskContinue⟩ := Mask.basis_complete n B v S i₀ X
    hS.address hS.basis hS.fresh.copyRestore hS.mask hS.counter
  have hlast : maskPaid.last = samplerConfig (.copy .coinCount none) (putIO v none) T Y := hmaskLast
  have hwindow : T .window = w.bits := by simpa [T,afterMask,Mask.finalStore] using hS.window
  have hcoin : T .coinCount = [] := by simpa [T,afterMask,Mask.finalStore] using hS.coin
  have hcopy : T .copyTemporary = [] := by simpa [T,afterMask,Mask.finalStore] using hS.copy
  have hcounter : T .counterTemporary = [] := by simpa [T,afterMask,Mask.finalStore] using hS.counter
  have hfresh : SamplingFresh T := Mask.finalStore_sampling_fresh S (2+n) hS.fresh
  obtain ⟨u,samplePaths,hsampleGood,hsampleContinue⟩ := sampling_execution B w (putIO v none)
    T Y hwindow hcoin hcopy hcounter hfresh
  let paths := fun bits active => HybridController.FrontierCalls.prepend maskTicks maskPaid
    (samplePaths bits active)
  refine ⟨u,paths,?_,?_⟩
  · intro bits hbits active
    have hg := hsampleGood bits hbits active
    have hlen := SamplerTree.history_length w bits hbits
    constructor
    · exact hg.last_eq
    · change (samplePaths bits active).receipt.last.quantum = _
      rw [hg.last_eq]
      exact sampling_pack_quantum u _ Y w bits active hlen
    · change maskPaid.charge.public.add (samplePaths bits active).receipt.charge.public = _
      rw [hmaskPublic,hg.public_eq]
      simp only [HybridController.PublicCharge.add,Nat.zero_add,Nat.add_zero]
    · change maskTicks+(samplePaths bits active).elapsed ≤ maskSamplingBudget n w
      exact Nat.add_le_add hmaskTicks hg.elapsed_le
    · change maskPaid.charge.classical+(samplePaths bits active).receipt.charge.classical ≤
        maskSamplingBudget n w
      exact Nat.add_le_add hmaskPrice hg.classical_le
  · intro fuel hfuel
    have hmaskRoom : 4096*(n+1)^3 ≤ fuel := by
      dsimp only [maskSamplingBudget] at hfuel
      omega
    have hsampleRoom : samplingExecutionBudget w ≤ fuel-maskTicks := by
      dsimp only [maskSamplingBudget] at hfuel
      omega
    rw [hmaskContinue fuel hmaskRoom,hlast,hsampleContinue (fuel-maskTicks) hsampleRoom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro bits _
    apply List.flatMap_congr
    intro active _
    change (HybridController.run lowered B ((fuel-maskTicks)-(samplePaths bits active).elapsed)
      (samplePaths bits active).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt maskPaid
          (HybridController.Frontier.appendReceipt (samplePaths bits active).receipt rest)) =
      (HybridController.run lowered B (fuel-(maskTicks+(samplePaths bits active).elapsed))
        (samplePaths bits active).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt maskPaid (samplePaths bits active).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc maskPaid (samplePaths bits active).receipt rest).symm

/-- The actual dirty cleanup is paid before trialBegin. The supplied invariant
does not identify dirty stacks with zero: trial_cleanup_execution consumes all
of them and only then establishes retryFrame. -/
theorem dirty_cleanup_continuation {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (fields : Fin 5 → Bits) (w cap left : ℕ)
    (X : Operator (HybridController.Dimension n)) (hS : DirtyTrial S fields w cap left n) :
    ∃ (u : Local) (ticks : ℕ),ticks ≤ trialPrefixCost S trialCleanup.length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig trialEntry v S) ≤
        trialPrefixCost S trialCleanup.length ∧
      ∀ fuel : ℕ,trialPrefixCost S trialCleanup.length ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig trialEntry v S X) =
        (HybridController.run lowered B (fuel-ticks)
          (samplerConfig .trialBegin u (retryFrame fields w cap left n) X)).map
          (HybridController.Frontier.appendReceipt
            (HybridController.classicalReceipt
              (lowerSourceConfig .trialBegin u (retryFrame fields w cap left n)) X ticks
              (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig trialEntry v S)))) := by
  obtain ⟨u,ticks,hr,hclock⟩ := dirty_cleanup_source v S fields w cap left n hS
  have hticks := (sampler_ticks_le_clock ticks _ _ hr).trans hclock
  refine ⟨u,ticks,hticks,hclock,?_⟩
  intro fuel hfuel
  exact sampler_classical_continue B ticks fuel trialEntry .trialBegin v u S
    (retryFrame fields w cap left n) X hr (hticks.trans hfuel)

def reentryBudget (S : Store) (n w : ℕ) : ℕ :=
  trialPrefixCost S trialCleanup.length+resetBeginBudget n+maskSamplingBudget n w

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialReentry
