import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialReentry
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialInitialization
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Complete retry initialization. A dirty trial frame is really cleared,
then the actual note/copy/reset/mask/sampler runs reach live pack. The original
cap is distinct from remaining. All elapsed times and branch receipts belong
to the same real run; no intermediate live checkpoint is padded as a halt.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialReinitialization
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n
abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

def readyBudget (n w : ℕ) : ℕ :=
  TrialReentry.resetBeginBudget n+TrialReentry.maskSamplingBudget n w

structure Good (n : ℕ) (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n)
    (S : Store) (w : ℕ) (i₀ : Reg n) (u : Local)
    (X : Operator (HybridController.Dimension n)) (b : Reg (localPhysicalQubits n))
    (bits : Bits) (active : Bool) (bound : ℕ) (path : Leaf n) : Prop where
  last_eq : path.receipt.last =
    samplingPackConfig u (Function.update (TrialReentry.afterMask S n) .coinCount w.bits)
      (conjBranch (NativeInitialized.sourceMask n i₀)
        ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X)) bits active
  quantum_eq : path.receipt.last.quantum =
    ((1/2 : ℂ)^(w+1)) • (conjBranch (NativeInitialized.sourceMask n i₀)
      ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X))
  public_eq : path.receipt.charge.public =
    ⟨w+1,0,0,(observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).gates+
      Mask.ones (NativeWord.basisBits i₀),
      (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).measurements⟩
  store_eq : ∀ bank : Bank,
    path.receipt.last.classical.stk (Fintype.equivFin Bank bank) =
      TrialReentry.packedFrame S n bits active bank
  rounds_lt : samplerRound bits active < 2^w
  elapsed_le : path.elapsed ≤ bound
  classical_le : path.receipt.charge.classical ≤ bound

/-- Register interpretation of the ACTUAL sampler endpoint. The only source
condition needed by this equality is the actual initially empty coinCount.
The machine still performs its paid window copy and full-width decrement. -/
theorem sampling_store {n : ℕ} (S : Store) (w : ℕ) (u : Local)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool)
    (bank : Bank) (hc : S .coinCount = []) :
    (samplingPackConfig u (Function.update (TrialReentry.afterMask S n) .coinCount w.bits)
      X bits active).classical.stk (Fintype.equivFin Bank bank) =
        TrialReentry.packedFrame S n bits active bank := by
  have hcoin : TrialReentry.afterMask S n .coinCount = [] := by
    simpa [TrialReentry.afterMask,Mask.finalStore] using hc
  simp only [samplingPackConfig,NativeControllerAssembly.mapConfig,
    NativeControllerAssembly.reindexStore,Equiv.symm_apply_apply,samplingSelectorLast,sourceConfig]
  simpa only [TrialReentry.packedFrame] using congrFun
    (TrialInitialization.sampling_pack_frame (TrialReentry.afterMask S n) w bits active hcoin) bank

/-- A deterministic paid prefix preserves every quantum/public field while
adding its actual duration, price, and event list to the same path receipt. -/
theorem good_prepend {n : ℕ} (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n)
    (S : Store) (w : ℕ) (i₀ : Reg n) (u : Local)
    (X : Operator (HybridController.Dimension n)) (b : Reg (localPhysicalQubits n))
    (bits : Bits) (active : Bool) (bound extra ticks : ℕ) (path : Leaf n) (paid : Receipt n)
    (hg : Good n e S w i₀ u X b bits active bound path)
    (ht : ticks ≤ extra) (hp : paid.charge.classical ≤ extra)
    (hpublic : paid.charge.public = HybridController.zeroPublic) :
    Good n e S w i₀ u X b bits active (extra+bound)
      (HybridController.FrontierCalls.prepend ticks paid path) := by
  constructor
  · exact hg.last_eq
  · exact hg.quantum_eq
  · change paid.charge.public.add path.receipt.charge.public = _
    rw [hpublic,hg.public_eq]
    simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,Nat.zero_add]
  · exact hg.store_eq
  · exact hg.rounds_lt
  · exact Nat.add_le_add ht hg.elapsed_le
  · exact Nat.add_le_add hp hg.classical_le

/-- Generic clean-frame initialization. This combines the already proved
reset and mask/sampler assemblers without assuming cap=remaining or replacing
any machine tape. The same reset equivalence is fixed before all X and S. -/
theorem from_ready_execution (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (S : Store) (w : ℕ) (i₀ : Reg n)
      (v : Local) (X : Operator (HybridController.Dimension n)),TrialReentry.Ready S w n i₀ →
    ∃ (u : Bits → Local) (paths : Bits → Bits → Bool → Leaf n),
      (∀ (b : Reg (localPhysicalQubits n)) (bits : Bits),bits ∈ SamplerTree.histories w →
        ∀ active,Good n e S w i₀ (u (List.ofFn b)) X b bits active (readyBudget n w)
          (paths (List.ofFn b) bits active)) ∧
      ∀ fuel : ℕ,readyBudget n w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .trialBegin v S X) =
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun resetBits =>
          (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
            (HybridController.run lowered B (fuel-(paths resetBits bits active).elapsed)
              (paths resetBits bits active).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths resetBits bits active).receipt)))) := by
  obtain ⟨e,hreset⟩ := TrialReentry.trial_begin_reset n
  refine ⟨e,?_⟩
  intro B S w i₀ v X hS
  obtain ⟨resetU,resetPaths,hresetGood,hresetContinue⟩ := hreset B S w i₀ v X hS
  let resetQuantum := fun resetBits => (resetPaths resetBits).receipt.last.quantum
  have samplers : ∀ resetBits : Bits,∃ (u : Local) (paths : Bits → Bool → Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        TrialReentry.SampleGood n S w i₀ u (resetQuantum resetBits) bits active (paths bits active)) ∧
      ∀ fuel : ℕ,TrialReentry.maskSamplingBudget n w ≤ fuel →
      HybridController.run lowered B fuel
        (samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S (resetQuantum resetBits)) =
        (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
          (HybridController.run lowered B (fuel-(paths bits active).elapsed)
            (paths bits active).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits active).receipt))) := by
    intro resetBits
    exact TrialReentry.mask_sampling_ready B S w i₀ (ResetTree.finalLocal resetU)
      (resetQuantum resetBits) hS
  choose sampleU samplePaths hsampleGood hsampleContinue using samplers
  let paths := fun resetBits bits active =>
    HybridController.FrontierCalls.prepend (resetPaths resetBits).elapsed
      (resetPaths resetBits).receipt (samplePaths resetBits bits active)
  refine ⟨sampleU,paths,?_,?_⟩
  · intro b bits hbits active
    have hr := hresetGood b
    have hs := hsampleGood (List.ofFn b) bits hbits active
    have hQ : resetQuantum (List.ofFn b) =
        (wireResetInstrument (localPhysicalQubits n)).branch (e b) X :=
      congrArg HybridController.Configuration.quantum hr.last_eq
    have hlen := SamplerTree.history_length w bits hbits
    constructor
    · change (samplePaths (List.ofFn b) bits active).receipt.last = _
      rw [hs.last_eq,hQ]
    · change (samplePaths (List.ofFn b) bits active).receipt.last.quantum = _
      rw [hs.quantum_eq,hQ]
    · change (resetPaths (List.ofFn b)).receipt.charge.public.add
        (samplePaths (List.ofFn b) bits active).receipt.charge.public = _
      rw [hr.public_eq,hs.public_eq]
      simp only [HybridController.PublicCharge.add,Nat.zero_add,Nat.add_zero]
    · intro bank
      change (samplePaths (List.ofFn b) bits active).receipt.last.classical.stk
        (Fintype.equivFin Bank bank) = _
      rw [hs.last_eq]
      exact sampling_store S w (sampleU (List.ofFn b)) _ bits active bank hS.coin
    · exact sampling_round_lt w bits active hlen
    · change (resetPaths (List.ofFn b)).elapsed+
        (samplePaths (List.ofFn b) bits active).elapsed ≤ readyBudget n w
      exact Nat.add_le_add hr.elapsed_le hs.elapsed_le
    · change (resetPaths (List.ofFn b)).receipt.charge.classical+
        (samplePaths (List.ofFn b) bits active).receipt.charge.classical ≤ readyBudget n w
      exact Nat.add_le_add hr.classical_le hs.classical_le
  · intro fuel hfuel
    have hresetRoom : TrialReentry.resetBeginBudget n ≤ fuel := by
      dsimp only [readyBudget] at hfuel
      omega
    rw [hresetContinue fuel hresetRoom]
    apply List.flatMap_congr
    intro resetBits hresetBits
    obtain ⟨b,rfl⟩ := TrialInitialization.history_register (localPhysicalQubits n) resetBits hresetBits
    have hr := hresetGood b
    have hQ : resetQuantum (List.ofFn b) =
        (wireResetInstrument (localPhysicalQubits n)).branch (e b) X :=
      congrArg HybridController.Configuration.quantum hr.last_eq
    have hconfig : (resetPaths (List.ofFn b)).receipt.last =
        samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S (resetQuantum (List.ofFn b)) := by
      exact hr.last_eq.trans
        (congrArg (samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S) hQ.symm)
    have hroom : TrialReentry.maskSamplingBudget n w ≤ fuel-(resetPaths (List.ofFn b)).elapsed := by
      have ht := hr.elapsed_le
      dsimp only [readyBudget] at hfuel
      omega
    rw [hconfig,hsampleContinue (List.ofFn b) (fuel-(resetPaths (List.ofFn b)).elapsed) hroom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro bits _
    apply List.flatMap_congr
    intro active _
    change (HybridController.run lowered B
      ((fuel-(resetPaths (List.ofFn b)).elapsed)-(samplePaths (List.ofFn b) bits active).elapsed)
      (samplePaths (List.ofFn b) bits active).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt (resetPaths (List.ofFn b)).receipt
          (HybridController.Frontier.appendReceipt (samplePaths (List.ofFn b) bits active).receipt rest)) =
      (HybridController.run lowered B
        (fuel-((resetPaths (List.ofFn b)).elapsed+(samplePaths (List.ofFn b) bits active).elapsed))
        (samplePaths (List.ofFn b) bits active).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt (resetPaths (List.ofFn b)).receipt
              (samplePaths (List.ofFn b) bits active).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc (resetPaths (List.ofFn b)).receipt
      (samplePaths (List.ofFn b) bits active).receipt rest).symm

/-- Complete dirty retry entry. The cleanup fee is computed from the actual
old trial tapes; it is not the first trial's constant empty-drain fee. The
original cap and the current remaining count are independent parameters.
-/
theorem reinitialization_execution (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (fields : Fin 5 → Bits) (w cap left : ℕ)
      (i₀ : Reg n) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
    fields 4 = NativeWord.basisBits i₀ → TrialReentry.DirtyTrial S fields w cap left n →
    ∃ (u : Bits → Local) (paths : Bits → Bits → Bool → Leaf n),
      (∀ (b : Reg (localPhysicalQubits n)) (bits : Bits),bits ∈ SamplerTree.histories w →
        ∀ active,Good n e (TrialReentry.retryFrame fields w cap left n) w i₀ (u (List.ofFn b))
          X b bits active (TrialReentry.reentryBudget S n w) (paths (List.ofFn b) bits active)) ∧
      ∀ fuel : ℕ,TrialReentry.reentryBudget S n w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig trialEntry v S X) =
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun resetBits =>
          (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
            (HybridController.run lowered B (fuel-(paths resetBits bits active).elapsed)
              (paths resetBits bits active).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths resetBits bits active).receipt)))) := by
  obtain ⟨e,hready⟩ := from_ready_execution n
  refine ⟨e,?_⟩
  intro B fields w cap left i₀ v S X hbasis hS
  let R := TrialReentry.retryFrame fields w cap left n
  let cost := trialPrefixCost S trialCleanup.length
  obtain ⟨cleanupU,cleanupTicks,hticks,hclock,hcleanup⟩ :=
    TrialReentry.dirty_cleanup_continuation B v S fields w cap left X hS
  let paid := HybridController.classicalReceipt (lowerSourceConfig .trialBegin cleanupU R)
    X cleanupTicks (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource cleanupTicks (sourceConfig trialEntry v S))
  obtain ⟨u,readyPaths,hgood,hcontinue⟩ := hready B R w i₀ cleanupU X
    (TrialReentry.retry_ready fields w cap left n i₀ hbasis)
  let paths := fun resetBits bits active => HybridController.FrontierCalls.prepend cleanupTicks paid
    (readyPaths resetBits bits active)
  refine ⟨u,paths,?_,?_⟩
  · intro b bits hbits active
    have hg := good_prepend e R w i₀ (u (List.ofFn b)) X b bits active
      (readyBudget n w) cost cleanupTicks (readyPaths (List.ofFn b) bits active) paid
      (hgood b bits hbits active) hticks hclock rfl
    simpa only [TrialReentry.reentryBudget,readyBudget,Nat.add_assoc] using hg
  · intro fuel hfuel
    have htotal : cost+readyBudget n w ≤ fuel := by
      simpa only [cost,TrialReentry.reentryBudget,readyBudget,Nat.add_assoc] using hfuel
    have hcleanupRoom : trialPrefixCost S trialCleanup.length ≤ fuel := by
      change cost ≤ fuel
      omega
    have hreadyRoom : readyBudget n w ≤ fuel-cleanupTicks := by
      change cleanupTicks ≤ cost at hticks
      omega
    rw [hcleanup fuel hcleanupRoom]
    change (HybridController.run lowered B (fuel-cleanupTicks)
      (samplerConfig .trialBegin cleanupU R X)).map
        (HybridController.Frontier.appendReceipt paid) = _
    rw [hcontinue (fuel-cleanupTicks) hreadyRoom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro resetBits _
    apply List.flatMap_congr
    intro bits _
    apply List.flatMap_congr
    intro active _
    change (HybridController.run lowered B
      ((fuel-cleanupTicks)-(readyPaths resetBits bits active).elapsed)
      (readyPaths resetBits bits active).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt paid
          (HybridController.Frontier.appendReceipt (readyPaths resetBits bits active).receipt rest)) =
      (HybridController.run lowered B (fuel-(cleanupTicks+(readyPaths resetBits bits active).elapsed))
        (readyPaths resetBits bits active).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt paid (readyPaths resetBits bits active).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc paid (readyPaths resetBits bits active).receipt rest).symm

/-- The source frame handed to word generation retains the original scalar
and Pauli/basis metadata, original cap, and independent remaining count. Only
the sampled rounds are replaced by their canonically constructed bit words. -/
theorem retry_packed_metadata (fields : Fin 5 → Bits) (w cap left n : ℕ)
    (bits : Bits) (active : Bool) :
    let S := TrialReentry.packedFrame (TrialReentry.retryFrame fields w cap left n) n bits active
    S .cap = cap.bits ∧ S .remaining = left.bits ∧ S .window = w.bits ∧
    S .dimension = n.bits ∧ (∀ i : Fin 5,S (.original i) = (fields i).reverse) ∧
    S .rounds = (samplerRound bits active).bits ∧
    S .roundsReverse = (samplerRound bits active).bits.reverse := by
  refine ⟨rfl,?_,rfl,rfl,?_,rfl,rfl⟩
  · exact TrialReentry.retry_remaining fields w cap left n
  · intro i
    rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialReinitialization
