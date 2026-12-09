import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialEntry
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerMaskBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Actual source mask and fresh sampler following the complete first reset.
All frames below are consequences of the paid runs. In particular the dirty
mask address remains present and is not silently cleared before word dispatch.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialInitialization
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n
abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

def afterMaskFrame (fields : Fin 5 → Bits) (w cap n : ℕ) : Store :=
  Function.update (setupFrame fields w cap n) (.operand 0) (2+n).bits

theorem mask_final_frame (fields : Fin 5 → Bits) (w cap n : ℕ) :
    Mask.finalStore (setupFrame fields w cap n) (2+n) = afterMaskFrame fields w cap n := by
  unfold Mask.finalStore afterMaskFrame
  have hmask : setupFrame fields w cap n .maskScan = [] := rfl
  have he : Function.update (setupFrame fields w cap n) .maskScan [] = setupFrame fields w cap n := by
    rw [←hmask]
    exact Function.update_eq_self _ _
  rw [he]

theorem setup_sampling_fresh (fields : Fin 5 → Bits) (w cap n : ℕ) :
    SamplingFresh (setupFrame fields w cap n) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem after_mask_sampling_fresh (fields : Fin 5 → Bits) (w cap n : ℕ) :
    SamplingFresh (afterMaskFrame fields w cap n) := by
  rw [←mask_final_frame]
  exact Mask.finalStore_sampling_fresh _ _ (setup_sampling_fresh fields w cap n)

theorem after_mask_preserved (fields : Fin 5 → Bits) (w cap n : ℕ)
    (bank : Bank) (hb : bank ≠ .operand 0) :
    afterMaskFrame fields w cap n bank = setupFrame fields w cap n bank := by
  simp only [afterMaskFrame,Function.update_of_ne hb]

theorem after_mask_window (fields : Fin 5 → Bits) (w cap n : ℕ) :
    afterMaskFrame fields w cap n .window = w.bits := rfl

theorem after_mask_empty (fields : Fin 5 → Bits) (w cap n : ℕ) :
    afterMaskFrame fields w cap n .coinCount = [] ∧
    afterMaskFrame fields w cap n .copyTemporary = [] ∧
    afterMaskFrame fields w cap n .counterTemporary = [] := by
  exact ⟨rfl,rfl,rfl⟩

theorem after_mask_original (fields : Fin 5 → Bits) (w cap n : ℕ) (i : Fin 5) :
    afterMaskFrame fields w cap n (.original i) = (fields i).reverse := rfl

def packFrame (fields : Fin 5 → Bits) (w cap n : ℕ) (bits : Bits) (active : Bool) : Store :=
  samplerSelectedStore (afterMaskFrame fields w cap n) bits active

theorem sampling_pack_frame (S : Store) (w : ℕ) (bits : Bits) (active : Bool)
    (hc : S .coinCount = []) :
    samplerSelectedStore
      (samplingAfterCoinStore (Function.update S .coinCount w.bits) bits active) bits active =
        samplerSelectedStore S bits active := by
  funext bank
  cases bank <;> simp [samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore,hc]

theorem pack_frame_original (fields : Fin 5 → Bits) (w cap n : ℕ)
    (bits : Bits) (active : Bool) (i : Fin 5) :
    packFrame fields w cap n bits active (.original i) = (fields i).reverse := rfl

theorem pack_frame_rounds (fields : Fin 5 → Bits) (w cap n : ℕ) (bits : Bits) (active : Bool) :
    packFrame fields w cap n bits active .rounds = (samplerRound bits active).bits ∧
    packFrame fields w cap n bits active .roundsReverse = (samplerRound bits active).bits.reverse := by
  exact ⟨rfl,rfl⟩

theorem sampling_pack_store {n : ℕ} (u : Local) (fields : Fin 5 → Bits) (w cap : ℕ)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) (bank : Bank) :
    (samplingPackConfig u (Function.update (afterMaskFrame fields w cap n) .coinCount w.bits)
      X bits active).classical.stk (Fintype.equivFin Bank bank) =
        packFrame fields w cap n bits active bank := by
  simp only [samplingPackConfig,NativeControllerAssembly.mapConfig,
    NativeControllerAssembly.reindexStore,Equiv.symm_apply_apply,samplingSelectorLast,sourceConfig]
  simpa only [packFrame] using congrFun
    (sampling_pack_frame (afterMaskFrame fields w cap n) w bits active rfl) bank

def maskSamplingBudget (n w : ℕ) : ℕ := 4096*(n+1)^3+samplingExecutionBudget w

structure MaskSamplingGood (n : ℕ) (fields : Fin 5 → Bits) (w cap : ℕ)
    (i₀ : Reg n) (u : Local) (X : Operator (HybridController.Dimension n))
    (bits : Bits) (active : Bool) (path : Leaf n) : Prop where
  last_eq : path.receipt.last =
    samplingPackConfig u (Function.update (afterMaskFrame fields w cap n) .coinCount w.bits)
      (conjBranch (NativeInitialized.sourceMask n i₀) X) bits active
  public_eq : path.receipt.charge.public = ⟨w+1,0,0,Mask.ones (NativeWord.basisBits i₀),0⟩
  quantum_eq : path.receipt.last.quantum =
    ((1/2 : ℂ)^(w+1)) • (conjBranch (NativeInitialized.sourceMask n i₀) X)
  elapsed_le : path.elapsed ≤ maskSamplingBudget n w
  classical_le : path.receipt.charge.classical ≤ maskSamplingBudget n w

/-- The source mask is an actual known-gate run, followed by the actual
paid-window/fresh-bit sampler. The result is an ordered window-history/active
tree at live pack, with each leaf's own elapsed time and exact CP scalar. -/
theorem mask_sampling_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (fields : Fin 5 → Bits) (w cap : ℕ) (i₀ : Reg n) (v : Local)
    (X : Operator (HybridController.Dimension n)) (hbasis : fields 4 = NativeWord.basisBits i₀) :
    ∃ (u : Local) (paths : Bits → Bool → Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        MaskSamplingGood n fields w cap i₀ u X bits active (paths bits active)) ∧
      ∀ fuel : ℕ,maskSamplingBudget n w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .maskInitialize v (setupFrame fields w cap n) X) =
        (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
          (HybridController.run lowered B (fuel-(paths bits active).elapsed)
            (paths bits active).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits active).receipt))) := by
  let S := setupFrame fields w cap n
  let T := afterMaskFrame fields w cap n
  let Y := conjBranch (NativeInitialized.sourceMask n i₀) X
  obtain ⟨maskTicks,maskPaid,hmaskLast,hmaskPublic,_hmaskRequests,hmaskTicks,hmaskPrice,
      _hmaskRun,hmaskContinue⟩ := Mask.basis_complete n B v S i₀ X rfl
    (by change (fields 4).reverse = _; rw [hbasis]) rfl rfl rfl
  have hlast : maskPaid.last = samplerConfig (.copy .coinCount none) (putIO v none) T Y := by
    change maskPaid.last = samplerConfig (.copy .coinCount none) (putIO v none)
      (Mask.finalStore (setupFrame fields w cap n) (2+n)) Y at hmaskLast
    rw [mask_final_frame] at hmaskLast
    exact hmaskLast
  obtain ⟨u,samplePaths,hsampleGood,hsampleContinue⟩ := sampling_execution B w (putIO v none)
    T Y (after_mask_window fields w cap n) rfl rfl rfl
      (after_mask_sampling_fresh fields w cap n)
  let paths := fun bits active => HybridController.FrontierCalls.prepend maskTicks maskPaid
    (samplePaths bits active)
  refine ⟨u,paths,?_,?_⟩
  · intro bits hbits active
    have hg := hsampleGood bits hbits active
    have hlen := SamplerTree.history_length w bits hbits
    constructor
    · exact hg.last_eq
    · change maskPaid.charge.public.add (samplePaths bits active).receipt.charge.public = _
      rw [hmaskPublic,hg.public_eq]
      simp only [HybridController.PublicCharge.add,Nat.zero_add,Nat.add_zero]
    · change (samplePaths bits active).receipt.last.quantum = _
      rw [hg.last_eq]
      exact sampling_pack_quantum u _ Y w bits active hlen
    · change maskTicks+(samplePaths bits active).elapsed ≤ maskSamplingBudget n w
      have ht := hg.elapsed_le
      exact Nat.add_le_add hmaskTicks ht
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
    change HybridController.run lowered B fuel (samplerConfig .maskInitialize v S X) = _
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

theorem history_register (k : ℕ) (bits : Bits) (hbits : bits ∈ SamplerTree.histories k) :
    ∃ b : Reg k,List.ofFn b = bits := by
  induction k generalizing bits with
  | zero =>
    simp only [SamplerTree.histories,List.mem_singleton] at hbits
    subst bits
    exact ⟨fun i => Fin.elim0 i,rfl⟩
  | succ k ih =>
    simp only [SamplerTree.histories,List.mem_flatMap,List.mem_map] at hbits
    obtain ⟨bit,_,tail,htail,rfl⟩ := hbits
    obtain ⟨b,hb⟩ := ih tail htail
    refine ⟨Fin.cons bit b,?_⟩
    rw [List.ofFn_cons,hb]

def initializationBudget (n w : ℕ) : ℕ :=
  TrialEntry.resetEntryBudget n+maskSamplingBudget n w

structure InitializationGood (n : ℕ) (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n)
    (fields : Fin 5 → Bits) (w cap : ℕ) (i₀ : Reg n) (u : Local)
    (X : Operator (HybridController.Dimension n)) (b : Reg (localPhysicalQubits n))
    (bits : Bits) (active : Bool) (path : Leaf n) : Prop where
  last_eq : path.receipt.last =
    samplingPackConfig u (Function.update (afterMaskFrame fields w cap n) .coinCount w.bits)
      (conjBranch (NativeInitialized.sourceMask n i₀)
        ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X)) bits active
  quantum_eq : path.receipt.last.quantum =
    ((1/2 : ℂ)^(w+1)) • (conjBranch (NativeInitialized.sourceMask n i₀)
      ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X))
  public_eq : path.receipt.charge.public =
    ⟨w+1,0,0,(observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).gates+
      Mask.ones (NativeWord.basisBits i₀),
      (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).measurements⟩
  originals_eq : ∀ i : Fin 5,
    path.receipt.last.classical.stk (Fintype.equivFin Bank (.original i)) = (fields i).reverse
  rounds_eq : path.receipt.last.classical.stk (Fintype.equivFin Bank .rounds) =
    (samplerRound bits active).bits
  rounds_reverse_eq : path.receipt.last.classical.stk (Fintype.equivFin Bank .roundsReverse) =
    (samplerRound bits active).bits.reverse
  rounds_lt : samplerRound bits active < 2^w
  elapsed_le : path.elapsed ≤ initializationBudget n w
  classical_le : path.receipt.charge.classical ≤ initializationBudget n w

/-- Complete first-trial initialization on actual original fields. The
ordered reset histories are followed by ordered window histories and both
active outcomes. Each combined path retains its own elapsed fuel, all actual
notes/measurements/gates/coins, and the exact protected original tapes.

The leaf equivalence e is fixed before B, the raw scalar inputs, basis, and X.
No input positivity, nonzero mass, synchronized pack time, or supplied decoded
field is needed for this prefix of the original-input controller.
-/
theorem initialization_execution (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (A Ω T E Z : BinaryRationalInput) (w cap : ℕ) (p q : Fin n → Fin 4)
      (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) (v : Local)
      (X : Operator (HybridController.Dimension n)),
    let fields := originalFields A Ω T E Z n p q i₀
    ∃ (u : Bits → Local) (paths : Bits → Bits → Bool → Leaf n),
      (∀ (b : Reg (localPhysicalQubits n)) (bits : Bits),bits ∈ SamplerTree.histories w →
        ∀ active,InitializationGood n e fields w cap i₀ (u (List.ofFn b)) X b bits active
          (paths (List.ofFn b) bits active)) ∧
      ∀ fuel : ℕ,initializationBudget n w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .setupDone v (setupFrame fields w cap n) X) =
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun resetBits =>
          (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
            (HybridController.run lowered B (fuel-(paths resetBits bits active).elapsed)
              (paths resetBits bits active).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths resetBits bits active).receipt)))) := by
  obtain ⟨e,hentry⟩ := TrialEntry.setup_reset_execution n
  refine ⟨e,?_⟩
  intro A Ω T E Z w cap p q i₀ B v X
  let fields := originalFields A Ω T E Z n p q i₀
  let S := setupFrame fields w cap n
  obtain ⟨resetU,copyTicks,resetTails,_hcopyTicks,hentryGood,hentryContinue⟩ :=
    hentry B fields w cap v X
  let paid := TrialEntry.setupReceipt (localPhysicalQubits n) copyTicks v resetU S X
  let resetPaths := fun resetBits =>
    HybridController.FrontierCalls.prepend (19+copyTicks) paid (resetTails resetBits)
  have hresetGood : ∀ b : Reg (localPhysicalQubits n),
      TrialEntry.SetupGood n e fields w cap resetU X b (resetPaths (List.ofFn b)) := hentryGood
  have hresetContinue : ∀ fuel : ℕ,TrialEntry.resetEntryBudget n ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .setupDone v S X) =
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun resetBits =>
          (HybridController.run lowered B (fuel-(resetPaths resetBits).elapsed)
            (resetPaths resetBits).receipt.last).map
              (HybridController.Frontier.appendReceipt (resetPaths resetBits).receipt)) := hentryContinue
  let resetQuantum := fun resetBits => (resetPaths resetBits).receipt.last.quantum
  have samplers : ∀ resetBits : Bits,∃ (u : Local) (paths : Bits → Bool → Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        MaskSamplingGood n fields w cap i₀ u (resetQuantum resetBits) bits active (paths bits active)) ∧
      ∀ fuel : ℕ,maskSamplingBudget n w ≤ fuel →
      HybridController.run lowered B fuel
        (samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S (resetQuantum resetBits)) =
        (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
          (HybridController.run lowered B (fuel-(paths bits active).elapsed)
            (paths bits active).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits active).receipt))) := by
    intro resetBits
    exact mask_sampling_execution B fields w cap i₀ (ResetTree.finalLocal resetU)
      (resetQuantum resetBits) rfl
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
    · intro i
      change (samplePaths (List.ofFn b) bits active).receipt.last.classical.stk
        (Fintype.equivFin Bank (.original i)) = _
      rw [hs.last_eq]
      exact (sampling_pack_store (sampleU (List.ofFn b)) fields w cap _ bits active (.original i)).trans
        (pack_frame_original fields w cap n bits active i)
    · change (samplePaths (List.ofFn b) bits active).receipt.last.classical.stk
        (Fintype.equivFin Bank .rounds) = _
      rw [hs.last_eq]
      exact (sampling_pack_store (sampleU (List.ofFn b)) fields w cap _ bits active .rounds).trans
        (pack_frame_rounds fields w cap n bits active).1
    · change (samplePaths (List.ofFn b) bits active).receipt.last.classical.stk
        (Fintype.equivFin Bank .roundsReverse) = _
      rw [hs.last_eq]
      exact (sampling_pack_store (sampleU (List.ofFn b)) fields w cap _ bits active .roundsReverse).trans
        (pack_frame_rounds fields w cap n bits active).2
    · exact sampling_round_lt w bits active hlen
    · change (resetPaths (List.ofFn b)).elapsed+
        (samplePaths (List.ofFn b) bits active).elapsed ≤ initializationBudget n w
      exact Nat.add_le_add hr.elapsed_le hs.elapsed_le
    · change (resetPaths (List.ofFn b)).receipt.charge.classical+
        (samplePaths (List.ofFn b) bits active).receipt.charge.classical ≤ initializationBudget n w
      exact Nat.add_le_add hr.classical_le hs.classical_le
  · intro fuel hfuel
    have hentryRoom : TrialEntry.resetEntryBudget n ≤ fuel := by
      dsimp only [initializationBudget] at hfuel
      omega
    change HybridController.run lowered B fuel (samplerConfig .setupDone v S X) = _
    rw [hresetContinue fuel hentryRoom]
    apply List.flatMap_congr
    intro resetBits hresetBits
    obtain ⟨b,rfl⟩ := history_register (localPhysicalQubits n) resetBits hresetBits
    have hr := hresetGood b
    have hQ : resetQuantum (List.ofFn b) =
        (wireResetInstrument (localPhysicalQubits n)).branch (e b) X :=
      congrArg HybridController.Configuration.quantum hr.last_eq
    have hconfig : (resetPaths (List.ofFn b)).receipt.last =
        samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S (resetQuantum (List.ofFn b)) := by
      exact hr.last_eq.trans
        (congrArg (samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S) hQ.symm)
    have hroom : maskSamplingBudget n w ≤ fuel-(resetPaths (List.ofFn b)).elapsed := by
      have ht := hr.elapsed_le
      dsimp only [initializationBudget] at hfuel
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

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialInitialization
