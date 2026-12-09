import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplerTree
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Paid entry into the actual sampler and branchwise continuation at pack.
The active-coin frontier is not a machine halt. Every continuation below uses
its own elapsed ticks; no synchronized pack checkpoint is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical BigOperators

theorem sampler_classical_exact {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (ticks : ℕ) (l next : Label) (v u : Local) (S T : Store)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (sourceConfig l v S)=
      some (sourceConfig next u T)) :
    HybridController.run lowered B ticks (samplerConfig l v S X)=
      [HybridController.classicalReceipt
        (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
          (sourceConfig next u T)) X ticks
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig l v S))] := by
  have he := HybridController.classical_run lowered B ticks _ _ X
    (sampler_lower_source_run ticks _ _ hr)
    (by simp [NativeControllerAssembly.mapConfig,sourceConfig])
  simpa only [samplerConfig,sampler_lower_source_clock] using he

def samplerCopyBudget (w : ℕ) : ℕ :=
  (5*w.bits.length+4)*(12*w.bits.length+9)

/-- The fixed window tape is actually copied to the counter. All three copy
ports are checked against the real binaryCopy input, rather than supplying a
computed count to the interactive program. -/
theorem sampler_copy_window (w : ℕ) (v : Local) (S : Store)
    (hw : S .window=w.bits) (hc : S .coinCount=[]) (ht : S .copyTemporary=[]) :
    ∃ u : Local,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.copy .coinCount none) v S)
      (sourceConfig (.decrement .coinCount .borrow) u
        (Function.update S .coinCount w.bits)) (samplerCopyBudget w) := by
  have hp : ∀ j,S (copyBanks .coinCount j)=(binaryCopyInput w.bits).tapes j := by
    intro j
    fin_cases j <;> simp [copyBanks,binaryCopyInput,hw,hc,ht]
  obtain ⟨u,he⟩ := setup_copy .coinCount v S w.bits hp
  refine ⟨u,?_⟩
  rw [setup_copy_frame .coinCount S w.bits hp] at he
  simpa only [afterCopy,samplerCopyBudget,copyBanks,Matrix.cons_val] using he

namespace SamplerTree

/-- Complete ordinary histories can be summed as a uniform finite register.
This equality may be used for round-dependent quantum/public observables;
history-dependent classical prices continue to use the actual pathwise cap. -/
theorem histories_sum {V : Type} [AddCommMonoid V] (k : ℕ) (f : Bits → V) :
    ((histories k).map f).sum=∑ z : Reg k,f (List.ofFn z) := by
  induction k generalizing f with
  | zero => simp [histories]
  | succ k ih =>
    calc
      ((histories (k+1)).map f).sum=
          ((histories k).map (fun bits => f (false::bits))).sum+
          ((histories k).map (fun bits => f (true::bits))).sum := by
            simp [histories,List.map_map,Function.comp_def]
      _=(∑ z : Reg k,f (false::List.ofFn z))+
          (∑ z : Reg k,f (true::List.ofFn z)) := by rw [ih,ih]
      _=∑ z : Reg (k+1),f (List.ofFn z) := by
        have he := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bool))
          (fun z : Reg (k+1) => f (List.ofFn z))
        rw [←he]
        simp only [Fintype.sum_prod_type,Fintype.sum_bool]
        change _=(∑ z : Reg k,f (List.ofFn (Fin.cons true z)))+
          (∑ z : Reg k,f (List.ofFn (Fin.cons false z)))
        simp only [List.ofFn_cons]
        exact add_comm _ _

theorem good_prepend {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bound extra ticks : ℕ)
    (bits : Bits) (leaf : Leaf n) (paid : Receipt n)
    (hg : Good v S X bound bits leaf)
    (ht : ticks ≤ extra) (hp : paid.charge.classical ≤ extra)
    (hpub : paid.charge.public=HybridController.zeroPublic)
    (hcoins : coinHistory paid.events=[]) :
    Good v S X (extra+bound) bits
      (HybridController.FrontierCalls.prepend ticks paid leaf) := by
  constructor
  · exact hg.last_eq
  · change paid.charge.public.add leaf.receipt.charge.public=_
    rw [hpub,hg.public_eq]
    simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,Nat.zero_add]
  · change coinHistory (paid.events++leaf.receipt.events)=bits
    rw [coinHistory_append,hcoins,List.nil_append,hg.coins_eq]
  · exact Nat.add_le_add ht hg.elapsed_le
  · exact Nat.add_le_add hp hg.classical_le

/-- Paid window loading followed by the complete real sample tree. All
non-counter ports are protected by the real copy and source-call frames. -/
theorem window_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (w : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hw : S .window=w.bits) (hc : S .coinCount=[])
    (ht : S .copyTemporary=[]) (hct : S .counterTemporary=[]) :
    ∃ (u : Local) (ticks : ℕ),ticks ≤ samplerCopyBudget w ∧
    ∀ depth : ℕ,potential w w.bits.length (S .sampleReverse).length ≤ depth →
    ∃ leaves : Bits → Leaf n,
      HybridController.Frontier.run lowered B samplerActiveHit (ticks+depth)
        (samplerConfig (.copy .coinCount none) v S X)=
          (histories w).map leaves ∧
      ∀ bits ∈ histories w,
        Good u (Function.update S .coinCount w.bits) X
          (samplerCopyBudget w+potential w w.bits.length (S .sampleReverse).length)
          bits (leaves bits) := by
  obtain ⟨u,ticks,hr,hclock⟩ := sampler_copy_window w v S hw hc ht
  have hticks := (sampler_ticks_le_clock ticks _ _ hr).trans hclock
  refine ⟨u,ticks,hticks,?_⟩
  intro depth hdepth
  let T := Function.update S .coinCount w.bits
  obtain ⟨leaves,he,hgood⟩ := execution B w depth u T w.bits X
    (by simpa only [T,Function.update_of_ne (by decide :
      Bank.sampleReverse≠Bank.coinCount)] using hdepth)
    (by simp [T]) (by simp [T,hct]) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits w)
  let paid : Receipt n := HybridController.classicalReceipt
    (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
      (sourceConfig (.decrement .coinCount .borrow) u T)) X ticks
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig (.copy .coinCount none) v S))
  refine ⟨fun bits => HybridController.FrontierCalls.prepend ticks paid (leaves bits),?_,?_⟩
  · rw [sampler_classical_advance B ticks depth _ _ _ _ _ _ X hr,he,List.map_map]
    rfl
  · intro bits hbits
    have hg := good_prepend u T X _ (samplerCopyBudget w) ticks bits (leaves bits) paid
      (hgood bits hbits) hticks hclock rfl (coinHistory_classical ticks)
    simpa only [T,Function.update_of_ne (by decide :
      Bank.sampleReverse≠Bank.coinCount)] using hg

end SamplerTree

theorem sampler_classical_continue {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (ticks fuel : ℕ) (l next : Label) (v u : Local) (S T : Store)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (sourceConfig l v S)=
      some (sourceConfig next u T)) (ht : ticks ≤ fuel) :
    HybridController.run lowered B fuel (samplerConfig l v S X)=
      (HybridController.run lowered B (fuel-ticks) (samplerConfig next u T X)).map
        (HybridController.Frontier.appendReceipt
          (HybridController.classicalReceipt
            (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
              (sourceConfig next u T)) X ticks
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig l v S)))) := by
  conv_lhs => rw [show fuel=ticks+(fuel-ticks) by omega]
  rw [HybridController.run_add,
    sampler_classical_exact B ticks l next v u S T X hr]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

/-- These are the actual empty scratch ports established by paid trial cleanup
and preserved through reset/mask. They are internal composition conditions,
never additional premises of the original-input controller specification. -/
structure SamplingFresh (S : Store) : Prop where
  sample : S .sampleReverse=[]
  active : S .active=[]
  rounds : S .rounds=[]
  roundsReverse : S .roundsReverse=[]
  trim : S .trim=[]
  copyRestore : S .copyRestore=[]

def samplingAfterCoinStore (S : Store) (bits : Bits) (active : Bool) : Store :=
  Function.update (SamplerTree.finalStore S bits) .active [active]

def samplingSelectorFirst (v : Local) (S : Store) (bits : Bits) (active : Bool) : SourceConfig :=
  sourceConfig .activeRead (putIO (putCounter v (false,none)) none)
    (samplingAfterCoinStore S bits active)

def samplingSelectorLast (v : Local) (S : Store) (bits : Bits) (active : Bool) : SourceConfig :=
  sourceConfig (afterEmit .roundsReverse)
    (putIO (putIO (putCounter v (false,none)) none) none)
    (samplerSelectedStore (samplingAfterCoinStore S bits active) bits active)

def samplingLastCoin {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) :
    SamplerTree.Receipt n :=
  samplerCoinReceipt .activeRead .active (putIO (putCounter v (false,none)) none)
    (SamplerTree.finalStore S bits) (((1/2 : ℂ)^bits.length) • X) active

def samplingPackConfig {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) :
    HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n :=
  ⟨NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
      (samplingSelectorLast v S bits active),
    (1/2 : ℂ) • (((1/2 : ℂ)^bits.length) • X),.running⟩

theorem sampling_last_coin_first {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool)
    (hs : SamplingFresh S) :
    (samplingLastCoin v S X bits active).last=
      ⟨NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
          (samplingSelectorFirst v S bits active),
        (1/2 : ℂ) • (((1/2 : ℂ)^bits.length) • X),.running⟩ := by
  simp only [samplingLastCoin,samplerCoinReceipt,samplerConfig,samplingSelectorFirst,
    samplingAfterCoinStore,SamplerTree.finalStore,Function.update_of_ne (by decide :
      Bank.active≠Bank.sampleReverse),Function.update_of_ne (by decide :
      Bank.active≠Bank.coinCount),hs.active]

theorem sampling_selector_source (v : Local) (S : Store) (bits : Bits) (active : Bool)
    (hs : SamplingFresh S) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (samplingSelectorFirst v S bits active)
      (samplingSelectorLast v S bits active) (300*(1+bits.length)^2) := by
  apply sampler_select_and_encode
  · simp [samplingAfterCoinStore]
  · simp [samplingAfterCoinStore,SamplerTree.finalStore,hs.sample]
  · simp [samplingAfterCoinStore,SamplerTree.finalStore,hs.rounds]
  · simp [samplingAfterCoinStore,SamplerTree.finalStore,hs.roundsReverse]
  · simp [samplingAfterCoinStore,SamplerTree.finalStore,hs.trim]
  · simp [samplingAfterCoinStore,SamplerTree.finalStore,hs.copyRestore]

/-- The final fair coin is an actual interaction, not an artificial edge from
the stopped observer frontier. This equality retains both zero-mass leaves. -/
theorem sampling_active_continue {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (fuel : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (bits : Bits) :
    HybridController.run lowered B (fuel+1) (SamplerTree.finalConfig v S X bits)=
      [false,true].flatMap (fun active =>
        (HybridController.run lowered B fuel (samplingLastCoin v S X bits active).last).map
          (HybridController.Frontier.appendReceipt (samplingLastCoin v S X bits active))) := by
  change HybridController.run lowered B (fuel+1)
    (samplerConfig .activeCoin (putIO (putCounter v (false,none)) none)
      (SamplerTree.finalStore S bits) (((1/2 : ℂ)^bits.length) • X))=_
  rw [HybridController.run,sampler_active_coin]
  simp only [List.flatMap_map]
  rfl

def samplingTailReceipt {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool)
    (ticks : ℕ) : SamplerTree.Receipt n :=
  HybridController.Frontier.appendReceipt (samplingLastCoin v S X bits active)
    (HybridController.classicalReceipt
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
        (samplingSelectorLast v S bits active))
      ((1/2 : ℂ) • (((1/2 : ℂ)^bits.length) • X)) ticks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (samplingSelectorFirst v S bits active)))

theorem sampling_tail_last {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) (ticks : ℕ) :
    (samplingTailReceipt v S X bits active ticks).last=
      samplingPackConfig v S X bits active := rfl

theorem sampling_tail_public {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) (ticks : ℕ) :
    (samplingTailReceipt v S X bits active ticks).charge.public=⟨1,0,0,0,0⟩ := rfl

theorem sampling_tail_coins {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) (ticks : ℕ) :
    SamplerTree.coinHistory (samplingTailReceipt v S X bits active ticks).events=[active] := by
  change SamplerTree.coinHistory ([.coin active]++List.replicate ticks .classical)=[active]
  rw [SamplerTree.coinHistory_append,SamplerTree.coinHistory_classical]
  rfl

/-- Each active branch has its own actual selector duration. The continuation
uses exactly its own remaining fuel. There is no early fake halt at pack and
no hidden assertion that the two branch durations agree. -/
theorem sampling_tail_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (bits : Bits) (hs : SamplingFresh S) :
    ∃ ticks : Bool → ℕ,
      (∀ active,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource (ticks active) (samplingSelectorFirst v S bits active)=
          some (samplingSelectorLast v S bits active) ∧
        ticks active ≤ 300*(1+bits.length)^2 ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource (ticks active)
          (samplingSelectorFirst v S bits active) ≤ 300*(1+bits.length)^2) ∧
      ∀ fuel : ℕ,1+300*(1+bits.length)^2 ≤ fuel →
      HybridController.run lowered B fuel (SamplerTree.finalConfig v S X bits)=
        [false,true].flatMap (fun active =>
          (HybridController.run lowered B (fuel-1-ticks active)
            (samplingPackConfig v S X bits active)).map
              (HybridController.Frontier.appendReceipt
                (samplingTailReceipt v S X bits active (ticks active)))) := by
  have he : ∀ active : Bool,∃ ticks : ℕ,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (samplingSelectorFirst v S bits active)=
        some (samplingSelectorLast v S bits active) ∧
      ticks ≤ 300*(1+bits.length)^2 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
        (samplingSelectorFirst v S bits active) ≤ 300*(1+bits.length)^2 := by
    intro active
    obtain ⟨ticks,hr,hclock⟩ := sampling_selector_source v S bits active hs
    exact ⟨ticks,hr,(sampler_ticks_le_clock ticks _ _ hr).trans hclock,hclock⟩
  choose ticks hrun hticks hclock using he
  refine ⟨ticks,fun active => ⟨hrun active,hticks active,hclock active⟩,?_⟩
  intro fuel hbound
  conv_lhs => rw [show fuel=(fuel-1)+1 by omega]
  rw [sampling_active_continue]
  apply List.flatMap_congr
  intro active _
  rw [sampling_last_coin_first v S X bits active hs]
  have hc := sampler_classical_continue B (ticks active) (fuel-1) .activeRead
    (afterEmit .roundsReverse) (putIO (putCounter v (false,none)) none)
    (putIO (putIO (putCounter v (false,none)) none) none)
    (samplingAfterCoinStore S bits active)
    (samplerSelectedStore (samplingAfterCoinStore S bits active) bits active)
    ((1/2 : ℂ) • (((1/2 : ℂ)^bits.length) • X)) (hrun active) (by
      have ht := hticks active
      omega)
  change HybridController.run lowered B (fuel-1)
      ⟨NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
          (samplingSelectorFirst v S bits active),
        (1/2 : ℂ) • (((1/2 : ℂ)^bits.length) • X),.running⟩=_ at hc
  rw [hc,List.map_map]
  congr 1
  funext rest
  exact (HybridController.Frontier.appendReceipt_assoc
    (samplingLastCoin v S X bits active) _ rest).symm

theorem sampling_fresh_update_coin (S : Store) (bits : Bits) (hs : SamplingFresh S) :
    SamplingFresh (Function.update S .coinCount bits) := by
  constructor
  · simpa only [Function.update_of_ne (by decide : Bank.sampleReverse≠Bank.coinCount)] using hs.sample
  · simpa only [Function.update_of_ne (by decide : Bank.active≠Bank.coinCount)] using hs.active
  · simpa only [Function.update_of_ne (by decide : Bank.rounds≠Bank.coinCount)] using hs.rounds
  · simpa only [Function.update_of_ne (by decide : Bank.roundsReverse≠Bank.coinCount)] using hs.roundsReverse
  · simpa only [Function.update_of_ne (by decide : Bank.trim≠Bank.coinCount)] using hs.trim
  · simpa only [Function.update_of_ne (by decide : Bank.copyRestore≠Bank.coinCount)] using hs.copyRestore

theorem sampling_tail_classical {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) (ticks : ℕ)
    (hs : SamplingFresh S) :
    (samplingTailReceipt v S X bits active ticks).charge.classical=
      4+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (samplingSelectorFirst v S bits active) := by
  change (2*((SamplerTree.finalStore S bits) .active).length+4)+
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (samplingSelectorFirst v S bits active)=_
  simp only [SamplerTree.finalStore,Function.update_of_ne (by decide :
    Bank.active≠Bank.sampleReverse),Function.update_of_ne (by decide :
    Bank.active≠Bank.coinCount),hs.active,List.length_nil,Nat.mul_zero,Nat.zero_add]

def samplingExecutionBudget (w : ℕ) : ℕ :=
  samplerCopyBudget w+SamplerTree.potential w w.bits.length 0+4+300*(1+w)^2

/-- A path reaching the live pack entry. Its complete receipt is genuine; the
observer fields are not registers of the controller. The fair count includes
the active coin even when w=0 or when the sampled round is zero. -/
structure SamplingPathGood {n : ℕ} (u : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (w : ℕ) (bits : Bits) (active : Bool)
    (path : SamplerTree.Leaf n) : Prop where
  last_eq : path.receipt.last=samplingPackConfig u S X bits active
  public_eq : path.receipt.charge.public=⟨w+1,0,0,0,0⟩
  coins_eq : SamplerTree.coinHistory path.receipt.events=bits++[active]
  elapsed_le : path.elapsed ≤ samplingExecutionBudget w
  classical_le : path.receipt.charge.classical ≤ samplingExecutionBudget w

/-- Same-run sampler endpoint: the fixed program pays for copying its actual
window tape, requests exactly w+1 fresh bits, canonically builds the selected
round and its reverse, and reaches the actual pack continuation on every leaf.

The equality holds for every sufficiently large total fuel and any subsequent
controller continuation. Each path subtracts its OWN elapsed ticks. It neither
pads a live pack state nor assumes that active/inactive paths synchronize.
All protected tapes are those of the real incoming frame. -/
theorem sampling_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (w : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hw : S .window=w.bits) (hc : S .coinCount=[])
    (ht : S .copyTemporary=[]) (hct : S .counterTemporary=[]) (hs : SamplingFresh S) :
    ∃ (u : Local) (paths : Bits → Bool → SamplerTree.Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        SamplingPathGood u (Function.update S .coinCount w.bits) X w bits active
          (paths bits active)) ∧
      ∀ fuel : ℕ,samplingExecutionBudget w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig (.copy .coinCount none) v S X)=
        (SamplerTree.histories w).flatMap (fun bits =>
          [false,true].flatMap (fun active =>
            (HybridController.run lowered B (fuel-(paths bits active).elapsed)
              (paths bits active).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths bits active).receipt))) := by
  obtain ⟨u,copyTicks,hcopyTicks,hwindow⟩ := SamplerTree.window_execution B w v S X hw hc ht hct
  let T := Function.update S .coinCount w.bits
  let depth := SamplerTree.potential w w.bits.length 0
  let firstBound := samplerCopyBudget w+depth
  obtain ⟨leaves,hfront,hgood⟩ := hwindow depth
    (by simpa only [hs.sample,List.length_nil,depth] using (le_rfl : depth ≤ depth))
  have hfresh : SamplingFresh T := sampling_fresh_update_coin S w.bits hs
  have tails : ∀ bits : Bits,∃ ticks : Bool → ℕ,
      (∀ active,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource (ticks active) (samplingSelectorFirst u T bits active)=
          some (samplingSelectorLast u T bits active) ∧
        ticks active ≤ 300*(1+bits.length)^2 ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource (ticks active)
          (samplingSelectorFirst u T bits active) ≤ 300*(1+bits.length)^2) ∧
      ∀ fuel : ℕ,1+300*(1+bits.length)^2 ≤ fuel →
      HybridController.run lowered B fuel (SamplerTree.finalConfig u T X bits)=
        [false,true].flatMap (fun active =>
          (HybridController.run lowered B (fuel-1-ticks active)
            (samplingPackConfig u T X bits active)).map
              (HybridController.Frontier.appendReceipt
                (samplingTailReceipt u T X bits active (ticks active)))) := by
    intro bits
    exact sampling_tail_execution B u T X bits hfresh
  choose ticks htailBounds htailRun using tails
  let paths : Bits → Bool → SamplerTree.Leaf n := fun bits active =>
    ⟨(leaves bits).elapsed+1+ticks bits active,
      HybridController.Frontier.appendReceipt (leaves bits).receipt
        (samplingTailReceipt u T X bits active (ticks bits active))⟩
  have good : ∀ bits ∈ SamplerTree.histories w,
      SamplerTree.Good u T X firstBound bits (leaves bits) := by
    intro bits hbits
    simpa only [T,firstBound,depth,hs.sample,List.length_nil] using hgood bits hbits
  refine ⟨u,paths,?_,?_⟩
  · intro bits hbits active
    have hg := good bits hbits
    have hlen := SamplerTree.history_length w bits hbits
    have htb := htailBounds bits active
    constructor
    · exact sampling_tail_last u T X bits active (ticks bits active)
    · change (leaves bits).receipt.charge.public.add
        (samplingTailReceipt u T X bits active (ticks bits active)).charge.public=_
      rw [hg.public_eq,sampling_tail_public,hlen]
      simp only [HybridController.PublicCharge.add,Nat.add_zero]
    · change SamplerTree.coinHistory ((leaves bits).receipt.events++
        (samplingTailReceipt u T X bits active (ticks bits active)).events)=_
      rw [SamplerTree.coinHistory_append,hg.coins_eq,sampling_tail_coins]
    · change (leaves bits).elapsed+1+ticks bits active ≤ samplingExecutionBudget w
      have hl := hg.elapsed_le
      have hticks := htb.2.1
      rw [hlen] at hticks
      dsimp only [samplingExecutionBudget,firstBound,depth] at *
      omega
    · change (leaves bits).receipt.charge.classical+
        (samplingTailReceipt u T X bits active (ticks bits active)).charge.classical ≤ _
      rw [sampling_tail_classical u T X bits active (ticks bits active) hfresh]
      have hclass := hg.classical_le
      have htc := htb.2.2
      rw [hlen] at htc
      dsimp only [samplingExecutionBudget,firstBound,depth] at *
      omega
  · intro fuel hFuel
    have hdepth : copyTicks+depth ≤ fuel := by
      dsimp only [samplingExecutionBudget] at hFuel
      dsimp only [depth]
      omega
    rw [HybridController.Frontier.resume_exact_of_le lowered B samplerActiveHit
      (copyTicks+depth) fuel (samplerConfig (.copy .coinCount none) v S X) hdepth,hfront]
    simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro bits hbits
    have hg := good bits hbits
    have hlen := SamplerTree.history_length w bits hbits
    have hremain : 1+300*(1+bits.length)^2 ≤ fuel-(leaves bits).elapsed := by
      have hticks := hg.elapsed_le
      rw [hlen]
      dsimp only [samplingExecutionBudget,firstBound,depth] at *
      omega
    unfold HybridController.Frontier.resume
    rw [hg.last_eq,htailRun bits (fuel-(leaves bits).elapsed) hremain]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro active _
    have hsub : fuel-(leaves bits).elapsed-1-ticks bits active=
        fuel-((leaves bits).elapsed+1+ticks bits active) := by omega
    rw [hsub]
    change (HybridController.run lowered B
        (fuel-((leaves bits).elapsed+1+ticks bits active))
        (samplingPackConfig u T X bits active)).map _=_
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc (leaves bits).receipt
      (samplingTailReceipt u T X bits active (ticks bits active)) rest).symm

/-- The field handed to the paid native packer is canonical, not the padded
sample word. Both orientations are physically present at this entry. -/
theorem sampling_pack_rounds {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) :
    (samplingPackConfig v S X bits active).classical.stk (Fintype.equivFin Bank Bank.rounds)=
        (samplerRound bits active).bits ∧
    (samplingPackConfig v S X bits active).classical.stk (Fintype.equivFin Bank Bank.roundsReverse)=
        (samplerRound bits active).bits.reverse := by
  constructor <;>
    simp only [samplingPackConfig,NativeControllerAssembly.mapConfig,
      NativeControllerAssembly.reindexStore,Equiv.symm_apply_apply,samplingSelectorLast,
      sourceConfig,samplerSelectedStore]

theorem sampling_pack_quantum {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (w : ℕ) (bits : Bits) (active : Bool)
    (hlen : bits.length=w) :
    (samplingPackConfig v S X bits active).quantum=((1/2 : ℂ)^(w+1)) • X := by
  change (1/2 : ℂ) • (((1/2 : ℂ)^bits.length) • X)=_
  rw [hlen,smul_smul,pow_succ,mul_comm (1/2 : ℂ) ((1/2 : ℂ)^w)]

theorem sampling_round_lt (w : ℕ) (bits : Bits) (active : Bool) (hlen : bits.length=w) :
    samplerRound bits active<2^w := by
  cases active with
  | false => simp [samplerRound]
  | true =>
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits<2^w
    rw [NativeWord.binaryValue_eq_lsb,←hlen]
    exact binary_lsb_value_lt_pow_length bits

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
