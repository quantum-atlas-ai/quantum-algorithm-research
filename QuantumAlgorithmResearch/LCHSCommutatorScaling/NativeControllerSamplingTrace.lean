import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual event support of the paid sampler.
The stronger endpoint retains the original exact forest and every path's own
elapsed ticks. Its extra trace conclusion is proved from real classical and
coin receipts; it is not inferred from public charge or coin projections.
No notes, known gates, measurements or oracle calls are hidden in the sampler.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.SamplingTrace
open Turing

open scoped Classical BigOperators

def OnlyClassicalCoins (events : List HybridController.Event) : Prop :=
  ∀ event∈events,event=.classical ∨ ∃ bit : Bool,event=.coin bit

theorem only_append (a b : List HybridController.Event)
    (ha : OnlyClassicalCoins a) (hb : OnlyClassicalCoins b) :
    OnlyClassicalCoins (a++b) := by
  intro event he
  rcases List.mem_append.mp he with he|he
  · exact ha event he
  · exact hb event he

theorem classical_events (ticks : ℕ) :
    OnlyClassicalCoins (List.replicate ticks .classical) := by
  intro event he
  exact Or.inl (List.eq_of_mem_replicate he)

theorem coin_events (bit : Bool) : OnlyClassicalCoins [.coin bit] := by
  intro event he
  exact Or.inr ⟨bit,List.mem_singleton.mp he⟩

theorem no_notes (events : List HybridController.Event) (h : OnlyClassicalCoins events) :
    ∀ (mark : HybridController.Mark) (snapshot : HybridController.Snapshot),
      HybridController.Event.note mark snapshot ∉ events := by
  intro mark snapshot he
  rcases h _ he with he|⟨bit,he⟩ <;> cases he

theorem legal_events (n : ℕ) (events : List HybridController.Event)
    (h : OnlyClassicalCoins events) : HybridController.legalEvents n events := by
  intro event he
  rcases h event he with rfl|⟨bit,rfl⟩ <;> trivial

/-- Every leaf of the actual active-coin frontier has only the events emitted
by its real classical segments and real sample coins. Zero operators are not
tested or removed, and the whole frontier is covered. -/
theorem frontier_events {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ) (k : ℕ) :
    ∀ (depth : ℕ) (v : Local) (S : Store) (input : Bits)
      (X : Operator (HybridController.Dimension n)),
    SamplerTree.potential k input.length (S .sampleReverse).length ≤ depth →
    S .coinCount=input → S .counterTemporary=[] →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=k →
    ∀ leaf∈HybridController.Frontier.run lowered B samplerActiveHit depth
      (samplerConfig (.decrement .coinCount .borrow) v S X),
      OnlyClassicalCoins leaf.receipt.events := by
  induction k with
  | zero =>
    intro depth v S input X hdepth hb ht hk leaf hleaf
    obtain ⟨ticks,hticks,hfront⟩ := sampler_zero_frontier B v S input hb ht hk X
    have htd : ticks ≤ depth :=
      hticks.trans ((SamplerTree.potential_zero input.length
        (S .sampleReverse).length).trans hdepth)
    have he := hfront (depth-ticks)
    rw [show ticks+(depth-ticks)=depth by omega] at he
    rw [he] at hleaf
    have hleaf' := List.mem_singleton.mp hleaf
    subst leaf
    exact classical_events ticks
  | succ k ih =>
    intro depth v S input X hdepth hb ht hk leaf hleaf
    have hp : 0<Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input := by omega
    obtain ⟨output,hlen,hvalue,ticks,hr,hclock⟩ := sampler_next_sample v S input hb ht hp
    have hticks : ticks ≤ 10*(1+input.length)^2+1 :=
      (sampler_ticks_le_clock ticks _ _ hr).trans hclock
    have hchildValue : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue output=k := by omega
    let T := Function.update S .coinCount output
    let paid : SamplerTree.Receipt n := HybridController.classicalReceipt
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
        (sourceConfig .sampleCoin (putCounter v (true,none)) T)) X ticks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
        (sourceConfig (.decrement .coinCount .borrow) v S))
    let coin (bit : Bool) : SamplerTree.Receipt n :=
      samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse
        (putCounter v (true,none)) T X bit
    let restDepth := depth-ticks-1
    have hbudget := SamplerTree.potential_step k input.length (S .sampleReverse).length
    have hres : SamplerTree.potential k input.length
        ((S .sampleReverse).length+1) ≤ restDepth := by
      dsimp only [restDepth]
      omega
    have htd : ticks+1 ≤ depth := by omega
    have children (bit : Bool) :
        ∀ child∈HybridController.Frontier.run lowered B samplerActiveHit restDepth (coin bit).last,
          OnlyClassicalCoins child.receipt.events := by
      have hc := ih restDepth (putCounter v (true,none))
        (Function.update T .sampleReverse (bit::S .sampleReverse)) output ((1/2 : ℂ) • X)
        (by simpa only [hlen,Function.update_self,List.length_cons] using hres)
        (by simp [T]) (by simp [T,ht]) hchildValue
      simpa only [coin,samplerCoinReceipt,T,Function.update_of_ne (by decide :
        Bank.sampleReverse≠Bank.coinCount),hlen,Function.update_self,List.length_cons] using hc
    have hpref := sampler_classical_advance B ticks (restDepth+1)
      (.decrement .coinCount .borrow) .sampleCoin v (putCounter v (true,none)) S T X hr
    rw [show ticks+(restDepth+1)=depth by dsimp only [restDepth]; omega] at hpref
    rw [hpref,SamplerTree.coin_frontier] at hleaf
    obtain ⟨middle,hmiddle,rfl⟩ := List.mem_map.mp hleaf
    obtain ⟨bit,_hbit,hLifted⟩ := List.mem_flatMap.mp hmiddle
    obtain ⟨child,hChildRun,hChildEq⟩ := List.mem_map.mp hLifted
    subst middle
    change OnlyClassicalCoins (paid.events++((coin bit).events++child.receipt.events))
    exact only_append _ _ (classical_events ticks)
      (only_append _ _ (coin_events bit) (children bit child hChildRun))

/-- The same paid window-copy and complete active frontier, with actual
event support added to its existing full Good receipt. -/
theorem window_execution_with_trace {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (w : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hw : S .window=w.bits) (hc : S .coinCount=[])
    (ht : S .copyTemporary=[]) (hct : S .counterTemporary=[]) :
    ∃ (u : Local) (ticks : ℕ),ticks ≤ samplerCopyBudget w ∧
    ∀ depth : ℕ,SamplerTree.potential w w.bits.length (S .sampleReverse).length ≤ depth →
    ∃ leaves : Bits → SamplerTree.Leaf n,
      HybridController.Frontier.run lowered B samplerActiveHit (ticks+depth)
        (samplerConfig (.copy .coinCount none) v S X)=
          (SamplerTree.histories w).map leaves ∧
      ∀ bits∈SamplerTree.histories w,
        SamplerTree.Good u (Function.update S .coinCount w.bits) X
          (samplerCopyBudget w+SamplerTree.potential w w.bits.length (S .sampleReverse).length)
          bits (leaves bits) ∧ OnlyClassicalCoins (leaves bits).receipt.events := by
  obtain ⟨u,ticks,hr,hclock⟩ := sampler_copy_window w v S hw hc ht
  have hticks := (sampler_ticks_le_clock ticks _ _ hr).trans hclock
  refine ⟨u,ticks,hticks,?_⟩
  intro depth hdepth
  let T := Function.update S .coinCount w.bits
  have hdepth' : SamplerTree.potential w w.bits.length (T .sampleReverse).length ≤ depth := by
    simpa only [T,Function.update_of_ne (by decide : Bank.sampleReverse≠Bank.coinCount)] using hdepth
  have hb : T .coinCount=w.bits := by simp [T]
  have hct' : T .counterTemporary=[] := by simp [T,hct]
  obtain ⟨leaves,he,hgood⟩ := SamplerTree.execution B w depth u T w.bits X
    hdepth' hb hct' (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits w)
  let paid : SamplerTree.Receipt n := HybridController.classicalReceipt
    (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
      (sourceConfig (.decrement .coinCount .borrow) u T)) X ticks
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig (.copy .coinCount none) v S))
  refine ⟨fun bits => HybridController.FrontierCalls.prepend ticks paid (leaves bits),?_,?_⟩
  · rw [sampler_classical_advance B ticks depth _ _ _ _ _ _ X hr,he,List.map_map]
    rfl
  · intro bits hbits
    constructor
    · have hg := SamplerTree.good_prepend u T X _ (samplerCopyBudget w) ticks bits (leaves bits) paid
        (hgood bits hbits) hticks hclock rfl (SamplerTree.coinHistory_classical ticks)
      simpa only [T,Function.update_of_ne (by decide :
        Bank.sampleReverse≠Bank.coinCount)] using hg
    · have hleaf : leaves bits∈HybridController.Frontier.run lowered B samplerActiveHit depth
          (samplerConfig (.decrement .coinCount .borrow) u T X) := by
        rw [he]
        exact List.mem_map.mpr ⟨bits,hbits,rfl⟩
      exact only_append _ _ (classical_events ticks)
        (frontier_events B w depth u T w.bits X hdepth' hb hct'
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits w) _ hleaf)

theorem tail_events {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) (ticks : ℕ) :
    OnlyClassicalCoins (samplingTailReceipt v S X bits active ticks).events :=
  only_append _ _ (coin_events active) (classical_events ticks)

theorem sampling_execution_with_trace {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (w : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hw : S .window=w.bits) (hc : S .coinCount=[])
    (ht : S .copyTemporary=[]) (hct : S .counterTemporary=[]) (hs : SamplingFresh S) :
    ∃ (u : Local) (paths : Bits → Bool → SamplerTree.Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        SamplingPathGood u (Function.update S .coinCount w.bits) X w bits active
          (paths bits active) ∧ OnlyClassicalCoins (paths bits active).receipt.events) ∧
      ∀ fuel : ℕ,samplingExecutionBudget w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig (.copy .coinCount none) v S X)=
        (SamplerTree.histories w).flatMap (fun bits =>
          [false,true].flatMap (fun active =>
            (HybridController.run lowered B (fuel-(paths bits active).elapsed)
              (paths bits active).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths bits active).receipt))) := by
  obtain ⟨u,copyTicks,hcopyTicks,hwindow⟩ := window_execution_with_trace B w v S X hw hc ht hct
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
    simpa only [T,firstBound,depth,hs.sample,List.length_nil] using (hgood bits hbits).1
  have trace : ∀ bits∈SamplerTree.histories w,OnlyClassicalCoins (leaves bits).receipt.events := by
    intro bits hbits
    exact (hgood bits hbits).2
  refine ⟨u,paths,?_,?_⟩
  · intro bits hbits active
    constructor
    · have hg := good bits hbits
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
    · change OnlyClassicalCoins ((leaves bits).receipt.events++
        (samplingTailReceipt u T X bits active (ticks bits active)).events)
      exact only_append _ _ (trace bits hbits) (tail_events u T X bits active (ticks bits active))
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


end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.SamplingTrace
