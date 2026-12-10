import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSampling
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrontier
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrontierCalls
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetupTransport
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical BigOperators

theorem sampler_coin_test_positive (v : Local) (S : Store)
    (hv : v.native.builder.counter.1=true) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .coinTest v S)
      (sourceConfig .sampleCoin v S) 1 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,hv]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hv]

theorem sampler_coin_test_zero (v : Local) (S : Store)
    (hv : v.native.builder.counter.1=false) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .coinTest v S)
      (sourceConfig (.drain .coinCount 0) v S) 1 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,hv]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hv]

theorem sampler_next_sample (v : Local) (S : Store) (input : Bits)
    (hb : S .coinCount=input) (ht : S .counterTemporary=[])
    (hp : 0<Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input) :
    ∃ output : Bits,output.length=input.length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue output+1=
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement .coinCount .borrow) v S)
        (sourceConfig .sampleCoin (putCounter v (true,none))
          (Function.update S .coinCount output)) (10*(1+input.length)^2+1) := by
  obtain ⟨output,hlen,hvalue,he⟩ := sampling_counter_positive .coinCount v S input hb ht hp
  have htst := sampler_coin_test_positive (putCounter v (true,none))
    (Function.update S .coinCount output) rfl
  exact ⟨output,hlen,hvalue,he.trans htst⟩

theorem sampler_next_active (v : Local) (S : Store) (input : Bits)
    (hb : S .coinCount=input) (ht : S .counterTemporary=[])
    (hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=0) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement .coinCount .borrow) v S)
      (sourceConfig .activeCoin (putIO (putCounter v (false,none)) none)
        (Function.update S .coinCount [])) (20*(1+input.length)^2) := by
  have h₁ := sampling_counter_zero .coinCount v S input hb ht hz
  let T := Function.update S .coinCount (List.replicate input.length true)
  have h₂ := sampler_coin_test_zero (putCounter v (false,none)) T rfl
  have h₃ := setup_drain .coinCount (putCounter v (false,none)) T
    (List.replicate input.length true) (by simp [T,drainBank])
  have h₃' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.drain .coinCount 0) (putCounter v (false,none)) T)
      (sourceConfig .activeCoin (putIO (putCounter v (false,none)) none)
        (Function.update S .coinCount [])) (input.length^2+3*input.length+3) := by
    simpa only [drainBank,afterDrain,T,Function.update_idem,List.length_replicate] using h₃
  have he := (h₁.trans h₂).trans h₃'
  apply he.mono
  nlinarith only [Nat.zero_le input.length,Nat.zero_le (input.length^2)]

def samplerConfig {n : ℕ} (l : Label) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) :
    HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n :=
  ⟨NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
    (sourceConfig l v S),X,.running⟩

def samplerCoinReceipt {n : ℕ} (next : Label) (destination : Bank)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) (bit : Bool) :
    HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n :=
  ⟨samplerConfig next v (Function.update S destination (bit::S destination))
      ((1/2 : ℂ) • X),
    {classical := 2*(S destination).length+4,fair := 1},[.coin bit]⟩

theorem sampler_primitive_coin {pc bankCount n : ℕ}
    (P : HybridController.Program pc bankCount) (B : Matrix (Reg n) (Reg n) ℂ)
    (q next : Fin pc) (destination : Fin bankCount) (v : Local)
    (S : Fin bankCount → Bits) (X : Operator (HybridController.Dimension n))
    (hc : P.code q=.coin destination next) :
    HybridController.step P B ⟨⟨some q,v,S⟩,X,.running⟩=
      [false,true].map (fun bit =>
        (⟨⟨⟨some next,v,Function.update S destination (bit::S destination)⟩,
          ((1/2 : ℂ) • X),.running⟩,
          {classical := 2*(S destination).length+4,fair := 1},[.coin bit]⟩ :
          HybridController.Execution pc bankCount n)) := by
  simp [HybridController.step,hc,HybridController.advance,HybridController.single,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
  omega

/-- One true native fair-bit request, including the real push sweep on its
destination. Both branches are retained even if their operator is zero. -/
theorem sampler_actual_coin {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (l next : Label) (destination : Bank) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n))
    (hc : code l=.coin destination next) :
    HybridController.step lowered B (samplerConfig l v S X)=
      [false,true].map (samplerCoinReceipt next destination v S X) := by
  have hc' : lowered.code (Fintype.equivFin Label l)=
      .coin (Fintype.equivFin Bank destination) (Fintype.equivFin Label next) := by
    simp only [lowered,program,NativeControllerAssembly.Program.lower,
      Equiv.symm_apply_apply,hc,NativeControllerAssembly.mapInstruction,
      NativeControllerAssembly.lowerInstruction]
  have he := sampler_primitive_coin lowered B (Fintype.equivFin Label l)
    (Fintype.equivFin Label next) (Fintype.equivFin Bank destination) v
    (NativeControllerAssembly.reindexStore (Fintype.equivFin Bank) S) X hc'
  change _=[false,true].map (fun bit => samplerCoinReceipt next destination v S X bit)
  simpa only [samplerCoinReceipt,samplerConfig,NativeControllerAssembly.mapConfig,
    sourceConfig,Option.map_some,NativeControllerAssembly.reindexStore_update,
    NativeControllerAssembly.reindexStore,Equiv.symm_apply_apply] using he

theorem sampler_sample_coin {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.step lowered B (samplerConfig .sampleCoin v S X)=
      [false,true].map
        (samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse v S X) :=
  sampler_actual_coin B .sampleCoin (.decrement .coinCount .borrow) .sampleReverse v S X rfl

theorem sampler_active_coin {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.step lowered B (samplerConfig .activeCoin v S X)=
      [false,true].map (samplerCoinReceipt .activeRead .active v S X) :=
  sampler_actual_coin B .activeCoin .activeRead .active v S X rfl

theorem sampler_active_select (v : Local) (S : Store) (bit : Bool)
    (hb : S .active=[bit]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .activeRead v S)
      (sourceConfig (if bit then .transfer .sample 0 else .drain .inactiveSample 0)
        (putIO v (some bit)) (Function.update S .active [])) 4 := by
  refine ⟨1,?_,?_⟩
  · cases bit <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,putIO,hb]
  · cases bit <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,putIO,hb]

def samplerRound (bits : Bits) (active : Bool) : ℕ :=
  if active then Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits else 0

def samplerSelectedStore (S : Store) (bits : Bits) (active : Bool) : Store
  | .active | .sampleReverse => []
  | .rounds => (samplerRound bits active).bits
  | .roundsReverse => (samplerRound bits active).bits.reverse
  | b => S b

/-- After the actual active coin, both real branches construct the canonical
rounds word and its reverse before the fixed pack entry. An inactive sample is
really drained; an active padded sample is really normalized and recopied. -/
theorem sampler_select_and_encode (v : Local) (S : Store) (bits : Bits) (active : Bool)
    (ha : S .active=[active]) (hs : S .sampleReverse=bits.reverse)
    (hr : S .rounds=[]) (hrr : S .roundsReverse=[])
    (ht : S .trim=[]) (hc : S .copyRestore=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .activeRead v S)
      (sourceConfig (afterEmit .roundsReverse) (putIO v none)
        (samplerSelectedStore S bits active)) (300*(1+bits.length)^2) := by
  have h₁ := sampler_active_select v S active ha
  cases active with
  | false =>
    let S₁ := Function.update S .active []
    have h₂ := setup_drain .inactiveSample (putIO v (some false)) S₁ bits.reverse
      (by simp [S₁,drainBank,hs])
    let S₂ := Function.update S₁ .sampleReverse []
    have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (.drain .inactiveSample 0) (putIO v (some false)) S₁)
        (sourceConfig (.emit .roundsReverse .emit) (putIO v none) S₂)
        (bits.length^2+3*bits.length+3) := by
      simpa only [drainBank,afterDrain,setup_put_put_io,List.length_reverse] using h₂
    have h₃ := setup_emit_exact .roundsReverse (putIO v none) S₂ [] []
      (by intro k; fin_cases k <;> simp [S₂,S₁,emitBanks,hr,hrr,hc])
    have hf : Function.update S₂ .roundsReverse []=samplerSelectedStore S bits false := by
      funext b
      cases b <;> simp [S₂,S₁,samplerSelectedStore,samplerRound,hr]
    have h₃' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (.emit .roundsReverse .emit) (putIO v none) S₂)
        (sourceConfig (afterEmit .roundsReverse) (putIO v none)
          (samplerSelectedStore S bits false)) 7 := by
      change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (.emit .roundsReverse .emit) (putIO v none) S₂)
        (sourceConfig (afterEmit .roundsReverse) (putIO (putIO v none) none)
          (Function.update S₂ .roundsReverse [])) 7 at h₃
      simpa only [hf,setup_put_put_io] using h₃
    apply ((h₁.trans h₂').trans h₃').mono
    nlinarith only [Nat.zero_le bits.length,Nat.zero_le (bits.length^2)]
  | true =>
    let S₁ := Function.update S .active []
    have h₂ := setup_transfer .sample (putIO v (some true)) S₁ bits.reverse []
      (by simp [S₁,transferBanks,pair,hs]) (by simp [S₁,transferBanks,pair,hr])
    let S₂ := writePair S₁ .sampleReverse .rounds [] bits
    have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (.transfer .sample 0) (putIO v (some true)) S₁)
        (sourceConfig (.normalizeReverse .rounds 0) (putIO v none) S₂)
        (bits.length*(2*bits.length+5)+3) := by
      simpa [transferBanks,pair,afterTransfer,setup_put_put_io,S₂,
        List.length_reverse] using h₂
    have h₃ := sampling_normalize .rounds (putIO v none) S₂ bits
      (by simp [S₂,writePair,normalizeBank])
      (by simp [S₂,S₁,writePair,ht])
    let S₃ := Function.update S₂ .rounds (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits
    have h₃' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (.normalizeReverse .rounds 0) (putIO v none) S₂)
        (sourceConfig (.emit .roundsReverse .emit) (putIO v none) S₃)
        (100*(1+bits.length)^2) := by
      simpa only [normalizeBank,afterNormalize,setup_put_put_io] using h₃
    have h₄ := setup_emit_exact .roundsReverse (putIO v none) S₃
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits []
      (by intro k; fin_cases k <;> simp [S₃,S₂,S₁,writePair,emitBanks,hrr,hc])
    have hf : Function.update S₃ .roundsReverse
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse=
        samplerSelectedStore S bits true := by
      funext b
      cases b <;> simp [S₃,S₂,S₁,writePair,samplerSelectedStore,samplerRound]
    have h₄' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (.emit .roundsReverse .emit) (putIO v none) S₃)
        (sourceConfig (afterEmit .roundsReverse) (putIO v none)
          (samplerSelectedStore S bits true))
        ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length*
          (5*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length+12)+7) := by
      change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (.emit .roundsReverse .emit) (putIO v none) S₃)
        (sourceConfig (afterEmit .roundsReverse) (putIO (putIO v none) none)
          (Function.update S₃ .roundsReverse
            ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse++[])))
        ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length*
          (5*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length+2*([] : Bits).length+12)+7) at h₄
      simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.add_zero] at h₄
      rw [hf] at h₄
      simpa only [setup_put_put_io] using h₄
    apply (((h₁.trans h₂').trans h₃').trans h₄').mono
    have hlen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.canonical_length bits
    have hmul := Nat.mul_le_mul hlen (show
      5*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length+12≤5*bits.length+12 by omega)
    nlinarith only [hmul,Nat.zero_le bits.length,Nat.zero_le (bits.length^2)]

theorem sampler_ticks_le_clock (ticks : ℕ) (first last : SourceConfig)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks first=some last) :
    ticks≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks first := by
  induction ticks generalizing first with
  | zero => exact Nat.zero_le _
  | succ ticks ih =>
    rcases first with ⟨label,v,S⟩
    cases label with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr
    | some q =>
      let next := TM2.stepAux (setupSource q) v S
      have hs : TM2.step setupSource ⟨some q,v,S⟩=some next := rfl
      have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks next=some last := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
      have hc := ih next hn
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
      dsimp only
      omega

noncomputable def samplerActiveHit {n : ℕ}
    (c : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n) : Bool :=
  decide (c.classical.l=some (Fintype.equivFin Label Label.activeCoin))

theorem sampler_active_cut_shadow {n : ℕ} (X : Operator (HybridController.Dimension n))
    (d : HybridController.TapeConfig (Fintype.card Label) (Fintype.card Bank))
    (hd : samplerActiveHit ⟨d,X,.running⟩=true) :
    ∃ q,d.l=some q ∧ HybridController.classicalCode lowered q=.halt := by
  have he : d.l=some (Fintype.equivFin Label Label.activeCoin) := of_decide_eq_true hd
  refine ⟨Fintype.equivFin Label Label.activeCoin,he,?_⟩
  simp only [HybridController.classicalCode,lowered,program,
    NativeControllerAssembly.Program.lower,Equiv.symm_apply_apply,code,
    NativeControllerAssembly.mapInstruction,NativeControllerAssembly.lowerInstruction]

theorem sampler_lower_source_run (ticks : ℕ) (first last : SourceConfig)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks first=some last) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (HybridController.classicalCode lowered) ticks
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label) first)=
      some (NativeControllerAssembly.mapConfig
        (Fintype.equivFin Bank) (Fintype.equivFin Label) last) := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (HybridController.classicalCode program.lower) ticks _=_
  rw [NativeControllerAssembly.lower_classical_code,NativeControllerAssembly.map_run]
  rw [setup_projection]
  change (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks first).map
    (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label))=_
  rw [hr]
  rfl

theorem sampler_lower_source_clock (ticks : ℕ) (first : SourceConfig) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (HybridController.classicalCode lowered) ticks
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label) first)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks first := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (HybridController.classicalCode program.lower) ticks _=_
  rw [NativeControllerAssembly.lower_classical_code,NativeControllerAssembly.map_clock]
  rw [setup_projection]

/-- A true source segment is advanced inside the first-active-coin tree.
Earlier visits to activeCoin are impossible because its source projection is
a real halt; no earlier-hit certificate is supplied by the original caller. -/
theorem sampler_classical_advance {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (ticks extra : ℕ) (l next : Label) (v w : Local) (S T : Store)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (sourceConfig l v S)=
      some (sourceConfig next w T)) :
    HybridController.Frontier.run lowered B samplerActiveHit (ticks+extra)
      (samplerConfig l v S X)=
      (HybridController.Frontier.run lowered B samplerActiveHit extra
        (samplerConfig next w T X)).map
        (HybridController.FrontierCalls.prepend ticks
          (HybridController.classicalReceipt
            (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
              (sourceConfig next w T)) X ticks
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig l v S)))) := by
  have hr' := sampler_lower_source_run ticks _ _ hr
  have hl : (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank)
      (Fintype.equivFin Label) (sourceConfig next w T)).l≠none := by
    simp only [NativeControllerAssembly.mapConfig,sourceConfig,Option.map_some,ne_eq,
      reduceCtorEq,not_false_eq_true]
  have hno := HybridController.FrontierCalls.noHit_of_shadow_halt lowered
    samplerActiveHit ticks _ _ X hr' hl (sampler_active_cut_shadow X)
  have he := HybridController.FrontierCalls.classical_prefix lowered B samplerActiveHit
    ticks extra _ _ X hr' hl hno
  simpa only [samplerConfig,sampler_lower_source_clock] using he

theorem sampler_zero_frontier {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (input : Bits)
    (hb : S .coinCount=input) (ht : S .counterTemporary=[])
    (hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=0)
    (X : Operator (HybridController.Dimension n)) :
    ∃ ticks,ticks≤20*(1+input.length)^2 ∧
      ∀ extra : ℕ,
      HybridController.Frontier.run lowered B samplerActiveHit (ticks+extra)
        (samplerConfig (.decrement .coinCount .borrow) v S X)=
        [⟨ticks,HybridController.classicalReceipt
          (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
            (sourceConfig .activeCoin (putIO (putCounter v (false,none)) none)
              (Function.update S .coinCount []))) X ticks
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
            (sourceConfig (.decrement .coinCount .borrow) v S))⟩] := by
  obtain ⟨ticks,hr,hclock⟩ := sampler_next_active v S input hb ht hz
  refine ⟨ticks,(sampler_ticks_le_clock ticks _ _ hr).trans hclock,?_⟩
  intro extra
  rw [sampler_classical_advance B ticks extra _ _ _ _ _ _ X hr]
  have hhit : samplerActiveHit
      (samplerConfig .activeCoin (putIO (putCounter v (false,none)) none)
        (Function.update S .coinCount []) X)=true := by
    simp [samplerActiveHit,samplerConfig,NativeControllerAssembly.mapConfig,sourceConfig]
  rw [HybridController.Frontier.run_of_hit lowered B samplerActiveHit extra _ hhit]
  simp only [List.map_cons,List.map_nil,HybridController.FrontierCalls.prepend,Nat.add_zero]
  let receipt := HybridController.classicalReceipt
    (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
      (sourceConfig .activeCoin (putIO (putCounter v (false,none)) none)
        (Function.update S .coinCount []))) X ticks
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
      (sourceConfig (.decrement .coinCount .borrow) v S))
  change [(⟨ticks,HybridController.Frontier.appendReceipt receipt
    (HybridController.Frontier.emptyReceipt receipt.last)⟩ :
      HybridController.Frontier.Leaf (Fintype.card Label) (Fintype.card Bank) n)]=
    [⟨ticks,receipt⟩]
  rw [HybridController.Frontier.appendReceipt_empty_right]

theorem sampler_positive_frontier {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (input : Bits)
    (hb : S .coinCount=input) (ht : S .counterTemporary=[])
    (hp : 0<Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input)
    (X : Operator (HybridController.Dimension n)) :
    ∃ output : Bits,output.length=input.length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue output+1=
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input ∧
      ∃ ticks,ticks≤10*(1+input.length)^2+1 ∧ ∀ extra : ℕ,
      HybridController.Frontier.run lowered B samplerActiveHit (ticks+extra)
        (samplerConfig (.decrement .coinCount .borrow) v S X)=
        (HybridController.Frontier.run lowered B samplerActiveHit extra
          (samplerConfig .sampleCoin (putCounter v (true,none))
            (Function.update S .coinCount output) X)).map
          (HybridController.FrontierCalls.prepend ticks
            (HybridController.classicalReceipt
              (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
                (sourceConfig .sampleCoin (putCounter v (true,none))
                  (Function.update S .coinCount output))) X ticks
              (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
                (sourceConfig (.decrement .coinCount .borrow) v S)))) := by
  obtain ⟨output,hlen,hvalue,ticks,hr,hclock⟩ := sampler_next_sample v S input hb ht hp
  refine ⟨output,hlen,hvalue,ticks,(sampler_ticks_le_clock ticks _ _ hr).trans hclock,?_⟩
  intro extra
  exact sampler_classical_advance B ticks extra _ _ _ _ _ _ X hr

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
