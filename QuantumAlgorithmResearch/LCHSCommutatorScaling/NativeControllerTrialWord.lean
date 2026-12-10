import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerWordPipeline
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerDispatch
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerNotes
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Internal, same-trial assembly from the actual sampler pack state through
the paid native producer/parser and chronological dispatcher. Store invariants
are proof observations discharged by preceding controller segments; they are
not additional premises of the original-input G110 contract. No word, Plan,
run or successful output is supplied by a caller. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialWord
open Matrix Turing

open scoped Classical BigOperators

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

structure Metadata (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (S : Store) : Prop where
  originals : ∀ i,S (.original i)=(originalFields A Ω T E Z n p q i₀ i).reverse
  dimension : S .dimension=n.bits

/-- These exact empty ports are established by prior cleanup and retained by
reset/mask/sampling. In particular no operand is required to be empty here. -/
structure WorkFresh (S : Store) : Prop where
  pack : ∀ s,S (.packWork s)=[]
  packed : S .packed=[]
  native : ∀ b,S (.native b)=[]
  chronology : ∀ b,S (.chronology b)=[]
  restore : S .copyRestore=[]
  raw : S .rawSnapshot=[]
  chronological : S .chronologicalSnapshot=[]
  dispatch : ∀ b,S (.dispatch b)=[]

/-- Exactly the store component of samplingSelectorLast, not a rewritten or
newly initialized runtime state. The round is chosen by the actual selector. -/
def sampledStore (S : Store) (bits : Bits) (active : Bool) : Store :=
  samplerSelectedStore (samplingAfterCoinStore S bits active) bits active

def packLocal (v : Local) : Local := putIO (putCounter v (false,none)) none

def sampledQuantum (n : ℕ) (X : Operator (HybridController.Dimension n)) (bits : Bits) :
    Operator (HybridController.Dimension n) :=
  (1/2 : ℂ) • (((1/2 : ℂ)^bits.length) • X)

theorem sampling_pack_actual {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool) :
    samplingPackConfig v S X bits active=
      samplerConfig (.pack 5 (.copy false .emit)) (packLocal v)
        (sampledStore S bits active) (sampledQuantum n X bits) := rfl

theorem sampled_metadata (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (S : Store) (bits : Bits) (active : Bool)
    (h : Metadata A Ω T E Z n p q i₀ S) :
    Metadata A Ω T E Z n p q i₀ (sampledStore S bits active) := by
  constructor
  · intro i
    simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.originals i
  · simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.dimension

theorem sampled_fresh (S : Store) (bits : Bits) (active : Bool) (h : WorkFresh S) :
    WorkFresh (sampledStore S bits active) := by
  constructor
  · intro s
    simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.pack s
  · simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.packed
  · intro b
    simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.native b
  · intro b
    simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.chronology b
  · simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.restore
  · simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.raw
  · simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.chronological
  · intro b
    simpa [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]
      using h.dispatch b

theorem sampled_rounds (S : Store) (bits : Bits) (active : Bool) :
    sampledStore S bits active .rounds=(samplerRound bits active).bits ∧
    sampledStore S bits active .roundsReverse=(samplerRound bits active).bits.reverse := ⟨rfl,rfl⟩

/-- A protected bank is kept exactly, with no factor depending on its size in
the callee clock. Its size will be bounded separately in total storedBits. -/
theorem word_post_external (S : Store) (raw chronological : Bits) (bank : Bank)
    (hn : ∀ b,Bank.native b≠bank) (hp : ∀ b,parserCode b≠bank)
    (hr : bank≠.rawSnapshot) (hc : bank≠.chronologicalSnapshot) :
    WordPipeline.wordPost S raw chronological bank=S bank := by
  rw [WordPipeline.wordPost,Function.update_of_ne hc,
    WordPipeline.parser_post_outside _ _ bank hp,Function.update_of_ne hr]
  cases bank <;> first | rfl | exact False.elim (hn _ rfl)

theorem word_post_dimension (S : Store) (raw chronological : Bits) :
    WordPipeline.wordPost S raw chronological .dimension=S .dimension := by
  apply word_post_external
  · intro b; simp
  · intro b; cases b <;> simp [parserCode]
  · decide
  · decide

theorem word_post_operand (S : Store) (raw chronological : Bits) (i : Fin 5) :
    WordPipeline.wordPost S raw chronological (.operand i)=S (.operand i) := by
  apply word_post_external
  · intro b; simp
  · intro b; cases b <;> simp [parserCode]
  · simp
  · simp

theorem word_post_dispatch (S : Store) (raw chronological : Bits) (b : NativeDispatch.Bank) :
    WordPipeline.wordPost S raw chronological (.dispatch b)=S (.dispatch b) := by
  apply word_post_external
  · intro k; simp
  · intro k; cases k <;> simp [parserCode]
  · simp
  · simp

theorem chronological_bytes (n : ℕ) (ops : List NativeWord.Opcode) :
    NativeChronology.Parser.chronologicalBytes n ops=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n++
        (NativeWord.encodeBlock ops.reverse++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0) := by
  simp only [NativeChronology.Parser.chronologicalBytes,NativeWord.encode,NativeWord.header,
    List.append_assoc]

/-- The actual G107/parser output and preserved public header fill the fixed
dispatcher input shape. All dirty operands are accepted and paid for later. -/
theorem word_post_selected (S : Store) (raw : Bits) (n : ℕ) (ops : List NativeWord.Opcode)
    (hd : S .dimension=n.bits) (hf : ∀ b,S (.dispatch b)=[]) :
    let output := NativeChronology.Parser.chronologicalBytes n ops
    let post := WordPipeline.wordPost S raw output
    ∀ k : NativeDispatch.Bank,post (dispatchCode k)=
      NativeDispatch.bodyStore
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n++
          (NativeWord.encodeBlock ops.reverse++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0)).reverse
        n.bits [] [] [] (fun i => post (.operand i)) k := by
  dsimp only
  intro k
  cases k with
  | input =>
    have h := (WordPipeline.word_post_snapshots S raw
      (NativeChronology.Parser.chronologicalBytes n ops)).2.2
    simpa only [dispatchCode,NativeDispatch.bodyStore,chronological_bytes] using h
  | dimension => exact (word_post_dimension S raw _).trans hd
  | operand i => rfl
  | reader | headerValue | tagValue | markers | payload | temporary | discard
      | copyRestore | compareReverse | compareNormal =>
    exact (word_post_dispatch S raw _ _).trans (hf _)

theorem decoded_steps (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    NativeInitialized.emittedSteps A Ω T E Z n p q i₀ rounds=
      ((NativeWord.expectedOps A Ω T E Z n p q i₀ rounds).reverse).map
        (NativeWord.denoteOpcode n) := by
  simp only [NativeInitialized.emittedSteps,NativeInitialized.steps,
    NativeInitialized.chronologicalRecords,NativeInitialized.decodedRecords,
    NativeInitialized.emittedBytes,NativeWord.expectedOutput,NativeWord.decode_encode,if_true]

/-- The original numeric guards are used only by the actual original-input
native call. The round and all six framed parameters come from the same
sampled store; no frame, target word or accepting run is an external premise. -/
theorem sampled_to_ready :
    ∃ nativeC parserC : ℕ,0<nativeC ∧ 0<parserC ∧
    ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value ≤ 1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store)
      (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool),
    Metadata A Ω T E Z n p q i₀ S → WorkFresh S →
    let rounds := samplerRound bits active
    let pack := sampledStore S bits active
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
    let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ rounds
    let output := NativeChronology.Parser.chronologicalBytes n ops
    let post := WordPipeline.wordPost pack raw output
    let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ rounds
    let cost := WordPipeline.wordCost nativeC parserC
      (WordPipeline.originalParameters A Ω T E Z n p q i₀ rounds) H raw output
    ∃ (ticks : ℕ) (u : Local),
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks
        (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack)=
          some (sourceConfig .wordReady u post) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
        (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack) ≤ cost ∧
      ticks ≤ cost ∧
      HybridController.run lowered B ticks (samplingPackConfig v S X bits active)=
        [HybridController.classicalReceipt (lowerSourceConfig .wordReady u post)
          (sampledQuantum n X bits) ticks
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
            (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack))] ∧
      (∀ k : NativeDispatch.Bank,post (dispatchCode k)=
        NativeDispatch.bodyStore
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n++
            (NativeWord.encodeBlock ops.reverse++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0)).reverse
          n.bits [] [] [] (fun i => post (.operand i)) k) ∧
      post .rawSnapshot=raw ∧ post .chronologicalSnapshot=output ∧
      post (.chronology .output)=output.reverse ∧
      (∀ i,post (.operand i)=S (.operand i)) := by
  obtain ⟨nativeC,parserC,hn,hp,hWord⟩ := WordPipeline.original_word_to_ready
  refine ⟨nativeC,parserC,hn,hp,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B v S X bits active hMetadata hFresh
  dsimp only
  let rounds := samplerRound bits active
  let P := sampledStore S bits active
  let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
  let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ rounds
  let output := NativeChronology.Parser.chronologicalBytes n ops
  let post := WordPipeline.wordPost P raw output
  have hM := sampled_metadata A Ω T E Z n p q i₀ S bits active hMetadata
  have hF := sampled_fresh S bits active hFresh
  obtain ⟨u,ticks,hSource,hClock⟩ := hWord A Ω T E Z ha haw he he1 hz hz1
    n p q i₀ rounds (packLocal v) P hM.originals
    (sampled_rounds S bits active).1 (sampled_rounds S bits active).2
    hF.pack hF.packed hF.native hF.chronology hF.restore hF.raw hF.chronological
  have hTicks := (sampler_ticks_le_clock ticks _ _ hSource).trans hClock
  have hRun := sampler_classical_exact B ticks (.pack 5 (.copy false .emit)) .wordReady
    (packLocal v) u P post (sampledQuantum n X bits) hSource
  rw [←sampling_pack_actual v S X bits active] at hRun
  refine ⟨ticks,u,hSource,hClock,hTicks,hRun,
    word_post_selected P raw n ops hM.dimension hF.dispatch,?_,?_,?_,?_⟩
  · exact (WordPipeline.word_post_snapshots P raw output).1
  · exact (WordPipeline.word_post_snapshots P raw output).2.1
  · exact (WordPipeline.word_post_snapshots P raw output).2.2
  · intro i
    rw [word_post_operand]
    simp [sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]

theorem dispatch_actual_is_sampler (n : ℕ) (l : Label) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) :
    dispatchActualConfiguration n l v S X=samplerConfig l v S X := rfl

private theorem dispatch_clock_bound (c d : ℕ) (h : c ≤ d+1) : 1+c ≤ d+2 := by omega

/-- The real wordReady note reads its snapshot from post, then the actual
dispatcher consumes post on the very same path. All source fees are retained,
including one note and the dispatcher's final done-to-label0 jump. -/
theorem ready_to_readout (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (S : Store) (raw : Bits) (ops : List NativeWord.Opcode) (v : Local)
    (X : Operator (HybridController.Dimension n))
    (hd : S .dimension=n.bits) (hf : ∀ b,S (.dispatch b)=[]) :
    let output := NativeChronology.Parser.chronologicalBytes n ops
    let post := WordPipeline.wordPost S raw output
    let W := 1+output.length+NativeDispatch.portsTicks (fun i => post (.operand i))
    ∃ (ticks : ℕ) (u : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      0<ticks ∧ ticks ≤ 64*W ∧
      charge.public=NativeDispatch.wordPublicCharge ops.reverse ∧
      HybridController.requestRecords events=ops.reverse ∧
      HybridController.run lowered B (ticks+2) (samplerConfig .wordReady v post X)=
        [⟨samplerConfig .label0 u (dispatchClearedStore post)
          (NativeInitialized.cpFold n B (ops.reverse.map (NativeWord.denoteOpcode n)) X),
          ({classical := 1} : HybridController.Charge).add charge,
          [.note .wordReady (controllerSnapshot post)]++events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore output.reverse n.bits [] [] []
          (fun i => post (.operand i))⟩=
        some ⟨some .done,u,NativeDispatch.bodyStore output.reverse n.bits [] [] [] (fun _ => [])⟩ ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore output.reverse n.bits [] [] []
          (fun i => post (.operand i))⟩+1 ∧
      1+charge.classical ≤ NativeDispatch.dispatchResourceCoefficient
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeDispatch.paidProgram)*W^2+2 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore output.reverse n.bits [] [] []
          (fun i => post (.operand i))⟩ ≤
        (1+64*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)*W ∧
      (NativeWord.Legal n ops → HybridController.legalEvents n events) ∧
      (∀ bank,(∀ i,bank≠.operand i) → dispatchClearedStore post bank=post bank) ∧
      HybridController.storedBits
        (samplerConfig .label0 u (dispatchClearedStore post)
          (NativeInitialized.cpFold n B (ops.reverse.map (NativeWord.denoteOpcode n)) X)).classical ≤
        HybridController.storedBits (samplerConfig .wordReady v post X).classical := by
  dsimp only
  let output := NativeChronology.Parser.chronologicalBytes n ops
  let post := WordPipeline.wordPost S raw output
  obtain ⟨ticks,u,charge,events,ht,hTicks,hPublic,hTrace,hRun,hPaid,hClock,
    hCost,hHeight,hLegal,hOutside,hStored⟩ :=
    dispatch_from_actual_store n B post ops.reverse v X (word_post_selected S raw n ops hd hf)
  have hRun' : HybridController.run lowered B (ticks+1)
      (samplerConfig (.dispatch (.boot .emit)) v post X)=
      [⟨samplerConfig .label0 u (dispatchClearedStore post)
        (NativeInitialized.cpFold n B (ops.reverse.map (NativeWord.denoteOpcode n)) X),
        charge,events⟩] := by
    simpa only [dispatch_actual_is_sampler,NativeDispatch.wordAction_eq_cpFold] using hRun
  refine ⟨ticks,u,charge,events,ht,?_,hPublic,hTrace,?_,?_,?_,?_,?_,?_,hOutside,?_⟩
  · simpa only [post,output,chronological_bytes] using hTicks
  · rw [show ticks+2=1+(ticks+1) by omega,HybridController.run_add,word_ready_note]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B (ticks+1)
      (samplerConfig (.dispatch (.boot .emit)) v post X)).map _=_
    rw [hRun']
    rfl
  · simpa only [post,output,chronological_bytes] using hPaid
  · simpa only [post,output,chronological_bytes] using hClock
  · simpa only [post,output,chronological_bytes] using dispatch_clock_bound _ _ hCost
  · simpa only [post,output,chronological_bytes] using hHeight
  · intro hOps
    apply hLegal
    intro op hop
    exact hOps op (List.mem_reverse.mp hop)
  · simpa only [post,output,dispatch_actual_is_sampler,NativeDispatch.wordAction_eq_cpFold,
      HybridController.storedBits,samplerConfig,NativeControllerAssembly.mapConfig,sourceConfig] using hStored

/-- A height estimate alone uses the fixed-program growth theorem. The paid
source clock itself is retained exactly and is NEVER squared in this bridge. -/
theorem paid_source_height (ticks : ℕ) (first last : SourceConfig)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks first=some last) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight setupSource ticks first ≤
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes setupSource*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks first := by
  have hh := NativeWordMachine.fixed_program_height_le setupSource ticks first
  have ht := sampler_ticks_le_clock ticks first last hr
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

private theorem add_clock_bounds (a b c d : ℕ) (ha : a ≤ b) (hc : 1+c ≤ d+2) :
    a+1+c ≤ b+d+2 := by omega

/-- Same-path assembly of actual pack, original-input G107, paid record
reversal, the real checkpoint note and ordinary-direction dispatch. All
original numeric guards and all callee input shapes are discharged internally.

The entry is the ACTUAL samplingPackConfig. Its unnormalized fair factor is
retained on every operator, including zero. The selected path's own duration
can be subtracted from later fuel without pretending label0 is a halt. -/
theorem sampled_word_execution :
    ∃ nativeC parserC : ℕ,0<nativeC ∧ 0<parserC ∧
    ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value ≤ 1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store)
      (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool),
    Metadata A Ω T E Z n p q i₀ S → WorkFresh S →
    let rounds := samplerRound bits active
    let pack := sampledStore S bits active
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
    let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ rounds
    let output := NativeChronology.Parser.chronologicalBytes n ops
    let post := WordPipeline.wordPost pack raw output
    let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ rounds
    let wordCost := WordPipeline.wordCost nativeC parserC
      (WordPipeline.originalParameters A Ω T E Z n p q i₀ rounds) H raw output
    let W := 1+output.length+NativeDispatch.portsTicks (fun i => post (.operand i))
    ∃ (prefixTicks dispatchTicks : ℕ) (readyLocal finalLocal : Local)
      (charge : HybridController.Charge) (events : List HybridController.Event),
      prefixTicks ≤ wordCost ∧ 0<dispatchTicks ∧ dispatchTicks ≤ 64*W ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource prefixTicks
        (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack)=
          some (sourceConfig .wordReady readyLocal post) ∧
      charge.public=NativeDispatch.wordPublicCharge ops.reverse ∧
      HybridController.requestRecords events=ops.reverse ∧
      HybridController.run lowered B (prefixTicks+(dispatchTicks+2))
        (samplingPackConfig v S X bits active)=
        [⟨samplerConfig .label0 finalLocal (dispatchClearedStore post)
          (NativeInitialized.cpFold n B
            (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ rounds)
            (sampledQuantum n X bits)),
          ({classical := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource prefixTicks
            (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack))} :
            HybridController.Charge).add (({classical := 1} : HybridController.Charge).add charge),
          List.replicate prefixTicks .classical++
            ([.note .wordReady (controllerSnapshot post)]++events)⟩] ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram dispatchTicks
        ⟨some (.boot .emit),readyLocal,NativeDispatch.bodyStore output.reverse n.bits [] [] []
          (fun i => post (.operand i))⟩+1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource prefixTicks
        (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack)+1+charge.classical ≤
          wordCost+NativeDispatch.dispatchResourceCoefficient
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeDispatch.paidProgram)*W^2+2 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight setupSource prefixTicks
        (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack) ≤
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight pack+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes setupSource*wordCost ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeDispatch.paidProgram dispatchTicks
        ⟨some (.boot .emit),readyLocal,NativeDispatch.bodyStore output.reverse n.bits [] [] []
          (fun i => post (.operand i))⟩ ≤
          (1+64*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)*W ∧
      HybridController.legalEvents n events ∧
      (∀ bank,(∀ i,bank≠.operand i) → dispatchClearedStore post bank=post bank) ∧
      HybridController.storedBits
        (samplerConfig .label0 finalLocal (dispatchClearedStore post)
          (NativeInitialized.cpFold n B
            (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ rounds)
            (sampledQuantum n X bits))).classical ≤
        HybridController.storedBits (samplerConfig .wordReady readyLocal post
          (sampledQuantum n X bits)).classical := by
  obtain ⟨nativeC,parserC,hn,hp,hReady⟩ := sampled_to_ready
  refine ⟨nativeC,parserC,hn,hp,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B v S X bits active hMetadata hFresh
  dsimp only
  let rounds := samplerRound bits active
  let P := sampledStore S bits active
  let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
  let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ rounds
  let output := NativeChronology.Parser.chronologicalBytes n ops
  let post := WordPipeline.wordPost P raw output
  let Y := sampledQuantum n X bits
  have hM := sampled_metadata A Ω T E Z n p q i₀ S bits active hMetadata
  have hF := sampled_fresh S bits active hFresh
  obtain ⟨prefixTicks,readyLocal,hSource,hClock,hTicks,hPrefix,_,_,_,_,_⟩ :=
    hReady A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B v S X bits active hMetadata hFresh
  obtain ⟨dispatchTicks,finalLocal,charge,events,hd,hdt,hPub,hTrace,hRun,_,hDispatchClock,
    hCost,hHeight,hLegal,hOutside,hStored⟩ :=
    ready_to_readout n B P raw ops readyLocal Y hM.dimension hF.dispatch
  have hGenerated := NativeWord.generated_semantics A Ω T E Z ha haw n p q i₀ rounds
  have hOps : NativeWord.Legal n ops := hGenerated.2.1
  refine ⟨prefixTicks,dispatchTicks,readyLocal,finalLocal,charge,events,
    hTicks,hd,hdt,hSource,hPub,hTrace,?_,hDispatchClock,?_,?_,hHeight,
    hLegal hOps,hOutside,?_⟩
  · rw [HybridController.run_add,hPrefix]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B (dispatchTicks+2)
      (samplerConfig .wordReady readyLocal post Y)).map _=_
    rw [hRun]
    simp only [List.map_cons,List.map_nil]
    rw [decoded_steps]
    rfl
  · exact add_clock_bounds _ _ _ _ hClock hCost
  · have hh := paid_source_height prefixTicks _ _ hSource
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hClock) _)
  · simpa only [decoded_steps] using hStored

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialWord
