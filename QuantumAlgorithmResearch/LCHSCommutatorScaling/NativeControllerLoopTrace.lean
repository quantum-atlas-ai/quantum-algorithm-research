import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialForestTrace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialForestDataFlow
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTraceViews
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerLoopContinuation
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReceiptTermination
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetupTransport
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.QAOAScaling23.BudgetPrefix.Executor
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.QAOAScaling23.BudgetPrefix
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Event dataflow and legality of the actual capped controller. This layer
does not infer trace properties from quantum-output equalities. The original
retry cap is fixed; the induction will vary only the actual remaining tape.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopTrace
open Turing Matrix

open scoped Classical BigOperators

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n
abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

def forestLeaves {n : ℕ} (w : ℕ)
    (paths : Bits → Bits → Bool → FineLabel.Outcome → Leaf n) : List (Leaf n) :=
  (SamplerTree.histories (localPhysicalQubits n)).flatMap fun resetBits =>
    (SamplerTree.histories w).flatMap fun bits => [false,true].flatMap fun active =>
      TrialCompletion.outcomes.map fun z => paths resetBits bits active z

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

def SnapshotGood (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n)
    (pair : HybridController.Snapshot × List NativeWord.Opcode) : Prop :=
  let schedule := (computedRawSchedule A Ω T E Z).value
  let s := pair.1
  let r := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue s.rounds
  s.rounds=r.bits ∧ r<2^schedule.windowBits ∧
  s.window=schedule.windowBits.bits ∧ s.retries=schedule.retryFuel.bits ∧
  s.rawWord=NativeWord.expectedOutput A Ω T E Z n p q i₀ r ∧
  pair.2=NativeInitialized.chronologicalRecords n s.rawWord ∧
  s.chronologicalWord=NativeWord.encode n pair.2

/-- A loop suffix has no setup note. One real trialBegin is paired with each
actual emitted word, and its two measured labels are still in the event list.
The final bound also applies to zero-operator paths. -/
structure SuffixFlow (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit : ℕ)
    (events : List HybridController.Event) : Prop where
  setup_empty : HybridController.setupSnapshots events=[]
  paired : (HybridController.wordSegments events).length=HybridController.attempts events
  readouts : ∀ bs ∈ HybridController.actualReadouts events,∃ a b,
    bs=[((FineLabel.labelWire n 0).val.bits,a),((FineLabel.labelWire n 1).val.bits,b)]
  words : ∀ pair ∈ HybridController.wordSegments events,SnapshotGood A Ω T E Z n p q i₀ pair
  legal : HybridController.legalEvents n events
  attempts_le : HybridController.attempts events ≤ limit

theorem suffix_empty (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit : ℕ) :
    SuffixFlow A Ω T E Z n p q i₀ limit [] := by
  constructor
  · rfl
  · rfl
  · intro bs h
    exact False.elim (List.not_mem_nil h)
  · intro pair h
    exact False.elim (List.not_mem_nil h)
  · intro e h
    exact False.elim (List.not_mem_nil h)
  · exact Nat.zero_le limit

theorem prepend_no_notes (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit : ℕ)
    (left right : List HybridController.Event) (hn : NativeDispatch.Trace.NoNotes left)
    (hl : HybridController.legalEvents n left)
    (hr : SuffixFlow A Ω T E Z n p q i₀ limit right) :
    SuffixFlow A Ω T E Z n p q i₀ limit (left++right) := by
  obtain ⟨hw,hRead,_hLabel,hSetup⟩ := HybridController.TraceSegments.skip_no_notes left right hn
  have hAttempts := HybridController.TraceViews.no_notes_attempts_append left right hn
  constructor
  · exact hSetup.trans hr.setup_empty
  · rw [hw,hAttempts]
    exact hr.paired
  · intro bs hbs
    exact hr.readouts bs (hRead ▸ hbs)
  · intro pair hp
    exact hr.words pair (hw ▸ hp)
  · exact InitializationTrace.legal_append n left right hl hr.legal
  · rw [hAttempts]
    exact hr.attempts_le

theorem safe_halt (n : ℕ) (accepted : Bool) : InitializationTrace.Safe n [.halt accepted] := by
  constructor
  · intro mark s
    simp
  · intro e he
    have heq := List.mem_singleton.mp he
    subst e
    trivial

theorem terminal_events (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit ticks : ℕ) (accepted : Bool) :
    SuffixFlow A Ω T E Z n p q i₀ limit
      (List.replicate ticks .classical++[.halt accepted]) := by
  have hs := InitializationTrace.safe_append n _ _
    (InitializationTrace.safe_classical n ticks) (safe_halt n accepted)
  have hempty := suffix_empty A Ω T E Z n p q i₀ limit
  simpa only [List.append_nil] using
    prepend_no_notes A Ω T E Z n p q i₀ limit _ [] hs.1 hs.2 hempty

theorem word_trace_attempts (s finish : HybridController.Snapshot)
    (events : List HybridController.Event) (a b : Bool) (rest : List HybridController.Event)
    (hn : NativeDispatch.Trace.NoNotes events) :
    HybridController.attempts (HybridController.TraceSegments.wordTrace s finish events a b rest)=
      HybridController.attempts rest := by
  change HybridController.attempts (events++
    (HybridController.TraceSegments.readoutTail finish a b++rest))=_
  rw [HybridController.TraceViews.no_notes_attempts_append _ _ hn]
  rfl

theorem word_trace_append (s finish : HybridController.Snapshot)
    (events : List HybridController.Event) (a b : Bool) (rest : List HybridController.Event) :
    HybridController.TraceSegments.wordTrace s finish events a b rest=
      HybridController.TraceSegments.wordTrace s finish events a b []++rest := by
  simp only [HybridController.TraceSegments.wordTrace,List.append_nil,List.cons_append,List.append_assoc]

/-- The initialization contributes one attempt, while the genuine following
word/readout block contributes one word segment and one label pair. Their
separate note roles are essential for the frozen paidDataFlow equality. -/
theorem prepend_trial_block (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit prefixTicks : ℕ) (S : Store)
    (initial events rest : List HybridController.Event) (s finish : HybridController.Snapshot)
    (a b : Bool) (hInit : InitializationTrace.OneBegin n S initial)
    (hn : NativeDispatch.Trace.NoNotes events) (hm : HybridController.measurementEvents events=[])
    (hSnapshot : SnapshotGood A Ω T E Z n p q i₀ (s,HybridController.requestRecords events))
    (hWordLegal : HybridController.legalEvents n
      (HybridController.TraceSegments.wordTrace s finish events a b []))
    (hRest : SuffixFlow A Ω T E Z n p q i₀ limit rest) :
    SuffixFlow A Ω T E Z n p q i₀ (limit+1)
      (initial++(List.replicate prefixTicks .classical++
        HybridController.TraceSegments.wordTrace s finish events a b rest)) := by
  let word := HybridController.TraceSegments.wordTrace s finish events a b rest
  have hBegin := HybridController.TraceViews.one_begin_views n S initial
    (List.replicate prefixTicks .classical++word) hInit
  have hClassical := HybridController.TraceSegments.skip_no_notes
    (List.replicate prefixTicks .classical) word
    (NativeDispatch.Trace.no_notes_classical prefixTicks)
  have hViews := HybridController.TraceSegments.word_block_views s finish events a b rest hn hm
  have hAttempts : HybridController.attempts
      (initial++(List.replicate prefixTicks .classical++word))=
        1+HybridController.attempts rest := by
    rw [hBegin.2.2.2.2,HybridController.TraceViews.no_notes_attempts_append _ _
      (NativeDispatch.Trace.no_notes_classical prefixTicks),word_trace_attempts _ _ _ _ _ _ hn]
  have hWords : HybridController.wordSegments
      (initial++(List.replicate prefixTicks .classical++word))=
      (s,HybridController.requestRecords events)::HybridController.wordSegments rest :=
    hBegin.1.trans (hClassical.1.trans hViews.1)
  have hReadouts : HybridController.actualReadouts
      (initial++(List.replicate prefixTicks .classical++word))=
      [([],a),([true],b)]::HybridController.actualReadouts rest :=
    hBegin.2.1.trans (hClassical.2.1.trans hViews.2.1)
  constructor
  · exact hBegin.2.2.2.1.trans (hClassical.2.2.2.trans (hViews.2.2.2.trans hRest.setup_empty))
  · rw [hWords,hAttempts,List.length_cons,hRest.paired]
    omega
  · intro bs hbs
    rw [hReadouts] at hbs
    rcases List.mem_cons.mp hbs with rfl|hbs
    · refine ⟨a,b,?_⟩
      change [([],a),([true],b)]=[((0 : ℕ).bits,a),((1 : ℕ).bits,b)]
      rw [Nat.zero_bits,Nat.one_bits]
    · exact hRest.readouts bs hbs
  · intro pair hp
    rw [hWords] at hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hSnapshot
    · exact hRest.words pair hp
  · apply InitializationTrace.legal_append n _ _ hInit.1
    apply InitializationTrace.legal_append n _ _ (InitializationTrace.safe_classical n prefixTicks).2
    rw [word_trace_append]
    exact InitializationTrace.legal_append n _ _ hWordLegal hRest.legal
  · rw [hAttempts]
    calc
      1+HybridController.attempts rest ≤ 1+limit := Nat.add_le_add_left hRest.attempts_le 1
      _ = limit+1 := Nat.add_comm 1 limit

theorem word_post_window (S : Store) (raw chronological : Bits) :
    WordPipeline.wordPost S raw chronological .window=S .window := by
  apply TrialWord.word_post_external
  · intro b
    simp
  · intro b
    cases b <;> simp [parserCode]
  · decide
  · decide

theorem word_post_cap (S : Store) (raw chronological : Bits) :
    WordPipeline.wordPost S raw chronological .cap=S .cap := by
  apply TrialWord.word_post_external
  · intro b
    simp
  · intro b
    cases b <;> simp [parserCode]
  · decide
  · decide

theorem word_post_rounds (S : Store) (raw chronological : Bits) :
    WordPipeline.wordPost S raw chronological .rounds=S .rounds := by
  apply TrialWord.word_post_external
  · intro b
    simp
  · intro b
    cases b <;> simp [parserCode]
  · decide
  · decide

/-- The snapshot reads the real short final tapes. Both record order and the
round come from the actual sampler/parser output, with no second reversal. -/
theorem generated_snapshot (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (left : ℕ) (bits : Bits) (active : Bool)
    (hlen : bits.length=NativeInitialized.windowBits A Ω T E Z) :
    let schedule := (computedRawSchedule A Ω T E Z).value
    let r := samplerRound bits active
    let P := TrialForest.packBase (originalFields A Ω T E Z n p q i₀)
      schedule.windowBits schedule.retryFuel left n
    let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
    let chronological := NativeChronology.Parser.chronologicalBytes n ops
    let post := WordPipeline.wordPost (TrialWord.sampledStore P bits active) raw chronological
    SnapshotGood A Ω T E Z n p q i₀ (controllerSnapshot post,ops.reverse) := by
  dsimp only
  let schedule := (computedRawSchedule A Ω T E Z).value
  let r := samplerRound bits active
  let P := TrialForest.packBase (originalFields A Ω T E Z n p q i₀)
    schedule.windowBits schedule.retryFuel left n
  let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
  let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
  let chronological := NativeChronology.Parser.chronologicalBytes n ops
  let input := TrialWord.sampledStore P bits active
  let post := WordPipeline.wordPost input raw chronological
  have hRounds : (controllerSnapshot post).rounds=r.bits := word_post_rounds input raw chronological
  have hWindow : (controllerSnapshot post).window=schedule.windowBits.bits :=
    word_post_window input raw chronological
  have hCap : (controllerSnapshot post).retries=schedule.retryFuel.bits :=
    word_post_cap input raw chronological
  have hSnapshots := WordPipeline.word_post_snapshots input raw chronological
  have hr : r<2^schedule.windowBits := sampling_round_lt schedule.windowBits bits active hlen
  change SnapshotGood A Ω T E Z n p q i₀ (controllerSnapshot post,ops.reverse)
  dsimp only [SnapshotGood]
  rw [hRounds,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]
  refine ⟨rfl,hr,hWindow,hCap,hSnapshots.1,?_,hSnapshots.2.1⟩
  change ops.reverse=NativeInitialized.chronologicalRecords n
    (WordPipeline.wordPost input raw chronological .rawSnapshot)
  rw [hSnapshots.1]
  have hRaw : raw=NativeWord.encode n ops := by
    simp only [raw,ops,NativeWord.expectedOutput]
  simp only [NativeInitialized.chronologicalRecords,NativeInitialized.decodedRecords]
  rw [hRaw,NativeWord.decode_encode]
  simp

abbrev TraceResult (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit : ℕ) (e : Receipt n) : Prop :=
  LoopContinuation.Finished e.last ∧ SuffixFlow A Ω T E Z n p q i₀ limit e.events

theorem completion_trace (prefixTicks : ℕ) (post : Store)
    (events : List HybridController.Event) (u : Local)
    {n : ℕ} (Q : Operator (HybridController.Dimension n)) (z : FineLabel.Outcome) :
    TrialCompletion.wordEvents prefixTicks post events++
      (TrialCompletion.tailReceipt u (dispatchClearedStore post) Q z).events=
    List.replicate prefixTicks .classical++HybridController.TraceSegments.wordTrace
      (controllerSnapshot post) (controllerSnapshot (Readout.finalStore (dispatchClearedStore post)))
      events z.1 z.2 [] := by
  simp only [TrialCompletion.wordEvents,TrialCompletion.tailReceipt,
    HybridController.TraceSegments.wordTrace,HybridController.TraceSegments.readoutTail,
    HybridController.TraceSegments.readoutPrefix,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append]

/-- Exact block data is extracted from the SAME actual word leaf. The
dispatcher request records are not reconstructed from a second witness. -/
theorem prepend_actual_trial (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit : ℕ) (S post : Store)
    (Q : Operator (HybridController.Dimension n)) (ops : List NativeWord.Opcode)
    (u : Local) (bound : ℕ) (z : FineLabel.Outcome) (path : Leaf n)
    (initial rest : List HybridController.Event)
    (hInit : InitializationTrace.OneBegin n S initial)
    (hWord : TrialForestDataFlow.WordGood n post Q ops u bound z path)
    (hSnapshot : SnapshotGood A Ω T E Z n p q i₀ (controllerSnapshot post,ops.reverse))
    (hRest : SuffixFlow A Ω T E Z n p q i₀ limit rest) :
    SuffixFlow A Ω T E Z n p q i₀ (limit+1) (initial++path.receipt.events++rest) := by
  obtain ⟨prefixTicks,events,hn,hm,hRequests,hBlock⟩ := hWord.2.2
  have hEq := hBlock.trans (completion_trace prefixTicks post events u Q z)
  have hWordLegal : HybridController.legalEvents n
      (HybridController.TraceSegments.wordTrace (controllerSnapshot post)
        (controllerSnapshot (Readout.finalStore (dispatchClearedStore post))) events z.1 z.2 []) := by
    intro event he
    apply hWord.2.1 event
    rw [hEq]
    exact List.mem_append_right _ he
  have hSnapshot' : SnapshotGood A Ω T E Z n p q i₀
      (controllerSnapshot post,HybridController.requestRecords events) := by
    rw [hRequests]
    exact hSnapshot
  have h := prepend_trial_block A Ω T E Z n p q i₀ limit prefixTicks S initial events rest
    (controllerSnapshot post) (controllerSnapshot (Readout.finalStore (dispatchClearedStore post)))
    z.1 z.2 hInit hn hm hSnapshot' hWordLegal hRest
  rw [word_trace_append] at h
  rw [hEq]
  simpa only [List.append_assoc] using h

theorem receipt_continuation {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (Q : Receipt n → Prop)
    (c d : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (paid : Receipt n) (ticks T : ℕ) (hTicks : ticks ≤ T)
    (hRun : ∀ fuel : ℕ,T ≤ fuel → HybridController.run lowered B fuel c=
      (HybridController.run lowered B (fuel-ticks) d).map
        (HybridController.Frontier.appendReceipt paid))
    (hNext : HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
      (fun e => Q (HybridController.Frontier.appendReceipt paid e)) d) :
    HybridController.Frontier.ReceiptTermination.Stabilizes lowered B Q c := by
  obtain ⟨U,receipts,hStable,hGood⟩ := hNext
  refine ⟨T+U,receipts.map (HybridController.Frontier.appendReceipt paid),?_,?_⟩
  · intro fuel hf
    rw [hRun fuel (by omega),hStable (fuel-ticks) (by omega)]
  · intro e he
    obtain ⟨rest,hrest,rfl⟩ := List.mem_map.mp he
    exact hGood rest hrest

theorem terminal_stabilizes (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit : ℕ)
    (B : Matrix (Reg n) (Reg n) ℂ) (accepted : Bool)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
      (TraceResult A Ω T E Z n p q i₀ limit)
      (samplerConfig (terminalEntry accepted) v S X) := by
  obtain ⟨ticks,u,price,_ht,_hp,hRun⟩ := TrialDecision.terminal_continuation B accepted v S X
  refine ⟨terminalPrefixCost S finalCleanup.length+1,_,hRun,?_⟩
  intro e he
  have heq := List.mem_singleton.mp he
  subst e
  exact ⟨LoopContinuation.terminal_finished accepted u X,
    terminal_events A Ω T E Z n p q i₀ limit ticks accepted⟩

theorem last_failure_stabilizes (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (limit : ℕ)
    (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n))
    (input : Bits) (hs : S .remaining=input) (ht : S .counterTemporary=[])
    (htrim : S .trim=[]) (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=1) :
    HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
      (TraceResult A Ω T E Z n p q i₀ limit)
      (samplerConfig (.decrement .remaining .borrow) v S X) := by
  obtain ⟨ticks,u,price,_ht,_hp,hRun⟩ :=
    TrialDecision.last_failure_halt B v S X input hs ht htrim hcount
  refine ⟨TrialDecision.lastFailureCost S input,_,hRun,?_⟩
  intro e he
  have heq := List.mem_singleton.mp he
  subst e
  exact ⟨LoopContinuation.terminal_finished false u X,
    terminal_events A Ω T E Z n p q i₀ limit (ticks-1) false⟩

/-- The actual positive decrement contributes only paid classical events.
The real cap tape is not replaced by the smaller remaining count. -/
theorem after_trial_stabilizes (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (bits : Bits) (active : Bool) (raw chronological : Bits)
    (fields : Fin 5 → Bits) (w cap left : ℕ) (z : FineLabel.Outcome)
    (hFresh : TrialWord.WorkFresh S) (hTrim : S .trim=[])
    (hEntry : TrialReentry.DirtyTrial S fields w cap (left+1) n)
    (hNext : 0<left → ∀ u : Local,
      HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
        (TraceResult A Ω T E Z n p q i₀ left)
        (samplerConfig trialEntry u
          (TrialBoundary.afterRemaining S bits active raw chronological left) X)) :
    HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
      (TraceResult A Ω T E Z n p q i₀ left)
      (samplerConfig (if FineLabel.accept z then terminalEntry true else .decrement .remaining .borrow)
        v (TrialBoundary.afterTrial S bits active raw chronological) X) := by
  by_cases hz : FineLabel.accept z
  · rw [if_pos hz]
    exact terminal_stabilizes A Ω T E Z n p q i₀ left B true v _ X
  · rw [if_neg hz]
    let after := TrialBoundary.afterTrial S bits active raw chronological
    have hcounter : after .counterTemporary=[] :=
      (TrialBoundary.protected_outside S bits active raw chronological hFresh .counterTemporary
        (by decide)).trans (hEntry .counterTemporary (by decide))
    have htrim : after .trim=[] :=
      (TrialBoundary.trim_preserved S bits active raw chronological).trans hTrim
    have hcount : after .remaining=(left+1).bits :=
      (TrialBoundary.remaining_preserved S bits active raw chronological hFresh).trans
        ((hEntry .remaining (by decide)).trans (TrialReentry.retry_remaining fields w cap (left+1) n))
    by_cases hzero : left=0
    · subst left
      exact last_failure_stabilizes A Ω T E Z n p q i₀ 0 B v after X (1 : ℕ).bits
        hcount hcounter htrim (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits 1)
    · have hpositive : 0<left := by omega
      obtain ⟨u,ticks,price,ht,hp,hRun⟩ := TrialDecision.retry_continuation B v after X
        (left+1).bits left hcount hcounter htrim
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits (left+1)) hpositive
      obtain ⟨U,receipts,hStable,hGood⟩ := hNext hpositive u
      apply receipt_continuation B (TraceResult A Ω T E Z n p q i₀ left)
        (samplerConfig (.decrement .remaining .borrow) v after X)
        (samplerConfig trialEntry u (Function.update after .remaining left.bits) X)
        (HybridController.classicalReceipt
          (lowerSourceConfig trialEntry u (Function.update after .remaining left.bits)) X ticks price)
        ticks (TrialDecision.retryCost (left+1).bits left) (ht.trans hp) hRun
      refine ⟨U,receipts,hStable,?_⟩
      intro receipt hreceipt
      obtain ⟨hFinished,hFlow⟩ := hGood receipt hreceipt
      refine ⟨hFinished,?_⟩
      exact prepend_no_notes A Ω T E Z n p q i₀ left _ _
        (NativeDispatch.Trace.no_notes_classical ticks)
        (InitializationTrace.safe_classical n ticks).2 hFlow

/-- Complete actual capped-loop trace at a dirty retry entry. The original
computed cap is fixed in every snapshot. Only the real remaining tape and
the strong-induction bound change. All zero-operator leaves are retained. -/
theorem dirty_loop_stabilizes (A Ω T E Z : BinaryRationalInput)
    (hA : 0<A.value) (hAΩ : A.value<Ω.value) (hE : 0<E.value) (hE1 : E.value ≤ 1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) :
    ∀ (left : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
      0<left → TrialReentry.DirtyTrial S (originalFields A Ω T E Z n p q i₀)
        (NativeInitialized.windowBits A Ω T E Z) (computedRawSchedule A Ω T E Z).value.retryFuel left n →
      HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
        (TraceResult A Ω T E Z n p q i₀ left) (samplerConfig trialEntry v S X) := by
  obtain ⟨D,_hD,hTrial⟩ := TrialForestDataFlow.trial_forest_execution
  obtain ⟨e,hTrial⟩ := hTrial n
  let w := NativeInitialized.windowBits A Ω T E Z
  let cap := (computedRawSchedule A Ω T E Z).value.retryFuel
  let fields := originalFields A Ω T E Z n p q i₀
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro v S X hpositive hDirty
    obtain ⟨left,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpositive)
    obtain ⟨initialU,initialPaths,wordU,wordPaths,hInitialGood,hGood,hRun⟩ :=
      hTrial A Ω T E Z hA hAΩ hE hE1 hZ hZ1 p q i₀ B cap (left+1) v S X hDirty
    let paths := fun resetBits bits active z =>
      HybridController.Frontier.appendLeaf (initialPaths resetBits bits active)
        (wordPaths resetBits bits active z)
    let leaves := forestLeaves w paths
    let bound := TrialReentry.reentryBudget S n w+D*H^12
    apply HybridController.Frontier.ReceiptTermination.finish_frontier lowered B
      (TraceResult A Ω T E Z n p q i₀ (left+1))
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
      obtain ⟨hWord,hg⟩ := hGood b bits hbits active z
      let P := TrialForest.packBase fields w cap (left+1) n
      let r := samplerRound bits active
      let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
      let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
      let chronological := NativeChronology.Parser.chronologicalBytes n ops
      let Y := (1/(2:ℂ)^(w+1)) • NativeInitialized.initializedBranch
        A Ω T E Z n p q i₀ B r (e b) z X
      have hP : TrialReentry.DirtyTrial P fields w cap (left+1) n :=
        TrialForest.pack_base_protected fields w cap (left+1) n
      have hSuffix : HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
          (TraceResult A Ω T E Z n p q i₀ left)
          (paths (List.ofFn b) bits active z).receipt.last := by
        rw [hg.last_eq]
        apply after_trial_stabilizes A Ω T E Z n p q i₀ B
          (Readout.finalLocal (wordU (List.ofFn b) bits active) z)
          P Y bits active raw chronological fields w cap left z
          (TrialForest.pack_base_fresh fields w cap (left+1) n) (by rfl) hP
        intro hleft nextLocal
        have hNextDirty := TrialBoundary.dirty_trial P bits active raw chronological
          fields w cap (left+1) left n (TrialForest.pack_base_fresh fields w cap (left+1) n) hP
        exact ih left (Nat.lt_succ_self left) nextLocal _ Y hleft hNextDirty
      obtain ⟨U,receipts,hStable,hRest⟩ := hSuffix
      refine ⟨U,receipts,hStable,?_⟩
      intro receipt hreceipt
      obtain ⟨hFinished,hFlow⟩ := hRest receipt hreceipt
      refine ⟨hFinished,?_⟩
      change SuffixFlow A Ω T E Z n p q i₀ (left+1)
        ((initialPaths (List.ofFn b) bits active).receipt.events++
          (wordPaths (List.ofFn b) bits active z).receipt.events++receipt.events)
      exact prepend_actual_trial A Ω T E Z n p q i₀ left
        (TrialReentry.retryFrame fields w cap (left+1) n)
        _ _ ops _ _ z _ _ _
        (hInitialGood b bits hbits active).2 hWord
        (generated_snapshot A Ω T E Z n p q i₀ (left+1) bits active
          (SamplerTree.history_length w bits hbits)) hFlow

def CompleteTrace (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (events : List HybridController.Event) : Prop :=
  HybridController.paidDataFlow A Ω T E Z n p q i₀ events ∧
    HybridController.legalEvents n events ∧
    HybridController.attempts events ≤ (computedRawSchedule A Ω T E Z).value.retryFuel

theorem prepend_setup_note (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (S : Store)
    (events : List HybridController.Event)
    (hWindow : S .window=(computedRawSchedule A Ω T E Z).value.windowBits.bits)
    (hCap : S .cap=(computedRawSchedule A Ω T E Z).value.retryFuel.bits)
    (hFlow : SuffixFlow A Ω T E Z n p q i₀
      (computedRawSchedule A Ω T E Z).value.retryFuel events) :
    CompleteTrace A Ω T E Z n p q i₀ (.note .setupDone (controllerSnapshot S)::events) := by
  constructor
  · refine ⟨?_,hFlow.paired,hFlow.readouts,hFlow.words⟩
    refine ⟨controllerSnapshot S,?_,hWindow,hCap⟩
    change controllerSnapshot S::HybridController.setupSnapshots events=[controllerSnapshot S]
    rw [hFlow.setup_empty]
  · constructor
    · intro event he
      rcases List.mem_cons.mp he with rfl|he
      · trivial
      · exact hFlow.legal event he
    · exact hFlow.attempts_le

theorem complete_prepend_no_notes (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (left right : List HybridController.Event)
    (hn : NativeDispatch.Trace.NoNotes left) (hl : HybridController.legalEvents n left)
    (hr : CompleteTrace A Ω T E Z n p q i₀ right) :
    CompleteTrace A Ω T E Z n p q i₀ (left++right) := by
  obtain ⟨hw,hRead,_hLabel,hSetup⟩ := HybridController.TraceSegments.skip_no_notes left right hn
  have hAttempts := HybridController.TraceViews.no_notes_attempts_append left right hn
  obtain ⟨hSetupGood,hPaired,hReadGood,hWords⟩ := hr.1
  constructor
  · refine ⟨?_,?_,?_,?_⟩
    · simpa only [hSetup] using hSetupGood
    · rw [hw,hAttempts]
      exact hPaired
    · intro bs hbs
      exact hReadGood bs (hRead ▸ hbs)
    · intro pair hp
      exact hWords pair (hw ▸ hp)
  · constructor
    · exact InitializationTrace.legal_append n left right hl hr.2.1
    · rw [hAttempts]
      exact hr.2.2

/-- Original-input paid dataflow and event legality of the full fixed
capped controller. The witness consists of the actual stopped receipts;
the theorem does not replace its classical runtime by a reference law.
The original cap, including on the final failure path, remains unchanged. -/
theorem original_input_stabilizes (A Ω T E Z : BinaryRationalInput)
    (hA : 0<A.value) (hAΩ : A.value<Ω.value) (hE : 0<E.value) (hE1 : E.value ≤ 1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)) :
    HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
      (fun receipt => LoopContinuation.Finished receipt.last ∧
        CompleteTrace A Ω T E Z n p q i₀ receipt.events)
      (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X) := by
  obtain ⟨C,_hC,hSetup⟩ := setup_hybrid_execution
  obtain ⟨ticks,v,hRun,_hClock⟩ := hSetup A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B X
  let fields := originalFields A Ω T E Z n p q i₀
  let schedule := (computedRawSchedule A Ω T E Z).value
  let S := setupFrame fields schedule.windowBits schedule.retryFuel n
  let Q := fun receipt : Receipt n => LoopContinuation.Finished receipt.last ∧
    CompleteTrace A Ω T E Z n p q i₀ receipt.events
  have hFrame : TrialReentry.retryFrame fields schedule.windowBits schedule.retryFuel
      schedule.retryFuel n=S := by
    unfold TrialReentry.retryFrame
    exact Function.update_eq_self _ _
  have hDirty : TrialReentry.DirtyTrial S fields schedule.windowBits schedule.retryFuel
      schedule.retryFuel n := by
    intro bank _
    rw [hFrame]
  have hTrial := dirty_loop_stabilizes A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B
    schedule.retryFuel v S X (ReferenceLaw.original_cap_pos A Ω T E Z hZ hZ1) hDirty
  obtain ⟨U,receipts,hStable,hGood⟩ := hTrial
  let note := controllerNoteReceipt trialEntry .setupDone v S X
  have hTrialNote : HybridController.Frontier.ReceiptTermination.Stabilizes lowered B
      (fun receipt => Q (HybridController.Frontier.appendReceipt note receipt))
      (samplerConfig trialEntry v S X) := by
    refine ⟨U,receipts,hStable,?_⟩
    intro receipt hreceipt
    obtain ⟨hFinished,hFlow⟩ := hGood receipt hreceipt
    exact ⟨hFinished,prepend_setup_note A Ω T E Z n p q i₀ S receipt.events
      (by rfl) (by rfl) hFlow⟩
  have hDone : HybridController.Frontier.ReceiptTermination.Stabilizes lowered B Q
      (samplerConfig .setupDone v S X) := by
    apply receipt_continuation B Q _ (samplerConfig trialEntry v S X) note 1 1 le_rfl
    · exact HybridController.Frontier.singleton_continuation lowered B 1 _ note
        (setup_done_note B v S X)
    · exact hTrialNote
  obtain ⟨U',doneReceipts,hDoneStable,hDoneGood⟩ := hDone
  let price := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
    (sourceConfig (.transfer .boot 0) default (setupInputStore fields))
  let paid := HybridController.classicalReceipt (lowerSourceConfig .setupDone v S) X ticks price
  apply receipt_continuation B Q _ (samplerConfig .setupDone v S X) paid ticks ticks le_rfl
  · exact HybridController.Frontier.singleton_continuation lowered B ticks _ paid hRun
  · refine ⟨U',doneReceipts,hDoneStable,?_⟩
    intro receipt hreceipt
    obtain ⟨hFinished,hTrace⟩ := hDoneGood receipt hreceipt
    refine ⟨hFinished,?_⟩
    exact complete_prepend_no_notes A Ω T E Z n p q i₀ _ _
      (NativeDispatch.Trace.no_notes_classical ticks)
      (InitializationTrace.safe_classical n ticks).2 hTrace

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopTrace
