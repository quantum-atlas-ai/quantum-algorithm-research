import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialForestTrace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTraceViews
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerObservationTransport
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerLoopTermination
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Observation aggregates for the actual positive-remaining capped loop.
The proof-side predicates below are mathematical tests, not controller data.
Only public observations are compared; actual raw events and classical prices
are retained by the real run and are not reindexed into reference receipts.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopObservation
open Matrix Turing

open scoped Classical BigOperators

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n
abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

def trialShift (price : HybridController.PublicCharge) (z : FineLabel.Outcome)
    (o : HybridController.Observation) : HybridController.Observation :=
  ⟨o.stop,o.attempts+1,price.add o.charge,z::o.labels⟩

def referenceShift {n : ℕ} (price : HybridController.PublicCharge) (z : FineLabel.Outcome)
    (e : HybridController.ReferenceLeaf n) : HybridController.ReferenceLeaf n :=
  ⟨e.quantum,e.accepted,e.attempts+1,price.add e.charge,z::e.labels⟩

theorem reference_shift_observation {n : ℕ} (price : HybridController.PublicCharge)
    (z : FineLabel.Outcome) (e : HybridController.ReferenceLeaf n) :
    HybridController.referenceObservation (referenceShift price z e)=
      trialShift price z (HybridController.referenceObservation e) := rfl

theorem word_trace_attempts (ready finish : HybridController.Snapshot)
    (events rest : List HybridController.Event) (z : FineLabel.Outcome)
    (hNotes : NativeDispatch.Trace.NoNotes events) :
    HybridController.attempts
      (HybridController.TraceSegments.wordTrace ready finish events z.1 z.2 rest)=
        HybridController.attempts rest := by
  change HybridController.attempts (events++
    (HybridController.TraceSegments.readoutTail finish z.1 z.2++rest))=_
  rw [HybridController.TraceViews.attempts_append,HybridController.TraceViews.attempts_append,
    HybridController.TraceViews.no_notes_attempts events hNotes]
  change 0+(0+HybridController.attempts rest)=HybridController.attempts rest
  omega

/-- The actual one-begin initialization, paid classical word lead and full
word/readout block contribute one attempt and exactly the two retained labels.
The statement holds before ANY later continuation event list. -/
theorem trial_prefix_views (n ticks : ℕ) (S : Store)
    (initial events rest : List HybridController.Event)
    (ready finish : HybridController.Snapshot) (z : FineLabel.Outcome)
    (hInitial : InitializationTrace.OneBegin n S initial)
    (hNotes : NativeDispatch.Trace.NoNotes events)
    (hMeasurements : HybridController.measurementEvents events=[]) :
    let full := initial++(List.replicate ticks .classical++
      HybridController.TraceSegments.wordTrace ready finish events z.1 z.2 rest)
    HybridController.attempts full=1+HybridController.attempts rest ∧
      HybridController.labelHistory full=z::HybridController.labelHistory rest := by
  dsimp only
  have hi := HybridController.TraceViews.one_begin_views n S initial
    (List.replicate ticks .classical++
      HybridController.TraceSegments.wordTrace ready finish events z.1 z.2 rest) hInitial
  have hc := HybridController.TraceSegments.skip_no_notes (List.replicate ticks .classical)
    (HybridController.TraceSegments.wordTrace ready finish events z.1 z.2 rest)
    (NativeDispatch.Trace.no_notes_classical ticks)
  have hw := HybridController.TraceSegments.word_block_views ready finish events z.1 z.2 rest
    hNotes hMeasurements
  constructor
  · rw [hi.2.2.2.2,HybridController.TraceViews.no_notes_attempts_append _ _
      (NativeDispatch.Trace.no_notes_classical ticks),word_trace_attempts ready finish events rest z hNotes]
  · exact hi.2.2.1.trans (hc.2.2.1.trans hw.2.2.1)

/-- Public observation concatenation for the SAME receipt. The classical
charge is deliberately not mentioned by trialShift. -/
theorem append_observation {n : ℕ} (lead rest : Receipt n)
    (price : HybridController.PublicCharge) (z : FineLabel.Outcome)
    (hPrice : lead.charge.public=price)
    (hAttempts : ∀ events,HybridController.attempts (lead.events++events)=
      1+HybridController.attempts events)
    (hLabels : ∀ events,HybridController.labelHistory (lead.events++events)=
      z::HybridController.labelHistory events) :
    HybridController.observation (HybridController.Frontier.appendReceipt lead rest)=
      trialShift price z (HybridController.observation rest) := by
  have hp : (lead.charge.add rest.charge).public=price.add rest.charge.public := by
    change lead.charge.public.add rest.charge.public=_
    rw [hPrice]
  change (⟨rest.last.stop,HybridController.attempts (lead.events++rest.events),
    (lead.charge.add rest.charge).public,HybridController.labelHistory (lead.events++rest.events)⟩ :
      HybridController.Observation)=
    ⟨rest.last.stop,HybridController.attempts rest.events+1,
      price.add rest.charge.public,z::HybridController.labelHistory rest.events⟩
  rw [hAttempts,hLabels,hp,Nat.add_comm 1]

theorem aggregate_append_pullback {n : ℕ} (lead : Receipt n) (rest : List (Receipt n))
    (price : HybridController.PublicCharge) (z : FineLabel.Outcome)
    (h : ∀ r,HybridController.observation (HybridController.Frontier.appendReceipt lead r)=
      trialShift price z (HybridController.observation r))
    (E : HybridController.Observation → Prop) :
    ObservationTransport.aggregate (rest.map (HybridController.Frontier.appendReceipt lead)) E=
      ObservationTransport.aggregate rest (fun o => E (trialShift price z o)) := by
  simp only [ObservationTransport.aggregate,ObservationTransport.predicateSum,
    List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [h r]
  rfl

theorem reference_aggregate_shift {n : ℕ} (price : HybridController.PublicCharge)
    (z : FineLabel.Outcome) (ys : List (HybridController.ReferenceLeaf n))
    (E : HybridController.Observation → Prop) :
    ObservationTransport.referenceAggregate (ys.map (referenceShift price z)) E=
      ObservationTransport.referenceAggregate ys (fun o => E (trialShift price z o)) := by
  simp only [ObservationTransport.referenceAggregate,ObservationTransport.predicateSum,
    List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [reference_shift_observation]
  rfl

def EventualLaw {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (c : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (ys : List (HybridController.ReferenceLeaf n)) : Prop :=
  ∃ T : ℕ,∀ fuel : ℕ,T ≤ fuel → ∀ E : HybridController.Observation → Prop,
    ObservationTransport.aggregate (HybridController.run lowered B fuel c) E=
      ObservationTransport.referenceAggregate ys E

/-- Eventual aggregate law and actual stabilization meet at a common larger
fuel. The existing stable receipt list then has the law for every predicate.
No bound is invented for a live intermediate label. -/
theorem law_of_stabilizes {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (c : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (ys : List (HybridController.ReferenceLeaf n))
    (hLaw : EventualLaw B c ys)
    (hStop : HybridController.Frontier.Stabilizes lowered B LoopContinuation.Finished c) :
    ∃ (T : ℕ) (xs : List (Receipt n)),
      (∀ fuel : ℕ,T ≤ fuel → HybridController.run lowered B fuel c=xs) ∧
      (∀ e∈xs,LoopContinuation.Finished e.last) ∧
      ∀ E : HybridController.Observation → Prop,
        ObservationTransport.aggregate xs E=ObservationTransport.referenceAggregate ys E := by
  obtain ⟨U,hLaw⟩ := hLaw
  obtain ⟨T,xs,hStable,hFinished⟩ := hStop
  refine ⟨T,xs,hStable,hFinished,?_⟩
  intro E
  rw [←hStable (max T U) (Nat.le_max_left _ _)]
  exact hLaw (max T U) (Nat.le_max_right _ _) E

def baseLeaf {n : ℕ} (accepted : Bool) (X : Operator (HybridController.Dimension n)) :
    HybridController.ReferenceLeaf n := ⟨X,accepted,0,HybridController.zeroPublic,[]⟩

theorem silent_append_observation {n : ℕ} (lead rest : Receipt n)
    (hPublic : lead.charge.public=HybridController.zeroPublic)
    (hNotes : NativeDispatch.Trace.NoNotes lead.events) :
    HybridController.observation (HybridController.Frontier.appendReceipt lead rest)=
      HybridController.observation rest := by
  have hp : (lead.charge.add rest.charge).public=rest.charge.public := by
    change lead.charge.public.add rest.charge.public=_
    rw [hPublic]
    simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,Nat.zero_add]
  have hl := (HybridController.TraceSegments.skip_no_notes lead.events rest.events hNotes).2.2.1
  change (⟨rest.last.stop,HybridController.attempts (lead.events++rest.events),
    (lead.charge.add rest.charge).public,HybridController.labelHistory (lead.events++rest.events)⟩ :
      HybridController.Observation)=HybridController.observation rest
  rw [HybridController.TraceViews.no_notes_attempts_append _ _ hNotes,hp,hl]
  rfl

theorem aggregate_silent_append {n : ℕ} (lead : Receipt n) (rest : List (Receipt n))
    (hPublic : lead.charge.public=HybridController.zeroPublic)
    (hNotes : NativeDispatch.Trace.NoNotes lead.events)
    (E : HybridController.Observation → Prop) :
    ObservationTransport.aggregate (rest.map (HybridController.Frontier.appendReceipt lead)) E=
      ObservationTransport.aggregate rest E := by
  simp only [ObservationTransport.aggregate,ObservationTransport.predicateSum,
    List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rest _
  rw [silent_append_observation lead rest hPublic hNotes]
  rfl

theorem halt_events_no_notes (ticks : ℕ) (accepted : Bool) :
    NativeDispatch.Trace.NoNotes (List.replicate ticks .classical++[.halt accepted]) := by
  apply NativeDispatch.Trace.no_notes_append _ _ (NativeDispatch.Trace.no_notes_classical ticks)
  intro mark snapshot
  simp

theorem terminal_aggregate {n : ℕ} (accepted : Bool) (u : Local)
    (X : Operator (HybridController.Dimension n)) (price ticks : ℕ)
    (E : HybridController.Observation → Prop) :
    ObservationTransport.aggregate
      [⟨terminalHaltConfiguration accepted u (fun _ => []) X,
        {classical := price},List.replicate ticks .classical++[.halt accepted]⟩] E=
      ObservationTransport.referenceAggregate [baseLeaf accepted X] E := by
  have hn := halt_events_no_notes ticks accepted
  have ha := HybridController.TraceViews.no_notes_attempts _ hn
  have hl := (HybridController.TraceSegments.skip_no_notes
    (List.replicate ticks .classical++[.halt accepted]) [] hn).2.2.1
  simp only [List.append_nil,HybridController.labelHistory] at hl
  have ho : HybridController.observation
      (⟨terminalHaltConfiguration accepted u (fun _ => []) X,
        {classical := price},List.replicate ticks .classical++[.halt accepted]⟩ : Receipt n)=
        HybridController.referenceObservation (baseLeaf accepted X) := by
    change (⟨if accepted then HybridController.Stop.success else .failure,
      HybridController.attempts (List.replicate ticks .classical++[.halt accepted]),
      HybridController.zeroPublic,
      HybridController.labelHistory (List.replicate ticks .classical++[.halt accepted])⟩ :
        HybridController.Observation)=_
    rw [ha,hl]
    rfl
  simp only [ObservationTransport.aggregate,ObservationTransport.referenceAggregate,
    ObservationTransport.predicateSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero]
  rw [ho]
  rfl

theorem terminal_eventual {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (accepted : Bool) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    EventualLaw B (samplerConfig (terminalEntry accepted) v S X) [baseLeaf accepted X] := by
  obtain ⟨ticks,u,price,_ht,_hp,hRun⟩ := TrialDecision.terminal_continuation B accepted v S X
  refine ⟨terminalPrefixCost S finalCleanup.length+1,?_⟩
  intro fuel hf E
  rw [hRun fuel hf]
  exact terminal_aggregate accepted u X (price+1) ticks E

theorem last_failure_eventual {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (input : Bits) (hs : S .remaining=input) (ht : S .counterTemporary=[])
    (htrim : S .trim=[]) (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=1) :
    EventualLaw B (samplerConfig (.decrement .remaining .borrow) v S X) [baseLeaf false X] := by
  obtain ⟨ticks,u,price,_ht,_hp,hRun⟩ := TrialDecision.last_failure_halt B v S X input hs ht htrim hcount
  refine ⟨TrialDecision.lastFailureCost S input,?_⟩
  intro fuel hf E
  rw [hRun fuel hf]
  exact terminal_aggregate false u X price (ticks-1) E

theorem silent_prefix_eventual {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (c d : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (lead : Receipt n) (ticks bound : ℕ) (ys : List (HybridController.ReferenceLeaf n))
    (hTicks : ticks ≤ bound)
    (hRun : ∀ fuel : ℕ,bound ≤ fuel → HybridController.run lowered B fuel c=
      (HybridController.run lowered B (fuel-ticks) d).map
        (HybridController.Frontier.appendReceipt lead))
    (hPublic : lead.charge.public=HybridController.zeroPublic)
    (hNotes : NativeDispatch.Trace.NoNotes lead.events)
    (hNext : EventualLaw B d ys) : EventualLaw B c ys := by
  obtain ⟨U,hNext⟩ := hNext
  refine ⟨bound+U,?_⟩
  intro fuel hf E
  rw [hRun fuel (by omega),aggregate_silent_append lead _ hPublic hNotes E]
  exact hNext (fuel-ticks) (by omega) E

def EventualAfterPrefix {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (lead : Receipt n) (ys : List (HybridController.ReferenceLeaf n)) : Prop :=
  ∃ T : ℕ,∀ fuel : ℕ,T ≤ fuel → ∀ E : HybridController.Observation → Prop,
    ObservationTransport.aggregate
      ((HybridController.run lowered B fuel lead.last).map
        (HybridController.Frontier.appendReceipt lead)) E=
      ObservationTransport.referenceAggregate ys E

theorem shifted_eventual {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (lead : Receipt n) (price : HybridController.PublicCharge) (z : FineLabel.Outcome)
    (ys : List (HybridController.ReferenceLeaf n))
    (hObs : ∀ r,HybridController.observation (HybridController.Frontier.appendReceipt lead r)=
      trialShift price z (HybridController.observation r))
    (hNext : EventualLaw B lead.last ys) :
    EventualAfterPrefix B lead (ys.map (referenceShift price z)) := by
  obtain ⟨U,hNext⟩ := hNext
  refine ⟨U,?_⟩
  intro fuel hf E
  rw [aggregate_append_pullback lead _ price z hObs E,hNext fuel hf,
    ←reference_aggregate_shift price z ys E]

/-- Finite mathematical uniformization of aggregate equalities. This does
not enumerate the branch tree at runtime or compare individual prices. -/
theorem uniform_eventual {α V : Type} (indices : List α)
    (lhs : α → ℕ → (HybridController.Observation → Prop) → V)
    (rhs : α → (HybridController.Observation → Prop) → V)
    (h : ∀ i∈indices,∃ U : ℕ,∀ fuel : ℕ,U ≤ fuel →
      ∀ E : HybridController.Observation → Prop,lhs i fuel E=rhs i E) :
    ∃ U : ℕ,∀ i∈indices,∀ fuel : ℕ,U ≤ fuel →
      ∀ E : HybridController.Observation → Prop,lhs i fuel E=rhs i E := by
  induction indices with
  | nil => exact ⟨0,by simp⟩
  | cons i indices ih =>
    obtain ⟨T,hi⟩ := h i (List.mem_cons_self ..)
    obtain ⟨U,hu⟩ := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    refine ⟨max T U,?_⟩
    intro j hj fuel hf E
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi fuel ((Nat.le_max_left _ _).trans hf) E
    · exact hu j hj fuel ((Nat.le_max_right _ _).trans hf) E

theorem after_trial_eventual {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (bits : Bits) (active : Bool) (raw chronological : Bits)
    (A Ω T E Z : BinaryRationalInput) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (fields : Fin 5 → Bits) (w cap left : ℕ) (z : FineLabel.Outcome)
    (hFresh : TrialWord.WorkFresh S) (hTrim : S .trim=[])
    (hEntry : TrialReentry.DirtyTrial S fields w cap (left+1) n)
    (hNext : 0<left → ∀ u : Local,
      EventualLaw B (samplerConfig trialEntry u
        (TrialBoundary.afterRemaining S bits active raw chronological left) X)
        (HybridController.reference A Ω T E Z n p q i₀ B left X)) :
    EventualLaw B (samplerConfig (TrialCompletion.afterOutcome z) v
      (TrialBoundary.afterTrial S bits active raw chronological) X)
      (if FineLabel.accept z then [baseLeaf true X]
        else HybridController.reference A Ω T E Z n p q i₀ B left X) := by
  by_cases hz : FineLabel.accept z
  · simp only [TrialCompletion.afterOutcome,if_pos hz]
    exact terminal_eventual B true v (TrialBoundary.afterTrial S bits active raw chronological) X
  · simp only [TrialCompletion.afterOutcome,if_neg hz]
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
      simpa only [HybridController.reference,baseLeaf] using
        last_failure_eventual B v after X (1:ℕ).bits hcount hcounter htrim
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits 1)
    · have hpositive : 0<left := by omega
      obtain ⟨u,ticks,price,ht,hp,hRun⟩ := TrialDecision.retry_continuation B v after X
        (left+1).bits left hcount hcounter htrim
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits (left+1)) hpositive
      apply silent_prefix_eventual B _ _
        (HybridController.classicalReceipt
          (lowerSourceConfig trialEntry u (Function.update after .remaining left.bits)) X ticks price)
        ticks (TrialDecision.retryCost (left+1).bits left) _ (ht.trans hp) hRun rfl
        (NativeDispatch.Trace.no_notes_classical ticks)
      exact hNext hpositive u

theorem actual_prefix_observation {n : ℕ}
    (initial word : Leaf n) (S post : Store) (Q : Operator (HybridController.Dimension n))
    (ops : List NativeWord.Opcode) (u : Local) (bound : ℕ) (z : FineLabel.Outcome)
    (price : HybridController.PublicCharge)
    (hi : InitializationTrace.OneBegin n S initial.receipt.events)
    (hw : TrialForest.WordGood n post Q ops u bound z word)
    (hp : (HybridController.Frontier.appendLeaf initial word).receipt.charge.public=price) :
    ∀ rest : Receipt n,
      HybridController.observation (HybridController.Frontier.appendReceipt
        (HybridController.Frontier.appendLeaf initial word).receipt rest)=
        trialShift price z (HybridController.observation rest) := by
  obtain ⟨ticks,events,hNotes,hMeasurements,hBlock⟩ := hw.block
  have hv (rest : List HybridController.Event) :
      HybridController.attempts
        (((HybridController.Frontier.appendLeaf initial word).receipt.events)++rest)=
          1+HybridController.attempts rest ∧
      HybridController.labelHistory
        (((HybridController.Frontier.appendLeaf initial word).receipt.events)++rest)=
          z::HybridController.labelHistory rest := by
    change HybridController.attempts ((initial.receipt.events++word.receipt.events)++rest)=_ ∧
      HybridController.labelHistory ((initial.receipt.events++word.receipt.events)++rest)=_
    rw [hBlock]
    simpa only [TrialCompletion.wordEvents,TrialCompletion.tailReceipt,
      HybridController.TraceSegments.wordTrace,HybridController.TraceSegments.readoutTail,
      HybridController.TraceSegments.readoutPrefix,List.append_assoc,List.singleton_append,
      List.cons_append,List.nil_append] using
      trial_prefix_views n ticks S initial.receipt.events events rest (controllerSnapshot post)
        (controllerSnapshot (Readout.finalStore (dispatchClearedStore post))) z hi hNotes hMeasurements
  intro rest
  exact append_observation _ rest price z hp (fun events => (hv events).1) (fun events => (hv events).2)

private theorem aggregate_append {n : ℕ} (xs ys : List (Receipt n))
    (E : HybridController.Observation → Prop) :
    ObservationTransport.aggregate (xs++ys) E=
      ObservationTransport.aggregate xs E+ObservationTransport.aggregate ys E := by
  simp only [ObservationTransport.aggregate,ObservationTransport.predicateSum,List.map_append,List.sum_append]

private theorem aggregate_flatMap {α : Type} {n : ℕ} (indices : List α)
    (F : α → List (Receipt n)) (E : HybridController.Observation → Prop) :
    ObservationTransport.aggregate (indices.flatMap F) E=
      (indices.map fun i => ObservationTransport.aggregate (F i) E).sum := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.flatMap_cons,aggregate_append,List.map_cons,List.sum_cons,ih]

theorem compose_frontier_law {α : Type} {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (c : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (indices : List α) (paths : α → Leaf n) (targets : α → List (HybridController.ReferenceLeaf n))
    (ys : List (HybridController.ReferenceLeaf n)) (bound : ℕ)
    (hElapsed : ∀ i∈indices,(paths i).elapsed ≤ bound)
    (hFirst : ∀ fuel : ℕ,bound ≤ fuel → HybridController.run lowered B fuel c=
      indices.flatMap (fun i => HybridController.Frontier.resume lowered B fuel (paths i)))
    (hRest : ∀ i∈indices,EventualAfterPrefix B (paths i).receipt (targets i))
    (hTarget : ∀ E : HybridController.Observation → Prop,
      (indices.map fun i => ObservationTransport.referenceAggregate (targets i) E).sum=
        ObservationTransport.referenceAggregate ys E) : EventualLaw B c ys := by
  obtain ⟨U,hUniform⟩ := uniform_eventual indices
    (fun i fuel E => ObservationTransport.aggregate
      ((HybridController.run lowered B fuel (paths i).receipt.last).map
        (HybridController.Frontier.appendReceipt (paths i).receipt)) E)
    (fun i E => ObservationTransport.referenceAggregate (targets i) E) hRest
  refine ⟨bound+U,?_⟩
  intro fuel hf E
  rw [hFirst fuel (by omega),aggregate_flatMap]
  calc
    _ = (indices.map fun i => ObservationTransport.referenceAggregate (targets i) E).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have ht := hElapsed i hi
      exact hUniform i hi (fuel-(paths i).elapsed) (by omega) E
    _ = _ := hTarget E

abbrev BranchIndex := Bits × Bits × Bool × FineLabel.Outcome

def branchIndices (n w : ℕ) : List BranchIndex :=
  (SamplerTree.histories (localPhysicalQubits n)).flatMap fun resetBits =>
    (SamplerTree.histories w).flatMap fun bits => [false,true].flatMap fun active =>
      TrialCompletion.outcomes.map fun z => (resetBits,bits,active,z)

private theorem flatMap_sum {α β V : Type} [AddCommMonoid V]
    (xs : List α) (F : α → List β) (g : β → V) :
    ((xs.flatMap F).map g).sum=(xs.map fun x => ((F x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem branch_indices_sum {V : Type} [AddCommMonoid V] (n w : ℕ) (f : BranchIndex → V) :
    ((branchIndices n w).map f).sum=
      ∑ b : Reg (localPhysicalQubits n),∑ bits : Reg w,∑ active : Bool,∑ z : FineLabel.Outcome,
        f (List.ofFn b,List.ofFn bits,active,z) := by
  unfold branchIndices
  rw [flatMap_sum,ReferenceLaw.histories_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [flatMap_sum,ReferenceLaw.histories_sum]
  apply Finset.sum_congr rfl
  intro bits _
  rw [flatMap_sum,ReferenceLaw.bool_sum]
  apply Finset.sum_congr rfl
  intro active _
  simp only [List.map_map,Function.comp_def]
  exact ReferenceLaw.fine_sum (fun z => f (List.ofFn b,List.ofFn bits,active,z))

def branchTarget (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n) (left : ℕ)
    (X : Operator (HybridController.Dimension n)) (i : BranchIndex) :
    List (HybridController.ReferenceLeaf n) :=
  ReferenceLaw.continuation A Ω T E Z n p q i₀ B left X
    (samplerRound i.2.1 i.2.2.1) (e (TrialForest.resetRegister (localPhysicalQubits n) i.1)) i.2.2.2

theorem branch_target_sum (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n) (left : ℕ)
    (X : Operator (HybridController.Dimension n)) (E' : HybridController.Observation → Prop) :
    ((branchIndices n (NativeInitialized.windowBits A Ω T E Z)).map fun i =>
      ObservationTransport.referenceAggregate (branchTarget A Ω T E Z n p q i₀ B e left X i) E').sum=
    ObservationTransport.referenceAggregate
      (HybridController.reference A Ω T E Z n p q i₀ B (left+1) X) E' := by
  rw [branch_indices_sum]
  simp only [branchTarget,TrialForest.reset_register_ofFn]
  rw [ReferenceLaw.reset_window_reindex (localPhysicalQubits n)
    (NativeInitialized.windowBits A Ω T E Z) e
    (fun r κ z => ObservationTransport.referenceAggregate
      (ReferenceLaw.continuation A Ω T E Z n p q i₀ B left X r κ z) E')]
  simpa only [ObservationTransport.referenceAggregate,ObservationTransport.predicateSum] using
    (ReferenceLaw.reference_succ_sum A Ω T E Z n p q i₀ B left X
      (fun leaf => if E' (HybridController.referenceObservation leaf) then leaf.quantum else 0)).symm

/-- Complete positive-remaining aggregate law for the FIXED actual controller.
The reference recursion parameter decreases; the original cap tape does not.
No execution, route, word or observation certificate is a caller input. The
budget here is eventual; uniform resource bounds are combined separately. -/
theorem dirty_loop_eventual (A Ω T E Z : BinaryRationalInput)
    (hA : 0<A.value) (hAΩ : A.value<Ω.value) (hE : 0<E.value) (hE1 : E.value ≤ 1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) :
    ∀ (left cap : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
    0<left → TrialReentry.DirtyTrial S (originalFields A Ω T E Z n p q i₀)
      (NativeInitialized.windowBits A Ω T E Z) cap left n →
    EventualLaw B (samplerConfig trialEntry v S X)
      (HybridController.reference A Ω T E Z n p q i₀ B left X) := by
  obtain ⟨D,_hD,hTrial⟩ := TrialForestTrace.trial_forest_execution
  obtain ⟨e,hTrial⟩ := hTrial n
  let w := NativeInitialized.windowBits A Ω T E Z
  let fields := originalFields A Ω T E Z n p q i₀
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro cap v S X hpositive hDirty
    obtain ⟨left,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpositive)
    obtain ⟨initialU,initialPaths,wordU,wordPaths,hInitialGood,hGood,hRun⟩ :=
      hTrial A Ω T E Z hA hAΩ hE hE1 hZ hZ1 p q i₀ B cap (left+1) v S X hDirty
    let paths : BranchIndex → Leaf n := fun i =>
      HybridController.Frontier.appendLeaf (initialPaths i.1 i.2.1 i.2.2.1)
        (wordPaths i.1 i.2.1 i.2.2.1 i.2.2.2)
    let targets := branchTarget A Ω T E Z n p q i₀ B e left X
    let bound := TrialReentry.reentryBudget S n w+D*H^12
    apply compose_frontier_law B (samplerConfig trialEntry v S X) (branchIndices n w)
      paths targets _ bound
    · intro i hi
      simp only [branchIndices,List.mem_flatMap,List.mem_map] at hi
      obtain ⟨resetBits,hreset,bits,hbits,active,_ha,z,_hz,rfl⟩ := hi
      obtain ⟨b,rfl⟩ := TrialInitialization.history_register (localPhysicalQubits n) resetBits hreset
      exact (hGood b bits hbits active z).2.elapsed_le
    · intro fuel hf
      simpa only [branchIndices,List.flatMap_assoc,List.flatMap_map,paths] using hRun fuel hf
    · intro i hi
      simp only [branchIndices,List.mem_flatMap,List.mem_map] at hi
      obtain ⟨resetBits,hreset,bits,hbits,active,_ha,z,_hz,rfl⟩ := hi
      obtain ⟨b,rfl⟩ := TrialInitialization.history_register (localPhysicalQubits n) resetBits hreset
      have hI := hInitialGood b bits hbits active
      have hW := (hGood b bits hbits active z).1.1
      have hFull := (hGood b bits hbits active z).2
      let lead := paths (List.ofFn b,bits,active,z)
      let P := TrialForest.packBase fields w cap (left+1) n
      let r := samplerRound bits active
      let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
      let chronological := NativeChronology.Parser.chronologicalBytes n
        (NativeWord.expectedOps A Ω T E Z n p q i₀ r)
      let Y := (1/(2:ℂ)^(w+1)) • NativeInitialized.initializedBranch
        A Ω T E Z n p q i₀ B r (e b) z X
      let price := HybridController.trialCharge A Ω T E Z n p q i₀ r (e b)
      have hP : TrialReentry.DirtyTrial P fields w cap (left+1) n :=
        TrialForest.pack_base_protected fields w cap (left+1) n
      have hTail : EventualLaw B lead.receipt.last
          (if FineLabel.accept z then [baseLeaf true Y]
            else HybridController.reference A Ω T E Z n p q i₀ B left Y) := by
        rw [hFull.last_eq]
        apply after_trial_eventual B (Readout.finalLocal (wordU (List.ofFn b) bits active) z)
          P Y bits active raw chronological A Ω T E Z p q i₀ fields w cap left z
          (TrialForest.pack_base_fresh fields w cap (left+1) n) (by rfl) hP
        intro hleft nextLocal
        have hNextDirty := TrialBoundary.dirty_trial P bits active raw chronological fields w cap
          (left+1) left n (TrialForest.pack_base_fresh fields w cap (left+1) n) hP
        exact ih left (Nat.lt_succ_self left) cap nextLocal _ Y hleft hNextDirty
      have hObs : ∀ rest : Receipt n,
          HybridController.observation (HybridController.Frontier.appendReceipt lead.receipt rest)=
            trialShift price z (HybridController.observation rest) :=
        actual_prefix_observation _ _ _ _ _ _ _ _ z price hI.2 hW hFull.public_eq
      have hShift := shifted_eventual B lead.receipt price z _ hObs hTail
      have hTarget : targets (List.ofFn b,bits,active,z)=
          (if FineLabel.accept z then [baseLeaf true Y]
            else HybridController.reference A Ω T E Z n p q i₀ B left Y).map
              (referenceShift price z) := by
        simp only [targets,branchTarget,TrialForest.reset_register_ofFn]
        change ReferenceLaw.continuation A Ω T E Z n p q i₀ B left X r (e b) z=_
        unfold ReferenceLaw.continuation
        change (if FineLabel.accept z then [(⟨Y,true,1,price,[z]⟩ : HybridController.ReferenceLeaf n)]
          else (HybridController.reference A Ω T E Z n p q i₀ B left Y).map fun rest =>
            (⟨rest.quantum,rest.accepted,rest.attempts+1,price.add rest.charge,z::rest.labels⟩ :
              HybridController.ReferenceLeaf n))=_
        by_cases hz : FineLabel.accept z <;>
          simp [hz,baseLeaf,referenceShift,HybridController.zeroPublic,HybridController.PublicCharge.add]
      rw [hTarget]
      exact hShift
    · exact branch_target_sum A Ω T E Z n p q i₀ B e left X

/-- A genuinely executed singleton prefix may contain a setupDone note.
Only its effect on the frozen observation must be neutral; the paid classical
charge and complete event prefix remain in every returned receipt. -/
theorem neutral_singleton_eventual {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (ticks : ℕ)
    (c : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (lead : Receipt n) (ys : List (HybridController.ReferenceLeaf n))
    (hRun : HybridController.run lowered B ticks c=[lead])
    (hObservation : ∀ rest : Receipt n,
      HybridController.observation (HybridController.Frontier.appendReceipt lead rest)=
        HybridController.observation rest)
    (hNext : EventualLaw B lead.last ys) : EventualLaw B c ys := by
  obtain ⟨U,hNext⟩ := hNext
  refine ⟨ticks+U,?_⟩
  intro fuel hf E
  rw [HybridController.Frontier.singleton_continuation lowered B ticks c lead hRun fuel (by omega)]
  calc
    _ = ObservationTransport.aggregate (HybridController.run lowered B (fuel-ticks) lead.last) E := by
      simp only [ObservationTransport.aggregate,ObservationTransport.predicateSum,
        List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_congr_left
      intro rest _
      rw [hObservation rest]
      rfl
    _ = _ := hNext (fuel-ticks) (by omega) E

theorem setup_note_eventual {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (ys : List (HybridController.ReferenceLeaf n))
    (hNext : EventualLaw B (samplerConfig trialEntry v S X) ys) :
    EventualLaw B (samplerConfig .setupDone v S X) ys := by
  apply neutral_singleton_eventual B 1 _ (controllerNoteReceipt trialEntry .setupDone v S X)
    ys (setup_done_note B v S X) _ hNext
  intro rest
  change (⟨rest.last.stop,
    HybridController.attempts (.note .setupDone (controllerSnapshot S)::rest.events),
    ⟨0+rest.charge.fair,0+rest.charge.forward,0+rest.charge.backward,
      0+rest.charge.gates,0+rest.charge.measurements⟩,
    HybridController.labelHistory (.note .setupDone (controllerSnapshot S)::rest.events)⟩ :
      HybridController.Observation)=HybridController.observation rest
  simp only [Nat.zero_add]
  rfl

/-- Every original five-field input is parsed and paid for by the fixed
program before the positive-cap induction. This is an eventual operator law
for all matrices, including zero; it does not assume a density, an oracle
description, a supplied word, a width certificate or a caller execution. -/
theorem original_input_eventual (A Ω T E Z : BinaryRationalInput)
    (hA : 0<A.value) (hAΩ : A.value<Ω.value) (hE : 0<E.value) (hE1 : E.value ≤ 1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)) :
    EventualLaw B
      (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X)
      (HybridController.reference A Ω T E Z n p q i₀ B
        (computedRawSchedule A Ω T E Z).value.retryFuel X) := by
  obtain ⟨_C,_hC,hSetup⟩ := setup_hybrid_execution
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
  have hTrial := dirty_loop_eventual A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B
    schedule.retryFuel schedule.retryFuel v S X
    (ReferenceLaw.original_cap_pos A Ω T E Z hZ hZ1) hDirty
  have hDone := setup_note_eventual B v S X _ hTrial
  exact silent_prefix_eventual B _ _ _ ticks ticks _ le_rfl
    (HybridController.Frontier.singleton_continuation lowered B ticks _ _ hRun)
    rfl (NativeDispatch.Trace.no_notes_classical ticks) hDone

/-- The true stable stopped list has every observation fibre prescribed by
the original reference. Raw event order and per-path classical prices are
not replaced by reference data. Uniform H^16 fuel is a separate transport. -/
theorem original_input_stable_observation (A Ω T E Z : BinaryRationalInput)
    (hA : 0<A.value) (hAΩ : A.value<Ω.value) (hE : 0<E.value) (hE1 : E.value ≤ 1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)) :
    ∃ (budget : ℕ) (xs : List (Receipt n)),
      (∀ fuel : ℕ,budget ≤ fuel → HybridController.run lowered B fuel
        (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X)=xs) ∧
      (∀ e∈xs,LoopContinuation.Finished e.last) ∧
      ∀ o : HybridController.Observation,HybridController.outputOperator xs o=
        HybridController.referenceOutput
          (HybridController.reference A Ω T E Z n p q i₀ B
            (computedRawSchedule A Ω T E Z).value.retryFuel X) o := by
  obtain ⟨budget,xs,hStable,hFinished,hLaw⟩ := law_of_stabilizes B _ _
    (original_input_eventual A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B X)
    (LoopTermination.original_input_stabilizes A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B X)
  refine ⟨budget,xs,hStable,hFinished,?_⟩
  intro o
  rw [ReferenceLaw.outputOperator_eq_sum,ReferenceLaw.referenceOutput_eq_sum]
  have hs := hLaw (fun key => key=o)
  simp only [ObservationTransport.aggregate,ObservationTransport.referenceAggregate,
    ObservationTransport.predicateSum] at hs
  refine hs.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro leaf _
  by_cases hObservation : HybridController.referenceObservation leaf=o <;> simp [hObservation]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopObservation
