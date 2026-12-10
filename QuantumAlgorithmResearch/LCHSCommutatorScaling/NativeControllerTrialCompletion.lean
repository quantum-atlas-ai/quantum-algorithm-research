import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReadout
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerNotes
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerContinuation
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialBoundary
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerEventLedger
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Same-path native-word completion through BOTH actual label measurements,
readoutDone and the actual acceptance test. The four branches retain zero
operators. Their endpoints are live cleanup/decrement entries, not fake halts.
All original-input conditions below are internal trial-composition invariants.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialCompletion
open Matrix Turing

open scoped Classical BigOperators

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n
abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

def outcomes : List FineLabel.Outcome :=
  [false,true].flatMap (fun first => [false,true].map (fun second => (first,second)))

theorem outcomes_length : outcomes.length=4 := by decide

def afterOutcome (z : FineLabel.Outcome) : Label :=
  if FineLabel.accept z then terminalEntry true else .decrement .remaining .borrow

def tailReceipt {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (z : FineLabel.Outcome) : Receipt n :=
  ⟨samplerConfig (afterOutcome z) (Readout.finalLocal v z) (Readout.finalStore S)
      ((FineLabel.instrument n).branch z X),
    {classical := 9,measurements := 2},
    [.measure [] z.1,.classical,.measure [true] z.2,.classical,
      .note .readoutDone (controllerSnapshot (Readout.finalStore S)),.classical]⟩

/-- The readoutDone checkpoint and acceptance test are TWO more paid real
instructions. The test reads the two bits stored by the actual readout. -/
theorem readout_test {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (z : FineLabel.Outcome) :
    HybridController.run lowered B 2 (Readout.receipt v S X z).last=
      [⟨(tailReceipt v S X z).last,{classical := 2},
        [.note .readoutDone (controllerSnapshot (Readout.finalStore S)),.classical]⟩] := by
  obtain ⟨_,_,_,_,_,hfirst,hsecond⟩ := Readout.receipt_fields v S X z
  change HybridController.run lowered B (1+1)
    (samplerConfig .readoutDone (Readout.finalLocal v z) (Readout.finalStore S)
      ((FineLabel.instrument n).branch z X))=_
  rw [HybridController.run_add,readout_done_note]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (HybridController.run lowered B 1
    (samplerConfig .testLabels (Readout.finalLocal v z) (Readout.finalStore S)
      ((FineLabel.instrument n).branch z X))).map _=_
  rw [test_labels_result B (Readout.finalLocal v z) (Readout.finalStore S)
    ((FineLabel.instrument n).branch z X) z hfirst hsecond]
  rfl

/-- Six actual instructions, seven paid readout units and two paid checkpoint
and test units. Four leaves occur in the real execution, including at X=0. -/
theorem tail_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0)=[]) :
    HybridController.run lowered B 6 (samplerConfig .label0 v S X)=
      outcomes.map (tailReceipt v S X) := by
  rw [show (6 : ℕ)=4+2 by rfl,HybridController.run_add,Readout.execution B v S X ha]
  have h : ∀ z : FineLabel.Outcome,
      (HybridController.run lowered B 2 (Readout.receipt v S X z).last).map
        (HybridController.Frontier.appendReceipt (Readout.receipt v S X z))=
        [tailReceipt v S X z] := by
    intro z
    rw [readout_test]
    rfl
  simp only [List.flatMap_assoc,List.flatMap_map]
  change [false,true].flatMap (fun first =>
    [false,true].flatMap (fun second =>
      (HybridController.run lowered B 2 (Readout.receipt v S X (first,second)).last).map
        (HybridController.Frontier.appendReceipt (Readout.receipt v S X (first,second)))))=_
  simp only [h]
  rfl

theorem tail_fields {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (z : FineLabel.Outcome) :
    (tailReceipt v S X z).last=
      samplerConfig (afterOutcome z) (Readout.finalLocal v z) (Readout.finalStore S)
        ((FineLabel.instrument n).branch z X) ∧
    (tailReceipt v S X z).charge.classical=9 ∧
    (tailReceipt v S X z).charge.public=⟨0,0,0,0,2⟩ ∧
    HybridController.measurementEvents (tailReceipt v S X z).events=[([],z.1),([true],z.2)] ∧
    HybridController.requestRecords (tailReceipt v S X z).events=[] ∧
    (tailReceipt v S X z).last.stop=.running := by
  simp [tailReceipt,HybridController.Charge.public,HybridController.measurementEvents,
    HybridController.requestRecords,samplerConfig]

theorem tail_continuation {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0)=[]) (fuel : ℕ) (hf : 6 ≤ fuel) :
    HybridController.run lowered B fuel (samplerConfig .label0 v S X)=
      outcomes.flatMap (fun z =>
        (HybridController.run lowered B (fuel-6) (tailReceipt v S X z).last).map
          (HybridController.Frontier.appendReceipt (tailReceipt v S X z))) := by
  conv_lhs => rw [show fuel=6+(fuel-6) by omega]
  rw [HybridController.run_add,tail_execution B v S X ha]
  simp only [List.flatMap_map]
  rfl

def completionLeaf {n : ℕ} (wordTicks : ℕ) (wordReceipt : Receipt n)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (z : FineLabel.Outcome) : Leaf n :=
  ⟨wordTicks+6,HybridController.Frontier.appendReceipt wordReceipt (tailReceipt v S X z)⟩

/-- Reusable actual-run assembler, used below with the CLOSED original-input
word theorem. Its elapsed time is the same witnessed word duration plus six;
no live label is padded to synchronize distinct sampled words. -/
theorem word_tail_run {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (first : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (wordTicks : ℕ) (wordReceipt : Receipt n) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n))
    (hWord : HybridController.run lowered B wordTicks first=[wordReceipt])
    (hLast : wordReceipt.last=samplerConfig .label0 v S X) (ha : S (.operand 0)=[]) :
    HybridController.run lowered B (wordTicks+6) first=
      outcomes.map (fun z => (completionLeaf wordTicks wordReceipt v S X z).receipt) := by
  rw [HybridController.run_add,hWord]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hLast]
  rw [tail_execution B v S X ha,List.map_map]
  rfl

theorem word_tail_continuation {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (first : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (wordTicks : ℕ) (wordReceipt : Receipt n) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n))
    (hWord : HybridController.run lowered B wordTicks first=[wordReceipt])
    (hLast : wordReceipt.last=samplerConfig .label0 v S X) (ha : S (.operand 0)=[]) :
    ∀ fuel : ℕ,wordTicks+6 ≤ fuel →
    HybridController.run lowered B fuel first=
      outcomes.flatMap (fun z => HybridController.Frontier.resume lowered B fuel
        (completionLeaf wordTicks wordReceipt v S X z)) := by
  intro fuel hFuel
  rw [HybridController.Frontier.singleton_continuation lowered B wordTicks first wordReceipt
    hWord fuel (by omega),hLast,tail_continuation B v S X ha (fuel-wordTicks) (by omega)]
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro z _
  simp only [HybridController.Frontier.resume,completionLeaf,Nat.sub_sub]
  congr 1
  funext rest
  exact (HybridController.Frontier.appendReceipt_assoc wordReceipt (tailReceipt v S X z) rest).symm

def wordCharge (price : ℕ) (charge : HybridController.Charge) : HybridController.Charge :=
  ({classical := price} : HybridController.Charge).add
    (({classical := 1} : HybridController.Charge).add charge)

def wordEvents (ticks : ℕ) (post : Store) (events : List HybridController.Event) :
    List HybridController.Event :=
  List.replicate ticks .classical++([.note .wordReady (controllerSnapshot post)]++events)

def wordReceipt {n : ℕ} (price ticks : ℕ) (post : Store) (v : Local)
    (X : Operator (HybridController.Dimension n)) (charge : HybridController.Charge)
    (events : List HybridController.Event) : Receipt n :=
  ⟨samplerConfig .label0 v (dispatchClearedStore post) X,
    wordCharge price charge,wordEvents ticks post events⟩

theorem word_charge_public (price : ℕ) (charge : HybridController.Charge) :
    (wordCharge price charge).public=charge.public := by
  cases charge
  simp [wordCharge,HybridController.Charge.add,HybridController.Charge.public]

theorem word_requests (ticks : ℕ) (post : Store) (events : List HybridController.Event) :
    HybridController.requestRecords (wordEvents ticks post events)=
      HybridController.requestRecords events := by
  rw [wordEvents,Mask.requests_append,Mask.requests_classical]
  rfl

theorem measurement_events_append (left right : List HybridController.Event) :
    HybridController.measurementEvents (left++right)=
      HybridController.measurementEvents left++HybridController.measurementEvents right := by
  exact List.filterMap_append

private theorem elapsed_bound (p d C W : ℕ) (hp : p ≤ C) (hd : d ≤ 64*W) :
    (p+(d+2))+6 ≤ C+64*W+8 := by omega

private theorem classical_bound (p c C D : ℕ) (h : p+1+c ≤ C+D+2) :
    p+(1+c)+9 ≤ C+D+11 := by omega

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

/-- Closed original-input consumer from ONE actual sampler pack state.
The same concrete word receipt supplies all four successors. The incoming
operator is arbitrary, so zero-mass histories and each exact FineLabel branch
are retained without normalization or a new success premise.

The classical bound is the actual source price plus dispatcher price plus
nine readout units. The immutable cap and all off-cleanup tapes remain those
of the entry frame, as recorded by the independent TrialBoundary theorem. -/
theorem sampled_pack_completion :
    ∃ nativeC parserC : ℕ,0<nativeC ∧ 0<parserC ∧
    ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value ≤ 1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store)
      (X : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool),
    TrialWord.Metadata A Ω T E Z n p q i₀ S → TrialWord.WorkFresh S →
    let rounds := samplerRound bits active
    let pack := TrialWord.sampledStore S bits active
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
    let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ rounds
    let output := NativeChronology.Parser.chronologicalBytes n ops
    let post := WordPipeline.wordPost pack raw output
    let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ rounds
    let cost := WordPipeline.wordCost nativeC parserC
      (WordPipeline.originalParameters A Ω T E Z n p q i₀ rounds) H raw output
    let W := 1+output.length+NativeDispatch.portsTicks (fun i => post (.operand i))
    let tokens := NativeInitialized.emittedSteps A Ω T E Z n p q i₀ rounds
    let Q := NativeInitialized.cpFold n B tokens (TrialWord.sampledQuantum n X bits)
    ∃ (prefixTicks dispatchTicks : ℕ) (readyLocal finalLocal : Local)
      (charge : HybridController.Charge) (events : List HybridController.Event)
      (paths : FineLabel.Outcome → Leaf n),
      prefixTicks ≤ cost ∧ 0<dispatchTicks ∧ dispatchTicks ≤ 64*W ∧
      (∀ z,
        (paths z).elapsed=(prefixTicks+(dispatchTicks+2))+6 ∧
        (paths z).receipt.last=
          samplerConfig (afterOutcome z) (Readout.finalLocal finalLocal z)
            (TrialBoundary.afterTrial S bits active raw output)
            ((FineLabel.instrument n).branch z Q) ∧
        (paths z).receipt.charge.public=
          ⟨0,NativeInitialized.forwardCalls tokens,NativeInitialized.backwardCalls tokens,
            adjointGateCount tokens,2⟩ ∧
        (paths z).receipt.charge.classical=
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource prefixTicks
            (sourceConfig (.pack 5 (.copy false .emit)) (TrialWord.packLocal v) pack)+
              (1+charge.classical)+9 ∧
        (paths z).receipt.events=wordEvents prefixTicks post events++
          (tailReceipt finalLocal (dispatchClearedStore post) Q z).events ∧
        HybridController.requestRecords (paths z).receipt.events=ops.reverse ∧
        HybridController.measurementEvents (paths z).receipt.events=[([],z.1),([true],z.2)] ∧
        (paths z).elapsed ≤ cost+64*W+8 ∧
        (paths z).receipt.charge.classical ≤ cost+
          NativeDispatch.dispatchResourceCoefficient (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeDispatch.paidProgram)*W^2+11) ∧
      HybridController.run lowered B ((prefixTicks+(dispatchTicks+2))+6)
        (samplingPackConfig v S X bits active)=outcomes.map (fun z => (paths z).receipt) ∧
      (∀ fuel : ℕ,cost+64*W+8 ≤ fuel →
        HybridController.run lowered B fuel (samplingPackConfig v S X bits active)=
          outcomes.flatMap (fun z => HybridController.Frontier.resume lowered B fuel (paths z))) ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram dispatchTicks
        ⟨some (.boot .emit),readyLocal,NativeDispatch.bodyStore output.reverse n.bits [] [] []
          (fun i => post (.operand i))⟩+1 ∧
      (∀ bank,bank ∉ trialCleanup →
        TrialBoundary.afterTrial S bits active raw output bank=S bank) := by
  obtain ⟨nativeC,parserC,hn,hp,hWord⟩ := TrialWord.sampled_word_execution
  refine ⟨nativeC,parserC,hn,hp,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B v S X bits active hMetadata hFresh
  dsimp only
  let rounds := samplerRound bits active
  let pack := TrialWord.sampledStore S bits active
  let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
  let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ rounds
  let output := NativeChronology.Parser.chronologicalBytes n ops
  let post := WordPipeline.wordPost pack raw output
  let tokens := NativeInitialized.emittedSteps A Ω T E Z n p q i₀ rounds
  let Q := NativeInitialized.cpFold n B tokens (TrialWord.sampledQuantum n X bits)
  obtain ⟨prefixTicks,dispatchTicks,readyLocal,finalLocal,charge,events,
    hPrefixTicks,hPositive,hDispatchTicks,_hSource,hPublic,hTrace,hRun,hClock,hPrice,
    _hPrefixHeight,_hDispatchHeight,_hLegal,_hOutside,_hStored⟩ :=
    hWord A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B v S X bits active hMetadata hFresh
  let price := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource prefixTicks
    (sourceConfig (.pack 5 (.copy false .emit)) (TrialWord.packLocal v) pack)
  let wordTicks := prefixTicks+(dispatchTicks+2)
  let wordPaid : Receipt n := wordReceipt price prefixTicks post finalLocal Q charge events
  let paths : FineLabel.Outcome → Leaf n :=
    completionLeaf wordTicks wordPaid finalLocal (dispatchClearedStore post) Q
  have hWordRun : HybridController.run lowered B wordTicks
      (samplingPackConfig v S X bits active)=[wordPaid] := hRun
  have hLast : wordPaid.last=
      samplerConfig .label0 finalLocal (dispatchClearedStore post) Q := rfl
  have hAddress : dispatchClearedStore post (.operand 0)=[] := rfl
  have hExact := word_tail_run B (samplingPackConfig v S X bits active) wordTicks wordPaid
    finalLocal (dispatchClearedStore post) Q hWordRun hLast hAddress
  have hContinue := word_tail_continuation B (samplingPackConfig v S X bits active)
    wordTicks wordPaid finalLocal (dispatchClearedStore post) Q hWordRun hLast hAddress
  have hWordMeasurements : wordPaid.charge.measurements=0 := by
    exact congrArg HybridController.PublicCharge.measurements
      ((word_charge_public price charge).trans
        (hPublic.trans (NativeDispatch.wordPublicCharge_counts n ops.reverse)))
  have hNoWordMeasurements : HybridController.measurementEvents wordPaid.events=[] :=
    HybridController.EventLedger.no_measurements_of_zero lowered B wordTicks
      (samplingPackConfig v S X bits active) wordPaid
      (by rw [hWordRun]; exact List.mem_singleton_self _) hWordMeasurements
  refine ⟨prefixTicks,dispatchTicks,readyLocal,finalLocal,charge,events,paths,
    hPrefixTicks,hPositive,hDispatchTicks,?_,hExact,?_,hClock,?_⟩
  · intro z
    refine ⟨rfl,rfl,?_,rfl,rfl,?_,?_,?_,?_⟩
    · change (wordCharge price charge).public.add ⟨0,0,0,0,2⟩=_
      rw [word_charge_public,hPublic,NativeDispatch.wordPublicCharge_counts]
      simp only [HybridController.PublicCharge.add,Nat.add_zero,Nat.zero_add]
      rw [TrialWord.decoded_steps]
    · change HybridController.requestRecords (wordEvents prefixTicks post events++
        (tailReceipt finalLocal (dispatchClearedStore post) Q z).events)=_
      rw [Mask.requests_append,word_requests,(tail_fields finalLocal (dispatchClearedStore post) Q z).2.2.2.2.1]
      exact (List.append_nil _).trans hTrace
    · change HybridController.measurementEvents (wordPaid.events++
        (tailReceipt finalLocal (dispatchClearedStore post) Q z).events)=_
      rw [measurement_events_append,hNoWordMeasurements,List.nil_append]
      exact (tail_fields finalLocal (dispatchClearedStore post) Q z).2.2.2.1
    · exact elapsed_bound _ _ _ _ hPrefixTicks hDispatchTicks
    · change price+(1+charge.classical)+9 ≤ _
      exact classical_bound _ _ _ _ hPrice
  · intro fuel hFuel
    apply hContinue
    exact (elapsed_bound _ _ _ _ hPrefixTicks hDispatchTicks).trans hFuel
  · intro bank hb
    exact TrialBoundary.protected_outside S bits active raw output hFresh bank hb

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialCompletion
