import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerDispatchTrace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerEventLedger
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Same-run event support of the closed, original-input native word stage.
The existing actual producer/parser and paid dispatcher are composed again only
at their public boundaries, retaining the paid source witness that the older
word interface did not export. No event property is inferred from a time bound.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialTrace
open Matrix Turing

open TrialWord
open scoped Classical BigOperators

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

private theorem dispatch_clock_bound (c d : ℕ) (h : c ≤ d+1) : 1+c ≤ d+2 := by omega

/-- The existing real paid dispatch run gives its own NoNotes witness. The
zero-measurement fact is reconstructed from this same run's public ledger.
The wordReady note is retained separately, rather than wrongly excluded. -/
theorem ready_to_readout (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (S : Store) (raw : Bits) (ops : List NativeWord.Opcode) (v : Local)
    (X : Operator (HybridController.Dimension n))
    (hd : S .dimension = n.bits) (hf : ∀ b,S (.dispatch b) = []) :
    let output := NativeChronology.Parser.chronologicalBytes n ops
    let post := WordPipeline.wordPost S raw output
    let W := 1+output.length+NativeDispatch.portsTicks (fun i => post (.operand i))
    ∃ (ticks : ℕ) (u : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      0 < ticks ∧ ticks ≤ 64*W ∧
      charge.public = NativeDispatch.wordPublicCharge ops.reverse ∧
      HybridController.requestRecords events = ops.reverse ∧
      HybridController.run lowered B (ticks+2) (samplerConfig .wordReady v post X) =
        [⟨samplerConfig .label0 u (dispatchClearedStore post)
          (NativeInitialized.cpFold n B (ops.reverse.map (NativeWord.denoteOpcode n)) X),
          ({classical := 1} : HybridController.Charge).add charge,
          [.note .wordReady (controllerSnapshot post)]++events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore output.reverse n.bits [] [] []
          (fun i => post (.operand i))⟩ =
        some ⟨some .done,u,NativeDispatch.bodyStore output.reverse n.bits [] [] [] (fun _ => [])⟩ ∧
      charge.classical = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram ticks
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
      (∀ bank,(∀ i,bank ≠ .operand i) → dispatchClearedStore post bank = post bank) ∧
      HybridController.storedBits
        (samplerConfig .label0 u (dispatchClearedStore post)
          (NativeInitialized.cpFold n B (ops.reverse.map (NativeWord.denoteOpcode n)) X)).classical ≤
        HybridController.storedBits (samplerConfig .wordReady v post X).classical ∧
      NativeDispatch.Trace.NoNotes events ∧
      HybridController.measurementEvents events = [] := by
  dsimp only
  let output := NativeChronology.Parser.chronologicalBytes n ops
  let post := WordPipeline.wordPost S raw output
  have hSelected := word_post_selected S raw n ops hd hf
  obtain ⟨ticks,u,charge,events,ht,hTicks,hPublic,hTrace,hRun,hPaid,hClock,
    hCost,hHeight,hLegal,hOutside,hStored⟩ :=
    dispatch_from_actual_store n B post ops.reverse v X hSelected
  have hNoNotes : NativeDispatch.Trace.NoNotes events :=
    DispatchTrace.actual_dispatch_no_notes n B post ops.reverse v X ticks u _
      hSelected hPaid hRun
  have hMeasures : charge.measurements = 0 := by
    have he := congrArg HybridController.PublicCharge.measurements hPublic
    rw [NativeDispatch.wordPublicCharge_counts n ops.reverse] at he
    exact he
  have hNoMeasurements : HybridController.measurementEvents events = [] := by
    apply HybridController.EventLedger.no_measurements_of_zero lowered B (ticks+1)
      (dispatchActualConfiguration n (.dispatch (.boot .emit)) v post X)
      ⟨dispatchActualConfiguration n .label0 u (dispatchClearedStore post)
        (NativeDispatch.wordAction n B ops.reverse X),charge,events⟩
    · rw [hRun]
      exact List.mem_singleton_self _
    · exact hMeasures
  have hRun' : HybridController.run lowered B (ticks+1)
      (samplerConfig (.dispatch (.boot .emit)) v post X) =
      [⟨samplerConfig .label0 u (dispatchClearedStore post)
        (NativeInitialized.cpFold n B (ops.reverse.map (NativeWord.denoteOpcode n)) X),
        charge,events⟩] := by
    simpa only [dispatch_actual_is_sampler,NativeDispatch.wordAction_eq_cpFold] using hRun
  refine ⟨ticks,u,charge,events,ht,?_,hPublic,hTrace,?_,?_,?_,?_,?_,?_,hOutside,?_,
    hNoNotes,hNoMeasurements⟩
  · simpa only [post,output,chronological_bytes] using hTicks
  · rw [show ticks+2 = 1+(ticks+1) by omega,HybridController.run_add,word_ready_note]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B (ticks+1)
      (samplerConfig (.dispatch (.boot .emit)) v post X)).map _ = _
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

private theorem add_clock_bounds (a b c d : ℕ) (ha : a ≤ b) (hc : 1+c ≤ d+2) :
    a+1+c ≤ b+d+2 := by omega

/-- The complete old sampled-word endpoint, strengthened on the SAME selected
actual run by absence of hidden checkpoint notes and measurement events in
its dispatched segment. All generated-word and actual source properties are
retained. No paid trajectory or event-support certificate is a new premise. -/
theorem sampled_word_execution :
    ∃ nativeC parserC : ℕ,0 < nativeC ∧ 0 < parserC ∧
    ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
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
      prefixTicks ≤ wordCost ∧ 0 < dispatchTicks ∧ dispatchTicks ≤ 64*W ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource prefixTicks
        (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack) =
          some (sourceConfig .wordReady readyLocal post) ∧
      charge.public = NativeDispatch.wordPublicCharge ops.reverse ∧
      HybridController.requestRecords events = ops.reverse ∧
      HybridController.run lowered B (prefixTicks+(dispatchTicks+2))
        (samplingPackConfig v S X bits active) =
        [⟨samplerConfig .label0 finalLocal (dispatchClearedStore post)
          (NativeInitialized.cpFold n B
            (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ rounds)
            (sampledQuantum n X bits)),
          ({classical := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource prefixTicks
            (sourceConfig (.pack 5 (.copy false .emit)) (packLocal v) pack))} :
            HybridController.Charge).add (({classical := 1} : HybridController.Charge).add charge),
          List.replicate prefixTicks .classical++
            ([.note .wordReady (controllerSnapshot post)]++events)⟩] ∧
      charge.classical = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram dispatchTicks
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
      (∀ bank,(∀ i,bank ≠ .operand i) → dispatchClearedStore post bank = post bank) ∧
      HybridController.storedBits
        (samplerConfig .label0 finalLocal (dispatchClearedStore post)
          (NativeInitialized.cpFold n B
            (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ rounds)
            (sampledQuantum n X bits))).classical ≤
        HybridController.storedBits (samplerConfig .wordReady readyLocal post
          (sampledQuantum n X bits)).classical ∧
      NativeDispatch.Trace.NoNotes events ∧
      HybridController.measurementEvents events = [] := by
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
  obtain ⟨dispatchTicks,finalLocal,charge,events,hd,hdt,hPub,hTrace,hRun,_hPaid,hDispatchClock,
    hCost,hHeight,hLegal,hOutside,hStored,hNoNotes,hNoMeasurements⟩ :=
    ready_to_readout n B P raw ops readyLocal Y hM.dimension hF.dispatch
  have hGenerated := NativeWord.generated_semantics A Ω T E Z ha haw n p q i₀ rounds
  have hOps : NativeWord.Legal n ops := hGenerated.2.1
  refine ⟨prefixTicks,dispatchTicks,readyLocal,finalLocal,charge,events,
    hTicks,hd,hdt,hSource,hPub,hTrace,?_,hDispatchClock,?_,?_,hHeight,
    hLegal hOps,hOutside,?_,hNoNotes,hNoMeasurements⟩
  · rw [HybridController.run_add,hPrefix]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B (dispatchTicks+2)
      (samplerConfig .wordReady readyLocal post Y)).map _ = _
    rw [hRun]
    simp only [List.map_cons,List.map_nil]
    rw [decoded_steps]
    rfl
  · exact add_clock_bounds _ _ _ _ hClock hCost
  · have hh := paid_source_height prefixTicks _ _ hSource
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hClock) _)
  · simpa only [decoded_steps] using hStored

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialTrace
