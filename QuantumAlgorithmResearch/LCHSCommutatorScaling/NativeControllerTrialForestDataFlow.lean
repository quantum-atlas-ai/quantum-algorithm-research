import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialForest
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerInitializationTrace
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Dataflow-preserving companion of the complete actual trial forest.
The exact request-record identity is retained from the SAME word receipt.
Neither an independently selected trace nor a supplied parsed-word certificate
is substituted for the actual dispatcher run.
The existing real word witness supplies BOTH its events and its legality;
the enhanced actual initialization witness supplies its unique trialBegin.
No independently selected receipt or caller trace certificate is substituted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialForestDataFlow
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open TrialForest
open scoped Classical BigOperators

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

def WordGood (n : ℕ) (post : Store) (Q : Operator (HybridController.Dimension n))
    (ops : List NativeWord.Opcode) (u : Local) (bound : ℕ)
    (z : FineLabel.Outcome) (path : Leaf n) : Prop :=
  TrialForest.WordGood n post Q ops u bound z path ∧
    HybridController.legalEvents n path.receipt.events ∧
    ∃ (prefixTicks : ℕ) (events : List HybridController.Event),
      NativeDispatch.Trace.NoNotes events ∧ HybridController.measurementEvents events=[] ∧
      HybridController.requestRecords events=ops.reverse ∧
      path.receipt.events=TrialCompletion.wordEvents prefixTicks post events++
        (TrialCompletion.tailReceipt u (dispatchClearedStore post) Q z).events

theorem word_events_legal (n ticks : ℕ) (post : Store) (events : List HybridController.Event)
    (h : HybridController.legalEvents n events) :
    HybridController.legalEvents n (TrialCompletion.wordEvents ticks post events) := by
  apply InitializationTrace.legal_append n _ _ (InitializationTrace.safe_classical n ticks).2
  apply InitializationTrace.legal_append n _ _ ?_ h
  intro e he
  have heq := List.mem_singleton.mp he
  subst e
  trivial

theorem tail_legal {n : ℕ} (v : Local) (S : Store)
    (Q : Operator (HybridController.Dimension n)) (z : FineLabel.Outcome) :
    HybridController.legalEvents n (TrialCompletion.tailReceipt v S Q z).events := by
  intro e he
  simp only [TrialCompletion.tailReceipt,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · constructor
    · rfl
    · change 0<localPhysicalQubits n
      unfold localPhysicalQubits
      omega
  · trivial
  · constructor
    · decide
    · change 1<localPhysicalQubits n
      unfold localPhysicalQubits
      omega
  · trivial
  · trivial
  · trivial

/-- Legality of the concatenated SAME actual initialization/word leaf. -/
theorem append_path_legal (n : ℕ) (S : Store) (initial word : Leaf n)
    (hi : InitializationTrace.OneBegin n S initial.receipt.events)
    (hw : HybridController.legalEvents n word.receipt.events) :
    HybridController.legalEvents n
      (HybridController.Frontier.appendLeaf initial word).receipt.events :=
  InitializationTrace.legal_append n _ _ hi.1 hw

private theorem word_elapsed_bound (p d c W : ℕ) (hp : p ≤ c) (hd : d ≤ 64*W) :
    (p+(d+2))+6 ≤ c+64*W+8 := by omega

private theorem word_classical_bound (p d c W : ℕ) (h : p+1+d ≤ c+W+2) :
    p+(1+d)+9 ≤ c+W+11 := by omega

/-- The closed original-input word stage, with its own actual singleton
receipt and the genuine four-way continuation. The only base store used here
is the store already constructed by retry/reset/mask/sampling. -/
theorem word_completion :
    ∃ D : ℕ,0<D ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value ≤ 1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (w cap left : ℕ)
      (B : Matrix (Reg n) (Reg n) ℂ) (v : Local)
      (Y : Operator (HybridController.Dimension n)) (bits : Bits) (active : Bool),
    bits.length=w →
    let r := samplerRound bits active
    let P := packBase (originalFields A Ω T E Z n p q i₀) w cap left n
    let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
    let chronological := NativeChronology.Parser.chronologicalBytes n ops
    let post := WordPipeline.wordPost (TrialWord.sampledStore P bits active) raw chronological
    let Q := NativeInitialized.cpFold n B (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ r)
      (TrialWord.sampledQuantum n Y bits)
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
    ∃ (u : Local) (paths : FineLabel.Outcome → Leaf n),
      (∀ z,WordGood n post Q ops u (D*H^12) z (paths z)) ∧
      ∀ fuel : ℕ,D*H^12 ≤ fuel →
      HybridController.run lowered B fuel (samplingPackConfig v P Y bits active)=
        TrialCompletion.outcomes.flatMap (fun z => HybridController.Frontier.resume lowered B fuel (paths z)) := by
  obtain ⟨nativeC,parserC,hn,hp,hWord⟩ := TrialTrace.sampled_word_execution
  obtain ⟨D,hD,hBudget⟩ := word_stage_uniform nativeC parserC
  refine ⟨D,hD,?_⟩
  intro A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ w cap left B v Y bits active hlen
  dsimp only
  let r := samplerRound bits active
  let P := packBase (originalFields A Ω T E Z n p q i₀) w cap left n
  let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
  let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
  let chronological := NativeChronology.Parser.chronologicalBytes n ops
  let post := WordPipeline.wordPost (TrialWord.sampledStore P bits active) raw chronological
  let Q := NativeInitialized.cpFold n B (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ r)
    (TrialWord.sampledQuantum n Y bits)
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  let cost := WordPipeline.wordCost nativeC parserC
    (WordPipeline.originalParameters A Ω T E Z n p q i₀ r)
    (NativeWord.budgetParameter A Ω T E Z n p q i₀ r) raw chronological
  let W := 1+chronological.length+NativeDispatch.portsTicks (fun i => post (.operand i))
  obtain ⟨prefixTicks,dispatchTicks,readyLocal,u,charge,events,
    hPrefix,hPositive,hDispatch,_hSource,hPublic,hRequests,hRun,_hClock,hPrice,
    _hPrefixHeight,_hDispatchHeight,hLegal,_hOutside,_hStored,hNoNotes,hNoMeasurements⟩ :=
    hWord A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B v P Y bits active
      (pack_base_metadata A Ω T E Z n p q i₀ w cap left)
      (pack_base_fresh _ w cap left n)
  have hBudget' := hBudget A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀
    w cap left bits active hlen
  change cost+64*W+8 ≤ D*H^12 ∧ cost+dispatchCoefficient*W^2+11 ≤ D*H^12 at hBudget'
  let price := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource prefixTicks
    (sourceConfig (.pack 5 (.copy false .emit)) (TrialWord.packLocal v)
      (TrialWord.sampledStore P bits active))
  let ticks := prefixTicks+(dispatchTicks+2)
  let paid : Receipt n := TrialCompletion.wordReceipt price prefixTicks post u Q charge events
  let paths := TrialCompletion.completionLeaf ticks paid u (dispatchClearedStore post) Q
  have hPaid : HybridController.run lowered B ticks
      (samplingPackConfig v P Y bits active)=[paid] := hRun
  have hLast : paid.last=samplerConfig .label0 u (dispatchClearedStore post) Q := rfl
  have hAddress : dispatchClearedStore post (.operand 0)=[] := rfl
  have ht : ticks+6 ≤ D*H^12 :=
    (word_elapsed_bound prefixTicks dispatchTicks cost W hPrefix hDispatch).trans hBudget'.1
  have hc : price+(1+charge.classical)+9 ≤ D*H^12 :=
    (word_classical_bound price charge.classical cost (dispatchCoefficient*W^2) hPrice).trans hBudget'.2
  have hPaidMeasures : paid.charge.measurements=0 := by
    exact congrArg HybridController.PublicCharge.measurements
      ((TrialCompletion.word_charge_public price charge).trans
        (hPublic.trans (NativeDispatch.wordPublicCharge_counts n ops.reverse)))
  have hEmptyMeasures : HybridController.measurementEvents paid.events=[] :=
    HybridController.EventLedger.no_measurements_of_zero lowered B ticks
      (samplingPackConfig v P Y bits active) paid
      (by rw [hPaid]; exact List.mem_singleton_self _) hPaidMeasures
  refine ⟨u,paths,?_,?_⟩
  · intro z
    refine ⟨?_,?_,?_⟩
    · constructor
      · rfl
      · change (TrialCompletion.wordCharge price charge).public.add ⟨0,0,0,0,2⟩=_
        rw [TrialCompletion.word_charge_public,hPublic]
      · exact ⟨prefixTicks,events,hNoNotes,hNoMeasurements,rfl⟩
      · change HybridController.measurementEvents
          (paid.events++(TrialCompletion.tailReceipt u (dispatchClearedStore post) Q z).events)=_
        rw [TrialCompletion.measurement_events_append,hEmptyMeasures,List.nil_append]
        exact (TrialCompletion.tail_fields u (dispatchClearedStore post) Q z).2.2.2.1
      · exact ht
      · exact hc
    · change HybridController.legalEvents n
        (paid.events++(TrialCompletion.tailReceipt u (dispatchClearedStore post) Q z).events)
      exact InitializationTrace.legal_append n _ _
        (word_events_legal n prefixTicks post events hLegal)
        (tail_legal u (dispatchClearedStore post) Q z)
    · exact ⟨prefixTicks,events,hNoNotes,hNoMeasurements,hRequests,rfl⟩
  · intro fuel hfuel
    exact TrialCompletion.word_tail_continuation B (samplingPackConfig v P Y bits active)
      ticks paid u (dispatchClearedStore post) Q hPaid hLast hAddress fuel (ht.trans hfuel)


/-- Closed dirty-entry forest, in the actual reset-first order. Every live
leaf resumes with its own remaining fuel. The register equivalence is fixed
before all raw input descriptions, unknown preparation matrices and X. -/
theorem trial_forest_execution :
    ∃ D : ℕ,0<D ∧ ∀ n : ℕ,
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value ≤ 1 →
    0<Z.value → Z.value<1 →
    ∀ (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
      (cap left : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
    TrialReentry.DirtyTrial S (originalFields A Ω T E Z n p q i₀)
      (NativeInitialized.windowBits A Ω T E Z) cap left n →
    let w := NativeInitialized.windowBits A Ω T E Z
    let fields := originalFields A Ω T E Z n p q i₀
    let R := TrialReentry.retryFrame fields w cap left n
    let P := packBase fields w cap left n
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
    let stageBudget := TrialReentry.reentryBudget S n w+D*H^12
    ∃ (initialU : Bits → Local) (initialPaths : Bits → Bits → Bool → Leaf n)
      (wordU : Bits → Bits → Bool → Local)
      (wordPaths : Bits → Bits → Bool → FineLabel.Outcome → Leaf n),
    let paths := fun resetBits bits active z =>
      HybridController.Frontier.appendLeaf (initialPaths resetBits bits active)
        (wordPaths resetBits bits active z)
    (∀ (b : Reg (localPhysicalQubits n)) (bits : Bits),bits ∈ SamplerTree.histories w →
      ∀ active,TrialReinitialization.Good n e R w i₀ (initialU (List.ofFn b)) X b bits active
        (TrialReentry.reentryBudget S n w) (initialPaths (List.ofFn b) bits active) ∧
        InitializationTrace.OneBegin n R (initialPaths (List.ofFn b) bits active).receipt.events) ∧
    (∀ (b : Reg (localPhysicalQubits n)) (bits : Bits),bits ∈ SamplerTree.histories w →
      ∀ (active : Bool) (z : FineLabel.Outcome),
      let r := samplerRound bits active
      let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
      let post := WordPipeline.wordPost (TrialWord.sampledStore P bits active)
        (NativeWord.expectedOutput A Ω T E Z n p q i₀ r)
        (NativeChronology.Parser.chronologicalBytes n ops)
      let Y := conjBranch (NativeInitialized.sourceMask n i₀)
        ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X)
      let Q := NativeInitialized.cpFold n B (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ r)
        (TrialWord.sampledQuantum n Y bits)
      WordGood n post Q ops (wordU (List.ofFn b) bits active) (D*H^12) z
        (wordPaths (List.ofFn b) bits active z) ∧
      Good A Ω T E Z n p q i₀ B e cap left X b bits active
        (wordU (List.ofFn b) bits active) z stageBudget (paths (List.ofFn b) bits active z)) ∧
    ∀ fuel : ℕ,stageBudget ≤ fuel →
    HybridController.run lowered B fuel (samplerConfig trialEntry v S X)=
      (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun resetBits =>
        (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
          TrialCompletion.outcomes.flatMap (fun z =>
            HybridController.Frontier.resume lowered B fuel (paths resetBits bits active z))))) := by
  obtain ⟨D,hD,hWord⟩ := word_completion
  refine ⟨D,hD,?_⟩
  intro n
  obtain ⟨e,hInitial⟩ := InitializationTrace.reinitialization_execution n
  refine ⟨e,?_⟩
  intro A Ω T E Z hA hAΩ hE hE1 hZ hZ1 p q i₀ B cap left v S X hDirty
  dsimp only
  let w := NativeInitialized.windowBits A Ω T E Z
  let fields := originalFields A Ω T E Z n p q i₀
  let R := TrialReentry.retryFrame fields w cap left n
  let P := packBase fields w cap left n
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  let I := TrialReentry.reentryBudget S n w
  let Y := fun resetBits => conjBranch (NativeInitialized.sourceMask n i₀)
    ((wireResetInstrument (localPhysicalQubits n)).branch
      (e (resetRegister (localPhysicalQubits n) resetBits)) X)
  obtain ⟨initialU,initialPaths,hInitialGood,hInitialContinue⟩ :=
    hInitial B fields w cap left i₀ v S X rfl hDirty
  have completions : ∀ (resetBits bits : Bits) (active : Bool),
      ∃ (u : Local) (paths : FineLabel.Outcome → Leaf n),bits.length=w →
      let r := samplerRound bits active
      let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
      let post := WordPipeline.wordPost (TrialWord.sampledStore P bits active)
        (NativeWord.expectedOutput A Ω T E Z n p q i₀ r)
        (NativeChronology.Parser.chronologicalBytes n ops)
      let Q := NativeInitialized.cpFold n B (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ r)
        (TrialWord.sampledQuantum n (Y resetBits) bits)
      (∀ z,WordGood n post Q ops u (D*H^12) z (paths z)) ∧
      ∀ fuel : ℕ,D*H^12 ≤ fuel →
      HybridController.run lowered B fuel (samplingPackConfig (initialU resetBits) P (Y resetBits) bits active)=
        TrialCompletion.outcomes.flatMap (fun z => HybridController.Frontier.resume lowered B fuel (paths z)) := by
    intro resetBits bits active
    by_cases hlen : bits.length=w
    · obtain ⟨u,paths,hGood,hContinue⟩ :=
        hWord A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ w cap left B
          (initialU resetBits) (Y resetBits) bits active hlen
      exact ⟨u,paths,fun _ => ⟨hGood,hContinue⟩⟩
    · exact ⟨v,fun _ => initialPaths resetBits bits active,fun h => (hlen h).elim⟩
  choose wordU wordPaths hCompletion using completions
  let paths := fun resetBits bits active z =>
    HybridController.Frontier.appendLeaf (initialPaths resetBits bits active)
      (wordPaths resetBits bits active z)
  refine ⟨initialU,initialPaths,wordU,wordPaths,hInitialGood,?_,?_⟩
  · intro b bits hbits active z
    have hlen := SamplerTree.history_length w bits hbits
    obtain ⟨hW,hWordLegal,hBlock⟩ := (hCompletion (List.ofFn b) bits active hlen).1 z
    have hY : Y (List.ofFn b)=conjBranch (NativeInitialized.sourceMask n i₀)
        ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X) := by
      simp only [Y,reset_register_ofFn]
    rw [hY] at hW hBlock
    refine ⟨⟨hW,hWordLegal,hBlock⟩,?_⟩
    have hI := (hInitialGood b bits hbits active).1
    have hQuantum : (FineLabel.instrument n).branch z
        (NativeInitialized.cpFold n B
          (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ (samplerRound bits active))
          (TrialWord.sampledQuantum n (Y (List.ofFn b)) bits))=
        (1/(2:ℂ)^(w+1)) • NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B
          (samplerRound bits active) (e b) z X := by
      have hSample := sampling_pack_quantum (initialU (List.ofFn b)) P (Y (List.ofFn b))
        w bits active hlen
      change TrialWord.sampledQuantum n (Y (List.ofFn b)) bits=
        ((1/2:ℂ)^(w+1)) • Y (List.ofFn b) at hSample
      rw [hSample,hY]
      exact ReferenceLaw.actual_trial_quantum A Ω T E Z n p q i₀ B
        (samplerRound bits active) (e b) z X
    rw [hY] at hQuantum
    have hLast : (paths (List.ofFn b) bits active z).receipt.last=
        samplerConfig (TrialCompletion.afterOutcome z)
          (Readout.finalLocal (wordU (List.ofFn b) bits active) z)
          (finalStore A Ω T E Z n p q i₀ w cap left bits active)
          ((1/(2:ℂ)^(w+1)) • NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B
            (samplerRound bits active) (e b) z X) := by
      change (wordPaths (List.ofFn b) bits active z).receipt.last=_
      rw [hW.last_eq,hQuantum]
      rfl
    constructor
    · exact hLast
    · change (initialPaths (List.ofFn b) bits active).receipt.charge.public.add
        (wordPaths (List.ofFn b) bits active z).receipt.charge.public=_
      rw [hI.public_eq,hW.public_eq]
      exact ReferenceLaw.actual_trial_charge A Ω T E Z n p q i₀ (samplerRound bits active) (e b)
    · rw [hLast]
      simp only [samplerConfig,NativeControllerAssembly.mapConfig,
        NativeControllerAssembly.reindexStore,Equiv.symm_apply_apply,sourceConfig]
      change finalStore A Ω T E Z n p q i₀ w cap left bits active .cap=cap.bits
      unfold finalStore
      rw [TrialBoundary.cap_preserved _ _ _ _ _ (pack_base_fresh fields w cap left n)]
      exact (pack_base_protected fields w cap left n .cap (by decide)).trans
        (TrialReentry.retry_cap fields w cap left n)
    · rw [hLast]
      simp only [samplerConfig,NativeControllerAssembly.mapConfig,
        NativeControllerAssembly.reindexStore,Equiv.symm_apply_apply,sourceConfig]
      change finalStore A Ω T E Z n p q i₀ w cap left bits active .remaining=left.bits
      unfold finalStore
      rw [TrialBoundary.remaining_preserved _ _ _ _ _ (pack_base_fresh fields w cap left n)]
      exact (pack_base_protected fields w cap left n .remaining (by decide)).trans
        (TrialReentry.retry_remaining fields w cap left n)
    · rw [hLast]
      rfl
    · exact Nat.add_le_add hI.elapsed_le hW.elapsed_le
    · exact Nat.add_le_add hI.classical_le hW.classical_le
  · intro fuel hFuel
    change I+D*H^12 ≤ fuel at hFuel
    have hInitRoom : I ≤ fuel := by omega
    rw [hInitialContinue fuel hInitRoom]
    apply List.flatMap_congr
    intro resetBits hResetBits
    obtain ⟨b,rfl⟩ := TrialInitialization.history_register (localPhysicalQubits n) resetBits hResetBits
    apply List.flatMap_congr
    intro bits hbits
    apply List.flatMap_congr
    intro active _
    have hlen := SamplerTree.history_length w bits hbits
    have hI := (hInitialGood b bits hbits active).1
    have hY : Y (List.ofFn b)=conjBranch (NativeInitialized.sourceMask n i₀)
        ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X) := by
      simp only [Y,reset_register_ofFn]
    have hWordRoom : D*H^12 ≤ fuel-(initialPaths (List.ofFn b) bits active).elapsed := by
      have ht := hI.elapsed_le
      change (initialPaths (List.ofFn b) bits active).elapsed ≤ I at ht
      omega
    have hC := (hCompletion (List.ofFn b) bits active hlen).2
      (fuel-(initialPaths (List.ofFn b) bits active).elapsed) hWordRoom
    rw [hY] at hC
    dsimp only [P,packBase] at hC
    rw [hI.last_eq,hC]
    simp only [List.map_flatMap]
    apply List.flatMap_congr
    intro z _
    simp only [HybridController.Frontier.resume,HybridController.Frontier.appendLeaf,
      HybridController.Frontier.appendReceipt_last,Nat.sub_sub,List.map_map,Function.comp_def]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc
      (initialPaths (List.ofFn b) bits active).receipt
      (wordPaths (List.ofFn b) bits active z).receipt rest).symm


end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialForestDataFlow
