import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialReinitialization
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialCompletion
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialTrace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReferenceLaw
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialResources
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! One actual dirty-entry trial forest. All frame conditions used by the
word machine are consequences of the paid cleanup/reset/mask/sampling path.
The original cap remains distinct from the current remaining count. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialForest
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n
abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

/-- This is the exact base store occurring in the proved sampler endpoint,
before its actual selector constructs the two canonical round tapes. -/
def packBase (fields : Fin 5 → Bits) (w cap left n : ℕ) : Store :=
  Function.update
    (TrialReentry.afterMask (TrialReentry.retryFrame fields w cap left n) n)
    .coinCount w.bits

theorem pack_base_metadata (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (w cap left : ℕ) :
    TrialWord.Metadata A Ω T E Z n p q i₀
      (packBase (originalFields A Ω T E Z n p q i₀) w cap left n) := by
  constructor
  · intro i
    rfl
  · rfl

theorem pack_base_fresh (fields : Fin 5 → Bits) (w cap left n : ℕ) :
    TrialWord.WorkFresh (packBase fields w cap left n) := by
  constructor
  · intro s
    rfl
  · rfl
  · intro b
    rfl
  · intro b
    rfl
  · rfl
  · rfl
  · rfl
  · intro b
    rfl

theorem pack_base_ports (fields : Fin 5 → Bits) (w cap left n : ℕ) :
    packBase fields w cap left n (.operand 0)=(n+2).bits ∧
    ∀ i : Fin 5,i≠0 → packBase fields w cap left n (.operand i)=[] := by
  constructor
  · change (2+n).bits=(n+2).bits
    rw [Nat.add_comm]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | rfl

theorem sampled_word_ports (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (i : Fin 5) :
    WordPipeline.wordPost (TrialWord.sampledStore S bits active) raw chronological
      (.operand i)=S (.operand i) := by
  rw [TrialWord.word_post_operand]
  rfl

theorem pack_base_protected (fields : Fin 5 → Bits) (w cap left n : ℕ)
    (bank : Bank) (hb : bank ∉ trialCleanup) :
    packBase fields w cap left n bank=TrialReentry.retryFrame fields w cap left n bank := by
  have hc : bank≠Bank.coinCount := by
    intro he
    subst bank
    exact hb (by decide)
  have hm : bank≠Bank.maskScan := by
    intro he
    subst bank
    exact hb (by decide)
  have ho := TrialBoundary.protected_not_operand bank hb 0
  simp only [packBase,Function.update_of_ne hc,TrialReentry.afterMask,Mask.finalStore,
    Function.update_of_ne ho,Function.update_of_ne hm]

/-- A proof-side register used only to name the already represented reset
leaf. It neither reads a runtime tape nor adds a source program operation. -/
def resetRegister (m : ℕ) (bits : Bits) : Reg m :=
  fun i => bits[i.val]?.getD false

theorem reset_register_ofFn (m : ℕ) (b : Reg m) :
    resetRegister m (List.ofFn b)=b := by
  funext i
  simp only [resetRegister,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

private theorem stage_arithmetic (H cost width c a d : ℕ)
    (hH : 1 ≤ H) (hc : cost ≤ c*H^12) (hw : width ≤ a*H) :
    cost+64*width+8 ≤ (c+64*a+d*a^2+19)*H^12 ∧
    cost+d*width^2+11 ≤ (c+64*a+d*a^2+19)*H^12 := by
  have h1 : 1 ≤ H^12 := Nat.one_le_pow 12 H hH
  have h112 : H ≤ H^12 := by
    simpa only [pow_one] using (pow_le_pow_right' hH (by decide : 1 ≤ 12))
  have h212 : H^2 ≤ H^12 := pow_le_pow_right' hH (by decide : 2 ≤ 12)
  have hl : 64*width ≤ (64*a)*H^12 := by
    calc
      64*width ≤ 64*(a*H) := Nat.mul_le_mul_left 64 hw
      _ = (64*a)*H := by ring
      _ ≤ (64*a)*H^12 := Nat.mul_le_mul_left (64*a) h112
  have hs : d*width^2 ≤ (d*a^2)*H^12 := by
    calc
      d*width^2 ≤ d*(a*H)^2 :=
        Nat.mul_le_mul_left d (Nat.pow_le_pow_left hw 2)
      _ = (d*a^2)*H^2 := by ring
      _ ≤ (d*a^2)*H^12 := Nat.mul_le_mul_left (d*a^2) h212
  constructor <;> nlinarith only [hc,hl,hs,h1]

def dispatchCoefficient : ℕ :=
  NativeDispatch.dispatchResourceCoefficient (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeDispatch.paidProgram)

/-- One common word/readout stage budget is fixed before every original
input. Final output lengths and the actual returned mask address, rather
than a native H^12 peak, bound the quadratic dispatcher fee. -/
theorem word_stage_uniform (nativeC parserC : ℕ) :
    ∃ D : ℕ,0<D ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value ≤ 1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (w cap left : ℕ) (bits : Bits) (active : Bool),bits.length=w →
    let r := samplerRound bits active
    let P := packBase (originalFields A Ω T E Z n p q i₀) w cap left n
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
    let chronological := NativeChronology.Parser.chronologicalBytes n
      (NativeWord.expectedOps A Ω T E Z n p q i₀ r)
    let post := WordPipeline.wordPost (TrialWord.sampledStore P bits active) raw chronological
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
    let cost := WordPipeline.wordCost nativeC parserC
      (WordPipeline.originalParameters A Ω T E Z n p q i₀ r)
      (NativeWord.budgetParameter A Ω T E Z n p q i₀ r) raw chronological
    let W := 1+chronological.length+NativeDispatch.portsTicks (fun i => post (.operand i))
    cost+64*W+8 ≤ D*H^12 ∧ cost+dispatchCoefficient*W^2+11 ≤ D*H^12 := by
  obtain ⟨c,hc,hCost⟩ := TrialResources.original_word_cost_uniform nativeC parserC
  obtain ⟨a,ha,hWidth⟩ := TrialResources.original_dispatch_width_uniform
  let D := c+64*(a+21)+dispatchCoefficient*(a+21)^2+19
  refine ⟨D,by dsimp only [D]; omega,?_⟩
  intro A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ w cap left bits active hlen
  dsimp only
  let r := samplerRound bits active
  let P := packBase (originalFields A Ω T E Z n p q i₀) w cap left n
  let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
  let chronological := NativeChronology.Parser.chronologicalBytes n
    (NativeWord.expectedOps A Ω T E Z n p q i₀ r)
  let post := WordPipeline.wordPost (TrialWord.sampledStore P bits active) raw chronological
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  let cost := WordPipeline.wordCost nativeC parserC
    (WordPipeline.originalParameters A Ω T E Z n p q i₀ r)
    (NativeWord.budgetParameter A Ω T E Z n p q i₀ r) raw chronological
  let W := 1+chronological.length+NativeDispatch.portsTicks (fun i => post (.operand i))
  have hr : r<2^w := sampling_round_lt w bits active hlen
  have hH : 1 ≤ H := (TrialResources.sampled_bounds A Ω T E Z n p q i₀ w r hr).1
  have hcost : cost ≤ c*H^12 := hCost A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ w r hr
  have hports := pack_base_ports (originalFields A Ω T E Z n p q i₀) w cap left n
  have h0 : post (.operand 0)=(n+2).bits :=
    (sampled_word_ports P bits active raw chronological 0).trans hports.1
  have hrest : ∀ i : Fin 5,i≠0 → post (.operand i)=[] := by
    intro i hi
    exact (sampled_word_ports P bits active raw chronological i).trans (hports.2 i hi)
  have hwidth : W ≤ (a+21)*H :=
    hWidth A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ w r hr
      (fun i => post (.operand i)) h0 hrest
  exact stage_arithmetic H cost W c (a+21) dispatchCoefficient hH hcost hwidth

/-- The trace boundary retains the actual dispatched segment's support.
The wordReady/readoutDone notes are not asserted absent. -/
structure WordGood (n : ℕ) (post : Store) (Q : Operator (HybridController.Dimension n))
    (ops : List NativeWord.Opcode) (u : Local) (bound : ℕ)
    (z : FineLabel.Outcome) (path : Leaf n) : Prop where
  last_eq : path.receipt.last=
    samplerConfig (TrialCompletion.afterOutcome z) (Readout.finalLocal u z)
      (Readout.finalStore (dispatchClearedStore post)) ((FineLabel.instrument n).branch z Q)
  public_eq : path.receipt.charge.public=
    (NativeDispatch.wordPublicCharge ops.reverse).add ⟨0,0,0,0,2⟩
  block : ∃ (prefixTicks : ℕ) (events : List HybridController.Event),
    NativeDispatch.Trace.NoNotes events ∧ HybridController.measurementEvents events=[] ∧
    path.receipt.events=TrialCompletion.wordEvents prefixTicks post events++
      (TrialCompletion.tailReceipt u (dispatchClearedStore post) Q z).events
  measurements_eq : HybridController.measurementEvents path.receipt.events=[([],z.1),([true],z.2)]
  elapsed_le : path.elapsed ≤ bound
  classical_le : path.receipt.charge.classical ≤ bound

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
    hPrefix,hPositive,hDispatch,_hSource,hPublic,_hRequests,hRun,_hClock,hPrice,
    _hPrefixHeight,_hDispatchHeight,_hLegal,_hOutside,_hStored,hNoNotes,hNoMeasurements⟩ :=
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
    constructor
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
  · intro fuel hfuel
    exact TrialCompletion.word_tail_continuation B (samplingPackConfig v P Y bits active)
      ticks paid u (dispatchClearedStore post) Q hPaid hLast hAddress fuel (ht.trans hfuel)

def finalStore (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (w cap left : ℕ) (bits : Bits) (active : Bool) : Store :=
  let r := samplerRound bits active
  TrialBoundary.afterTrial (packBase (originalFields A Ω T E Z n p q i₀) w cap left n)
    bits active (NativeWord.expectedOutput A Ω T E Z n p q i₀ r)
    (NativeChronology.Parser.chronologicalBytes n (NativeWord.expectedOps A Ω T E Z n p q i₀ r))

/-- The complete trial ends at a genuine live decision successor. Its exact
store, quantum operator and public bill share the same reset leaf and sampled
round. In particular the immutable cap is never replaced by remaining. -/
structure Good (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n) (cap left : ℕ)
    (X : Operator (HybridController.Dimension n)) (b : Reg (localPhysicalQubits n))
    (bits : Bits) (active : Bool) (u : Local) (z : FineLabel.Outcome)
    (bound : ℕ) (path : Leaf n) : Prop where
  last_eq : path.receipt.last=
    samplerConfig (TrialCompletion.afterOutcome z) (Readout.finalLocal u z)
      (finalStore A Ω T E Z n p q i₀ (NativeInitialized.windowBits A Ω T E Z) cap left bits active)
      ((1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1)) •
        NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B
          (samplerRound bits active) (e b) z X)
  public_eq : path.receipt.charge.public=
    HybridController.trialCharge A Ω T E Z n p q i₀ (samplerRound bits active) (e b)
  cap_eq : path.receipt.last.classical.stk (Fintype.equivFin Bank Bank.cap)=cap.bits
  remaining_eq : path.receipt.last.classical.stk (Fintype.equivFin Bank Bank.remaining)=left.bits
  stop_eq : path.receipt.last.stop=.running
  elapsed_le : path.elapsed ≤ bound
  classical_le : path.receipt.charge.classical ≤ bound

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
        (TrialReentry.reentryBudget S n w) (initialPaths (List.ofFn b) bits active)) ∧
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
  obtain ⟨e,hInitial⟩ := TrialReinitialization.reinitialization_execution n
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
    have hW := (hCompletion (List.ofFn b) bits active hlen).1 z
    have hY : Y (List.ofFn b)=conjBranch (NativeInitialized.sourceMask n i₀)
        ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X) := by
      simp only [Y,reset_register_ofFn]
    rw [hY] at hW
    refine ⟨hW,?_⟩
    have hI := hInitialGood b bits hbits active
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
    have hI := hInitialGood b bits hbits active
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

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialForest
