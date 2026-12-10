import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronology
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetupTransport
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Papers.GroverAES15.GroverLedger
open Qatlib.Papers.GroverAES15.GroverLedger
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Paid original-input packaging for the fixed native-word pipeline.
All fields are read from actual retained tapes. The frame conditions below
are internal segment invariants, not a run, word, or Plan supplied to G110.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing


namespace WordPipeline

theorem pack_ports_injective (i : Fin 6) : Function.Injective (packCode i) := by
  intro a b h
  cases a <;> cases b <;> simp [packCode,parameterSource] at h ⊢
  all_goals split at h <;> simp_all

/-- One fixed FrameCopy invocation really constructs its framing header and
restores every private stack. It retains the source in its original direction. -/
theorem pack_field (i : Fin 6) (v : Local) (S : Store) (bits out : Bits)
    (hS : ∀ s,S (packCode i s)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] out s) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack i (.copy false .emit)) v S)
      (sourceConfig (afterPack i) (putIO v none)
        (Function.update S .packed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out)))
      (10000*(1+bits.length+out.length)^3) := by
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.complete bits out (getIO v)
  have he := setup_framed_call (packCode i) (pack_ports_injective i)
    (Label.pack i) (afterPack i) getIO putIO
    setup_get_put_io setup_put_put_io setup_put_get_io
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program (fun _ => rfl) (.copy false .emit) v S
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] out)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out))
    none ticks _ hS hr hc
  have hdata :
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out)=
        Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] out)
          .output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out) := by
    funext s
    cases s <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store]
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (packCode i) S
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out))=
        Function.update S .packed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out) := by
    rw [hdata,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ (pack_ports_injective i),
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ (pack_ports_injective i) hS]
    rfl
  simpa only [hf] using he

private theorem pack_projection (params : Fin 6 → Bits) (S : Store)
    (hsource : ∀ i,S (parameterSource i)=(params i).reverse)
    (hwork : ∀ s,S (.packWork s)=[]) (i : Fin 6) (out : Bits) :
    ∀ s,(Function.update S .packed out) (packCode i s)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store (params i).reverse [] [] [] [] out s := by
  intro s
  cases s with
  | source =>
    have hne : parameterSource i≠.packed := by
      unfold parameterSource
      split <;> simp
    simpa only [packCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store,Function.update_of_ne hne] using hsource i
  | output => simp [packCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store]
  | restore => simpa [packCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .restore
  | copy => simpa [packCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .copy
  | count => simpa [packCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .count
  | temporary => simpa [packCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .temporary
  | markers => simpa [packCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .markers
  | header => simpa [packCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .header

def sixFields (params : Fin 6 → Bits) : Bits :=
  [params 0,params 1,params 2,params 3,params 4,params 5].flatMap
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed

def packCost (params : Fin 6 → Bits) : ℕ :=
  let out0 : Bits := []
  let out1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)++out0
  let out2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)++out1
  let out3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 3)++out2
  let out4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 2)++out3
  let out5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 1)++out4
  10000*(1+(params 5).length+out0.length)^3+
    10000*(1+(params 4).length+out1.length)^3+
    10000*(1+(params 3).length+out2.length)^3+
    10000*(1+(params 2).length+out3.length)^3+
    10000*(1+(params 1).length+out4.length)^3+
    10000*(1+(params 0).length+out5.length)^3

/-- The six actual calls occur from field 5 down to field 0, producing the
normal-order combined stream. The exact final frame restores all work tapes
and preserves every original field and the normal rounds tape. -/
theorem pack_six (params : Fin 6 → Bits) (v : Local) (S : Store)
    (hsource : ∀ i,S (parameterSource i)=(params i).reverse)
    (hwork : ∀ s,S (.packWork s)=[]) (hpacked : S .packed=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 5 (.copy false .emit)) v S)
      (sourceConfig (.transfer .packed 0) (putIO v none)
        (Function.update S .packed (sixFields params))) (packCost params) := by
  let out0 : Bits := []
  let out1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)++out0
  let out2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)++out1
  let out3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 3)++out2
  let out4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 2)++out3
  let out5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 1)++out4
  let out6 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 0)++out5
  let S0 := Function.update S .packed out0
  let S1 := Function.update S .packed out1
  let S2 := Function.update S .packed out2
  let S3 := Function.update S .packed out3
  let S4 := Function.update S .packed out4
  let S5 := Function.update S .packed out5
  let S6 := Function.update S .packed out6
  let v' := putIO v none
  have e0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 5 (.copy false .emit)) v S0)
      (sourceConfig (.pack 4 (.copy false .emit)) v' S1)
      (10000*(1+(params 5).length+out0.length)^3) := by
    have h := pack_field 5 v S0 (params 5) out0
      (pack_projection params S hsource hwork 5 out0)
    simpa [afterPack,S0,S1,out1,v',setup_put_put_io] using h
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 4 (.copy false .emit)) v' S1)
      (sourceConfig (.pack 3 (.copy false .emit)) v' S2)
      (10000*(1+(params 4).length+out1.length)^3) := by
    have h := pack_field 4 v' S1 (params 4) out1
      (pack_projection params S hsource hwork 4 out1)
    simpa [afterPack,S1,S2,out2,v',setup_put_put_io] using h
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 3 (.copy false .emit)) v' S2)
      (sourceConfig (.pack 2 (.copy false .emit)) v' S3)
      (10000*(1+(params 3).length+out2.length)^3) := by
    have h := pack_field 3 v' S2 (params 3) out2
      (pack_projection params S hsource hwork 3 out2)
    simpa [afterPack,S2,S3,out3,v',setup_put_put_io] using h
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 2 (.copy false .emit)) v' S3)
      (sourceConfig (.pack 1 (.copy false .emit)) v' S4)
      (10000*(1+(params 2).length+out3.length)^3) := by
    have h := pack_field 2 v' S3 (params 2) out3
      (pack_projection params S hsource hwork 2 out3)
    simpa [afterPack,S3,S4,out4,v',setup_put_put_io] using h
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 1 (.copy false .emit)) v' S4)
      (sourceConfig (.pack 0 (.copy false .emit)) v' S5)
      (10000*(1+(params 1).length+out4.length)^3) := by
    have h := pack_field 1 v' S4 (params 1) out4
      (pack_projection params S hsource hwork 1 out4)
    simpa [afterPack,S4,S5,out5,v',setup_put_put_io] using h
  have e5 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 0 (.copy false .emit)) v' S5)
      (sourceConfig (.transfer .packed 0) v' S6)
      (10000*(1+(params 0).length+out5.length)^3) := by
    have h := pack_field 0 v' S5 (params 0) out5
      (pack_projection params S hsource hwork 0 out5)
    simpa [afterPack,S5,S6,out6,v',setup_put_put_io] using h
  have he := ((((e0.trans e1).trans e2).trans e3).trans e4).trans e5
  have hs0 : S0=S := by
    apply Function.update_eq_self_iff.mpr
    exact hpacked.symm
  have hout : out6=sixFields params := by
    simp [sixFields,out6,out5,out4,out3,out2,out1,out0]
  simpa only [hs0,hout,S6,v',packCost] using he

def transferCost (params : Fin 6 → Bits) : ℕ :=
  (sixFields params).length*(2*(sixFields params).length+5)+3

/-- The normal packed word is physically reversed into the actual G107 input
stack. No host-computed word is installed by this theorem. -/
theorem pack_and_transfer (params : Fin 6 → Bits) (v : Local) (S : Store)
    (hsource : ∀ i,S (parameterSource i)=(params i).reverse)
    (hwork : ∀ s,S (.packWork s)=[]) (hpacked : S .packed=[])
    (hinput : S (.native .input)=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 5 (.copy false .emit)) v S)
      (sourceConfig .nativeStart (putIO v none)
        (Function.update S (.native .input) (sixFields params).reverse))
      (packCost params+transferCost params) := by
  have hp := pack_six params v S hsource hwork hpacked
  let T := Function.update S .packed (sixFields params)
  have ht := setup_transfer .packed (putIO v none) T (sixFields params) []
    (by simp [T,transferBanks,pair])
    (by simp [T,transferBanks,pair,hinput])
  have hf : writePair T .packed (.native .input) [] (sixFields params).reverse=
      Function.update S (.native .input) (sixFields params).reverse := by
    have hclear : Function.update S .packed []=S :=
      Function.update_eq_self_iff.mpr hpacked.symm
    simp only [writePair,T,Function.update_idem,hclear]
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
    (sourceConfig (.transfer .packed 0) (putIO v none) T)
    (sourceConfig .nativeStart (putIO (putIO v none) none)
      (writePair T .packed (.native .input) [] ((sixFields params).reverse++[])))
    ((sixFields params).length*(2*(sixFields params).length+5)+3) at ht
  simpa only [List.append_nil,setup_put_put_io,hf,transferCost] using hp.trans ht

/-- A genuine nativeStart instruction initializes only the fixed finite local
component. Its one tick and sweep are part of the pipeline. -/
theorem native_start (v : Local) (S : Store) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .nativeStart v S)
      (sourceConfig (.native (.boot 0)) {v with native := default} S) 1 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

def originalParameters (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) : Fin 6 → Bits :=
  ![rawScheduleInputStream A Ω T E Z,n.bits,NativeWord.pauliBits p,
    NativeWord.pauliBits q,NativeWord.basisBits i₀,rounds.bits]

theorem original_fields (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    sixFields (originalParameters A Ω T E Z n p q i₀ rounds)=
      NativeWord.combinedInput A Ω T E Z n p q i₀ rounds := rfl

/-- Original-input packaging uses exactly the five retained source fields and
the actual canonical sampled round. The normal round is preserved as well. -/
theorem original_pack_and_transfer (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) (v : Local) (S : Store)
    (horiginal : ∀ i,S (.original i)=
      (originalFields A Ω T E Z n p q i₀ i).reverse)
    (hround : S .rounds=rounds.bits) (hreverse : S .roundsReverse=rounds.bits.reverse)
    (hwork : ∀ s,S (.packWork s)=[]) (hpacked : S .packed=[])
    (hinput : S (.native .input)=[]) :
    let params := originalParameters A Ω T E Z n p q i₀ rounds
    let post := Function.update S (.native .input)
      (NativeWord.combinedInput A Ω T E Z n p q i₀ rounds).reverse
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 5 (.copy false .emit)) v S)
      (sourceConfig .nativeStart (putIO v none) post)
      (packCost params+transferCost params) ∧ post .rounds=rounds.bits := by
  dsimp only
  have hs : ∀ i,S (parameterSource i)=
      (originalParameters A Ω T E Z n p q i₀ rounds i).reverse := by
    intro i
    fin_cases i <;> simp [parameterSource,originalParameters,originalFields,horiginal,hreverse]
  refine ⟨?_,?_⟩
  · simpa only [original_fields] using pack_and_transfer
      (originalParameters A Ω T E Z n p q i₀ rounds) v S hs hwork hpacked hinput
  · simpa only [Function.update_of_ne (by decide : Bank.rounds≠.native .input)] using hround

theorem native_ports_injective : Function.Injective nativeCode := by
  intro a b h
  exact Bank.native.inj h

/-- Transport the genuine G107 trace through the actual fixed call. Protected
stacks do not enlarge either the total sweep clock or the peak sweep clock. -/
theorem native_call_exact (entry : NativeWordMachine.Label) (v : Local) (S : Store)
    (ticks : ℕ) (last : NativeWord.StackConfig)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program ticks
      ⟨some entry,HybridController.getNative v,fun b => S (nativeCode b)⟩=some last) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (sourceConfig (.native entry) v S)=
      some (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg Label.native (.emit .rawSnapshot .emit)
        HybridController.putNative (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame nativeCode S) v last) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig (.native entry) v S)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program ticks
        ⟨some entry,HybridController.getNative v,fun b => S (nativeCode b)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock setupSource ticks (sourceConfig (.native entry) v S)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock NativeWordMachine.program ticks
        ⟨some entry,HybridController.getNative v,fun b => S (nativeCode b)⟩ := by
  have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame nativeCode S (fun b => S (nativeCode b))=S :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same nativeCode S _ native_ports_injective (fun _ => rfl)
  obtain ⟨hN,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution nativeCode Label.native (.emit .rawSnapshot .emit)
    HybridController.getNative HybridController.putNative (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame nativeCode S)
    (fun data b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at nativeCode S data native_ports_injective b)
    (fun data b bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update nativeCode S data native_ports_injective b bits)
    HybridController.native_get_put HybridController.native_put_put
    NativeWordMachine.program setupSource (fun _ => rfl) v ticks _ _ hr
  have hP := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.max_clock nativeCode Label.native (.emit .rawSnapshot .emit)
    HybridController.getNative HybridController.putNative (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame nativeCode S)
    (fun data b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at nativeCode S data native_ports_injective b)
    (fun data b bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update nativeCode S data native_ports_injective b bits)
    HybridController.native_get_put HybridController.native_put_put
    NativeWordMachine.program setupSource (fun _ => rfl) v ticks _ _ hr
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,
    HybridController.native_put_get,sourceConfig] using And.intro hN (And.intro hC hP)

/-- This is the actual clean G107 postcondition, with the original external
frame retained. In particular no source or schedule tape is silently erased. -/
def nativePost (S : Store) (output : Bits) : Store
  | .native b => if b=NativeWordMachine.outputBank then output.reverse else []
  | b => S b

theorem native_final_frame (S : Store) (output : Bits) (w : NativeWordMachine.Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame nativeCode S (NativeWordMachine.final output w).stk=
      nativePost S output := by
  apply setup_frame_eq _ native_ports_injective
  · intro b
    simp only [nativePost,nativeCode,NativeWordMachine.final,Function.update_apply]
  · intro b hb
    cases b <;> first
      | rfl
      | exact False.elim (hb _ rfl)

/-- Outside height is kept separately from the source callee height. No
quadratic clock estimate is applied to the already proved H^12 native call. -/
theorem native_frame_length_le (S : Store) (data : NativeWordMachine.Bank → Bits)
    (height : ℕ) (hdata : ∀ b,(data b).length≤height) (b : Bank) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame nativeCode S data b).length ≤ max (S b).length height := by
  cases b with
  | native b =>
    change (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame nativeCode S data (nativeCode b)).length≤_
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at nativeCode S data native_ports_injective]
    exact (hdata b).trans (Nat.le_max_right _ _)
  | input | reader | original _ | frameWork _ | schedule _ | scalarReader | scalarScratch
      | discard | window | cap | remaining | dimension | qubits | resetCount | coinCount
      | sampleReverse | active | rounds | roundsReverse | maskScan | trim
      | counterTemporary | copyTemporary | copyRestore | packed | rawSnapshot
      | chronologicalSnapshot | operand _ | packWork _ | chronology _ | dispatch _ =>
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside nativeCode S data _ (by intro k; simp [nativeCode])]
    exact Nat.le_max_left _ _

/-- The original rational input invokes G107 itself. Its run, output, cleanup,
clock, peak, and source-height bounds are derived here, rather than supplied
as a caller execution certificate. The tape equalities are internal invariants
established by the preceding paid packaging segment. -/
theorem native_original_call :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) (v : Local) (S : Store),
    (∀ b,S (nativeCode b)=
      (NativeWordMachine.initial A Ω T E Z n p q i₀ rounds).stk b) →
    v.native=default →
    let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ rounds
    let output := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
    ∃ (ticks : ℕ) (w : NativeWordMachine.Local),
      0<ticks ∧ ticks≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (sourceConfig (.native (.boot 0)) v S)=
        some (sourceConfig (.emit .rawSnapshot .emit)
          (HybridController.putNative v w) (nativePost S output)) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig (.native (.boot 0)) v S)≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock setupSource ticks (sourceConfig (.native (.boot 0)) v S)≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeWordMachine.program ticks
        (NativeWordMachine.initial A Ω T E Z n p q i₀ rounds)≤C*H^12 ∧
      1+(NativeWord.combinedInput A Ω T E Z n p q i₀ rounds).length+output.length≤C*H := by
  obtain ⟨C,hC,hG⟩ := NativeWord.stack_execution
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds v S hS hv
  dsimp only
  obtain ⟨nt,bt,et,ticks,nv,w,bc,ec,hnt,hnb,hbe,het,ht,
      _,_,_,_,_,_,_,_,_,hr,_,_,_,hc,hp,hh,hio⟩ :=
    hG A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  have hfirst : (⟨some (.boot 0),HybridController.getNative v,
      fun b => S (nativeCode b)⟩ : NativeWord.StackConfig)=
      NativeWordMachine.initial A Ω T E Z n p q i₀ rounds := by
    have hs : (fun b => S (nativeCode b))=
        (NativeWordMachine.initial A Ω T E Z n p q i₀ rounds).stk := funext hS
    rw [hs]
    change (⟨some (.boot 0),v.native,
      (NativeWordMachine.initial A Ω T E Z n p q i₀ rounds).stk⟩ : NativeWord.StackConfig)=_
    rw [hv]
    rfl
  have hr' := hr
  rw [←hfirst] at hr'
  obtain ⟨hRun,hClock,hPeak⟩ := native_call_exact (.boot 0) v S ticks _ hr'
  rw [hfirst] at hClock hPeak
  refine ⟨ticks,w,by omega,ht,?_,hClock.trans_le hc,hPeak.trans_le hp,hh,hio⟩
  have hf := native_final_frame S (NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds) w
  dsimp only [NativeWordMachine.final] at hf
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,NativeWordMachine.final,Option.map_none,Option.getD_none,
    hf,sourceConfig] using hRun

def snapshotCost (output : Bits) : ℕ := output.length*(5*output.length+12)+7

/-- The raw snapshot is a paid readonly copy of the genuine native output. -/
theorem raw_snapshot (v : Local) (S : Store) (output : Bits)
    (houtput : S (.native NativeWordMachine.outputBank)=output.reverse)
    (hrestore : S .copyRestore=[]) (hsnapshot : S .rawSnapshot=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.emit .rawSnapshot .emit) v S)
      (sourceConfig .parserStart (putIO v none) (Function.update S .rawSnapshot output))
      (snapshotCost output) := by
  have he := setup_emit_exact .rawSnapshot v S output.reverse [] (by
    intro k
    fin_cases k <;> simp [emitBanks,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,houtput,hrestore,hsnapshot])
  simpa [afterEmit,emitBanks,snapshotCost] using he

theorem parser_start (v : Local) (S : Store) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .parserStart v S)
      (sourceConfig (.parser (.boot 0)) {v with parser := default} S) 1 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

theorem parser_ports_injective : Function.Injective parserCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [parserCode]

/-- The parser consumes the very native output stack, not a reconstructed
host copy. The outer table fixes its bank alias and its live return label. -/
theorem parser_call_exact (entry : NativeChronology.Parser.Label) (v : Local) (S : Store)
    (ticks : ℕ) (last : NativeChronology.Parser.Config)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program ticks
      ⟨some entry,HybridController.getParser v,fun b => S (parserCode b)⟩=some last) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (sourceConfig (.parser entry) v S)=
      some (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg Label.parser .parserDone
        HybridController.putParser (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame parserCode S) v last) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig (.parser entry) v S)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeChronology.Parser.program ticks
        ⟨some entry,HybridController.getParser v,fun b => S (parserCode b)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock setupSource ticks (sourceConfig (.parser entry) v S)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock NativeChronology.Parser.program ticks
        ⟨some entry,HybridController.getParser v,fun b => S (parserCode b)⟩ := by
  have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame parserCode S (fun b => S (parserCode b))=S :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same parserCode S _ parser_ports_injective (fun _ => rfl)
  obtain ⟨hN,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution parserCode Label.parser .parserDone
    HybridController.getParser HybridController.putParser (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame parserCode S)
    (fun data b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at parserCode S data parser_ports_injective b)
    (fun data b bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update parserCode S data parser_ports_injective b bits)
    HybridController.parser_get_put HybridController.parser_put_put
    NativeChronology.Parser.program setupSource (fun _ => rfl) v ticks _ _ hr
  have hP := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.max_clock parserCode Label.parser .parserDone
    HybridController.getParser HybridController.putParser (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame parserCode S)
    (fun data b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at parserCode S data parser_ports_injective b)
    (fun data b bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update parserCode S data parser_ports_injective b bits)
    HybridController.parser_get_put HybridController.parser_put_put
    NativeChronology.Parser.program setupSource (fun _ => rfl) v ticks _ _ hr
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,
    HybridController.parser_put_get,sourceConfig] using And.intro hN (And.intro hC hP)

/-- Only the selected parser banks are changed. In particular the unused
outer chronology.input bank is protected; the actual input aliases native.out. -/
def parserPost (S : Store) (output : Bits) : Store :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame parserCode S (Function.update (fun _ => []) .output output.reverse)

theorem parser_post_at (S : Store) (output : Bits) (b : NativeChronology.Parser.Bank) :
    parserPost S output (parserCode b)=
      (Function.update (fun _ => []) .output output.reverse) b :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at parserCode S _ parser_ports_injective b

theorem parser_post_outside (S : Store) (output : Bits) (b : Bank)
    (hb : ∀ k,parserCode k≠b) : parserPost S output b=S b :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside parserCode S _ b hb

/-- The full already proved canonical parser contract supplies the genuine
accepting run. G107's exact encode output discharges this reusable input shape. -/
theorem parser_encoded_call :
    ∃ C : ℕ,0<C ∧ ∀ (n : ℕ) (ops : List NativeWord.Opcode) (v : Local) (S : Store),
    (∀ b,S (parserCode b)=
      (NativeChronology.Parser.initial (NativeWord.encode n ops)).stk b) →
    v.parser=default →
    let B := 1+(NativeWord.encode n ops).length
    let output := NativeChronology.Parser.chronologicalBytes n ops
    ∃ (ticks : ℕ) (w : NativeChronology.Parser.Local),
      0<ticks ∧ ticks≤C*B^3 ∧ w.accepted=true ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (sourceConfig (.parser (.boot 0)) v S)=
        some (sourceConfig .parserDone (HybridController.putParser v w) (parserPost S output)) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig (.parser (.boot 0)) v S)≤C*B^3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock setupSource ticks (sourceConfig (.parser (.boot 0)) v S)≤C*B ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeChronology.Parser.program ticks
        (NativeChronology.Parser.initial (NativeWord.encode n ops))≤C*B := by
  obtain ⟨C,hC,hG⟩ := NativeChronology.Parser.parser_execution
  refine ⟨C,hC,?_⟩
  intro n ops v S hS hv
  dsimp only
  obtain ⟨ticks,w,ht,hbound,hw,hr,_,_,_,hc,hp,hh,_,_,_⟩ := hG n ops
  have hfirst : (⟨some (.boot 0),HybridController.getParser v,
      fun b => S (parserCode b)⟩ : NativeChronology.Parser.Config)=
      NativeChronology.Parser.initial (NativeWord.encode n ops) := by
    have hs : (fun b => S (parserCode b))=
        (NativeChronology.Parser.initial (NativeWord.encode n ops)).stk := funext hS
    rw [hs]
    change (⟨some (.boot 0),v.parser,
      (NativeChronology.Parser.initial (NativeWord.encode n ops)).stk⟩ :
      NativeChronology.Parser.Config)=_
    rw [hv]
    rfl
  have hr' := hr
  rw [←hfirst] at hr'
  obtain ⟨hRun,hClock,hPeak⟩ := parser_call_exact (.boot 0) v S ticks _ hr'
  rw [hfirst] at hClock hPeak
  refine ⟨ticks,w,ht,hbound,hw,?_,hClock.trans_le hc,hPeak.trans_le hp,hh⟩
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,NativeChronology.Parser.final,Option.map_none,Option.getD_none,
    parserPost,sourceConfig] using hRun

theorem parser_accept (v : Local) (S : Store) (hv : v.parser.accepted=true) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .parserDone v S)
      (sourceConfig (.emit .chronologicalSnapshot .emit) v S) 1 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,hv]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hv]

/-- The chronological snapshot is again a paid readonly copy, after the
parser has genuinely reversed complete records and restored its private work. -/
theorem chronological_snapshot (v : Local) (S : Store) (output : Bits)
    (houtput : S (.chronology .output)=output.reverse)
    (hrestore : S .copyRestore=[]) (hsnapshot : S .chronologicalSnapshot=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.emit .chronologicalSnapshot .emit) v S)
      (sourceConfig .wordReady (putIO v none) (Function.update S .chronologicalSnapshot output))
      (snapshotCost output) := by
  have he := setup_emit_exact .chronologicalSnapshot v S output.reverse [] (by
    intro k
    fin_cases k <;> simp [emitBanks,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,houtput,hrestore,hsnapshot])
  simpa [afterEmit,emitBanks,snapshotCost] using he

theorem native_post_input_update (S : Store) (input output : Bits) :
    nativePost (Function.update S (.native .input) input) output=nativePost S output := by
  funext b
  cases b <;> simp [nativePost]

def wordPost (S : Store) (raw chronological : Bits) : Store :=
  Function.update
    (parserPost (Function.update (nativePost S raw) .rawSnapshot raw) chronological)
    .chronologicalSnapshot chronological

def wordCost (nativeC parserC : ℕ) (params : Fin 6 → Bits) (H : ℕ)
    (raw chronological : Bits) : ℕ :=
  packCost params+transferCost params+1+nativeC*H^12+
    snapshotCost raw+1+parserC*(1+raw.length)^3+1+snapshotCost chronological

/-- The same fixed source trace constructs the six input fields, calls the
complete original-input G107 producer, copies its raw output, calls the actual
record-reversal parser, tests its real accepted bit, and copies the resulting
chronological stream. It ends at the live wordReady boundary, before its note.
All premises are actual internal tape invariants discharged by the preceding
setup/reset/sampler trace. No run, compiled word, Plan, or width is assumed. -/
theorem original_word_to_ready :
    ∃ nativeC parserC : ℕ,0<nativeC ∧ 0<parserC ∧
    ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) (v : Local) (S : Store),
    (∀ i,S (.original i)=(originalFields A Ω T E Z n p q i₀ i).reverse) →
    S .rounds=rounds.bits → S .roundsReverse=rounds.bits.reverse →
    (∀ s,S (.packWork s)=[]) → S .packed=[] →
    (∀ b,S (.native b)=[]) → (∀ b,S (.chronology b)=[]) →
    S .copyRestore=[] → S .rawSnapshot=[] → S .chronologicalSnapshot=[] →
    let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ rounds
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
    let chronological := NativeChronology.Parser.chronologicalBytes n
      (NativeWord.expectedOps A Ω T E Z n p q i₀ rounds)
    ∃ w : Local,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.pack 5 (.copy false .emit)) v S)
      (sourceConfig .wordReady w (wordPost S raw chronological))
      (wordCost nativeC parserC (originalParameters A Ω T E Z n p q i₀ rounds)
        H raw chronological) := by
  obtain ⟨nativeC,hNativeC,hNative⟩ := native_original_call
  obtain ⟨parserC,hParserC,hParser⟩ := parser_encoded_call
  refine ⟨nativeC,parserC,hNativeC,hParserC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds v S
    horiginal hround hreverse hpack hpacked hnative hchronology hrestore hraw hchrono
  dsimp only
  let input := NativeWord.combinedInput A Ω T E Z n p q i₀ rounds
  let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds
  let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ rounds
  let chronological := NativeChronology.Parser.chronologicalBytes n ops
  let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ rounds
  let P := Function.update S (.native .input) input.reverse
  let N := nativePost S raw
  let R := Function.update N .rawSnapshot raw
  let Q := parserPost R chronological
  let v0 := putIO v none
  let v1 : Local := {v0 with native := default}
  obtain ⟨hPack,_⟩ := original_pack_and_transfer A Ω T E Z n p q i₀ rounds v S
    horiginal hround hreverse hpack hpacked (hnative .input)
  have eStart := native_start v0 P
  have hNativeInput : ∀ b,P (nativeCode b)=
      (NativeWordMachine.initial A Ω T E Z n p q i₀ rounds).stk b := by
    intro b
    cases b <;> simp [P,input,nativeCode,NativeWordMachine.initial,TM2.init,hnative]
  obtain ⟨nativeTicks,nativeVar,_,_,hNativeRun,hNativeClock,_,_,_⟩ :=
    hNative A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds v1 P hNativeInput rfl
  let v2 := HybridController.putNative v1 nativeVar
  have eNative : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.native (.boot 0)) v1 P)
      (sourceConfig (.emit .rawSnapshot .emit) v2 N) (nativeC*H^12) := by
    refine ⟨nativeTicks,?_,hNativeClock⟩
    simpa only [P,N,native_post_input_update] using hNativeRun
  have eRaw : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.emit .rawSnapshot .emit) v2 N)
      (sourceConfig .parserStart (putIO v2 none) R) (snapshotCost raw) := by
    apply raw_snapshot
    · simp [N,nativePost]
    · exact hrestore
    · exact hraw
  let v3 := putIO v2 none
  let v4 : Local := {v3 with parser := default}
  have eParserStart := parser_start v3 R
  have hRawEncode : raw=NativeWord.encode n ops := rfl
  have hParserInput : ∀ b,R (parserCode b)=
      (NativeChronology.Parser.initial (NativeWord.encode n ops)).stk b := by
    intro b
    rw [←hRawEncode]
    cases b <;> simp [R,N,parserCode,nativePost,NativeChronology.Parser.initial,TM2.init,hchronology]
  obtain ⟨parserTicks,parserVar,_,_,hAccepted,hParserRun,hParserClock,_,_⟩ :=
    hParser n ops v4 R hParserInput rfl
  let v5 := HybridController.putParser v4 parserVar
  have eParser : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.parser (.boot 0)) v4 R)
      (sourceConfig .parserDone v5 Q) (parserC*(1+raw.length)^3) := by
    refine ⟨parserTicks,hParserRun,?_⟩
    simpa only [hRawEncode] using hParserClock
  have eAccept := parser_accept v5 Q (by
    change parserVar.accepted=true
    exact hAccepted)
  have eChronological : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.emit .chronologicalSnapshot .emit) v5 Q)
      (sourceConfig .wordReady (putIO v5 none)
        (Function.update Q .chronologicalSnapshot chronological))
      (snapshotCost chronological) := by
    apply chronological_snapshot
    · have hh := parser_post_at R chronological .output
      simpa only [parserCode,Function.update_self] using hh
    · rw [show Q .copyRestore=R .copyRestore from
        parser_post_outside R chronological .copyRestore (by intro b; cases b <;> simp [parserCode])]
      simpa [R,N,nativePost] using hrestore
    · rw [show Q .chronologicalSnapshot=R .chronologicalSnapshot from
        parser_post_outside R chronological .chronologicalSnapshot (by intro b; cases b <;> simp [parserCode])]
      simpa [R,N,nativePost] using hchrono
  refine ⟨putIO v5 none,?_⟩
  have hAll := ((((((hPack.trans eStart).trans eNative).trans eRaw).trans eParserStart).trans
    eParser).trans eAccept).trans eChronological
  simpa only [wordCost,wordPost,chronological,ops,H,raw,Q,R,N,P,input,v0,v1,v2,v3,v4,v5]
    using hAll

/-- Snapshot contents are read from the actual final tapes, with no second
word reversal and no reconstruction of a native word from a host decoder. -/
theorem word_post_snapshots (S : Store) (raw chronological : Bits) :
    wordPost S raw chronological .rawSnapshot=raw ∧
    wordPost S raw chronological .chronologicalSnapshot=chronological ∧
    wordPost S raw chronological (.chronology .output)=chronological.reverse := by
  constructor
  · simp only [wordPost,Function.update_of_ne (by decide : Bank.rawSnapshot≠.chronologicalSnapshot)]
    rw [parser_post_outside _ _ _ (by intro b; cases b <;> simp [parserCode])]
    exact Function.update_self _ _ _
  constructor
  · exact Function.update_self _ _ _
  · simp only [wordPost,Function.update_of_ne (by decide : Bank.chronology .output≠.chronologicalSnapshot)]
    have hh := parser_post_at (Function.update (nativePost S raw) .rawSnapshot raw)
      chronological .output
    simpa only [parserCode,Function.update_self] using hh

end WordPipeline
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
