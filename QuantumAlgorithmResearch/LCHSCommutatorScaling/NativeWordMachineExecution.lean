import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordExecution
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual calls in the fixed native producer. The embeddings in this file
are proof-only descriptions of unchanged caller stacks. Every transition is
executed by the frozen outer table and the existing finite subprograms. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing

attribute [local irreducible] computedRawSchedule

/-- Transport a real callee run, retaining all unselected caller stacks and
charging exactly its actual sweep clock. No execution bound is assumed. -/
theorem call_execution {K Δ CalleeLocal : Type} [DecidableEq K]
    (code : K → Bank) (label : Δ → Label) (returnTo : Label)
    (get : Local → CalleeLocal) (put : Local → CalleeLocal → Local)
    (hinj : Function.Injective code)
    (hget : ∀ v s,get (put v s)=s)
    (hput : ∀ v s t,put (put v s) t=put v t)
    (hself : ∀ v,put v (get v)=v)
    (callee : Δ → TM2.Stmt (fun _ : K => Bool) Δ CalleeLocal)
    (hcode : ∀ l,program (label l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code label returnTo get put (callee l))
    (l : Δ) (v : Local) (S : Bank → List Bool) (ticks : ℕ)
    (last : TM2.Cfg (fun _ : K => Bool) Δ CalleeLocal)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun callee ticks
      ⟨some l,get v,fun k => S (code k)⟩=some last) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (label l),v,S⟩=
      some (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg label returnTo put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) v last) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (label l),v,S⟩=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock callee ticks ⟨some l,get v,fun k => S (code k)⟩ := by
  have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S (fun k => S (code k))=S :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S _ hinj (fun _ => rfl)
  obtain ⟨hN,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code label returnTo get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hget hput callee program hcode v ticks _ _ hr
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hself] using
    And.intro hN hC

theorem bootCode_injective : Function.Injective bootCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [bootCode] at h ⊢

theorem parseCode_injective (i : Fin 6) : Function.Injective (parseCode i) := by
  intro a b h
  cases a <;> cases b <;> simp [parseCode,parseDestination] at h ⊢
  all_goals split at h <;> simp_all

theorem metadataCode_injective (i : Fin 5) : Function.Injective (metadataCode i) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [metadataCode] at h ⊢

theorem numericCode_injective : Function.Injective numericCode := by
  intro a b h
  exact Bank.builder.inj h |> NativeWordBuilder.Bank.numeric.inj

theorem builderCode_injective : Function.Injective builderCode := by
  intro a b h
  exact Bank.builder.inj h

theorem frameCode_injective (i : Fin 8) : Function.Injective (frameCode i) := by
  intro a b h
  cases a <;> cases b <;> simp [frameCode,parameterSource] at h ⊢
  all_goals split at h <;> simp_all

theorem emitterCode_injective : Function.Injective emitterCode := by
  intro a b h
  exact Bank.emitter.inj h

theorem emitterTransferCode_injective : Function.Injective emitterTransferCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emitterTransferCode,emitterInputBank] at h ⊢

/-- The finite outer table calls the complete input parser, rather than a
semantic decoder or a preloaded numerical table. -/
theorem parse_call (i : Fin 6) (v : Local) (S : Bank → List Bool)
    (bits tail out : List Bool)
    (hS : ∀ s,S (parseCode i s)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail) [] [] out s) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.parse i (.read (.read .unary))),v,S⟩=
        some ⟨some (afterParse i),putParse v last,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (parseCode i) S
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] (bits.reverse++out))⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.parse i (.read (.read .unary))),v,S⟩≤
        5000*(bits.length+1)*(1+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail).length+out.length)^2 := by
  obtain ⟨ticks,last,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.complete bits tail out (getParse v)
  have he : (fun s => S (parseCode i s))=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail) [] [] out := funext hS
  rw [←he] at hr hc
  obtain ⟨hN,hC⟩ := call_execution (parseCode i) (Label.parse i) (afterParse i)
    getParse putParse (parseCode_injective i) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program (fun _ => rfl)
    (.read (.read .unary)) v S ticks _ hr
  refine ⟨ticks,last,?_,hC.trans_le hc⟩
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none] using hN

/-- Direct `.emit` is the actual padding-preserving readonly metadata copy.
It does not pass Pauli or basis strings through natural-number normalization. -/
theorem metadata_call (i : Fin 5) (v : Local) (S : Bank → List Bool)
    (bits out : List Bool)
    (hS : ∀ s,S (metadataCode i s)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out s) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (2*bits.length+3)
      ⟨some (.metadata i .emit),v,S⟩=
      some ⟨some (afterMetadata i),putIO v none,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (metadataCode i) S
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse++out))⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (2*bits.length+3)
      ⟨some (.metadata i .emit),v,S⟩=
      bits.length*(5*bits.length+2*out.length+12)+7 := by
  obtain ⟨hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits out (getIO v)
  have he : (fun s => S (metadataCode i s))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out := funext hS
  rw [←he] at hr hc
  obtain ⟨hN,hC⟩ := call_execution (metadataCode i) (Label.metadata i) (afterMetadata i)
    getIO putIO (metadataCode_injective i) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
    .emit v S (2*bits.length+3) _ hr
  constructor
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none] using hN
  · exact hC.trans hc

/-- Clearing parser work leaves precisely the two changed physical stacks.
All external metadata and numerical stacks are retained by the real call. -/
theorem parse_call_updated (i : Fin 6) (v : Local) (S : Bank → List Bool)
    (bits tail out : List Bool)
    (hS : ∀ s,S (parseCode i s)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail) [] [] out s) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.parse i (.read (.read .unary))),v,S⟩=
        some ⟨some (afterParse i),putParse v last,
          Function.update (Function.update S .reader tail)
            (parseDestination i) (bits.reverse++out)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.parse i (.read (.read .unary))),v,S⟩≤
        5000*(bits.length+1)*(1+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail).length+out.length)^2 := by
  obtain ⟨ticks,last,hr,hc⟩ := parse_call i v S bits tail out hS
  have hdata : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] (bits.reverse++out)=
      Function.update
        (Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail) [] [] out)
          .reader tail) .output (bits.reverse++out) := by
    funext s
    cases s <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store]
  have hframe : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (parseCode i) S
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] (bits.reverse++out))=
      Function.update (Function.update S .reader tail)
        (parseDestination i) (bits.reverse++out) := by
    rw [hdata,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ (parseCode_injective i),
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ (parseCode_injective i),
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ (parseCode_injective i) hS]
    rfl
  rw [hframe] at hr
  exact ⟨ticks,last,hr,hc⟩

theorem metadata_call_updated (i : Fin 5) (v : Local) (S : Bank → List Bool)
    (bits out : List Bool)
    (hS : ∀ s,S (metadataCode i s)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out s) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (2*bits.length+3)
      ⟨some (.metadata i .emit),v,S⟩=
      some ⟨some (afterMetadata i),putIO v none,
        Function.update S (.builder (.meta i)) (bits.reverse++out)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (2*bits.length+3)
      ⟨some (.metadata i .emit),v,S⟩=
      bits.length*(5*bits.length+2*out.length+12)+7 := by
  obtain ⟨hr,hc⟩ := metadata_call i v S bits out hS
  have hdata : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse++out)=
      Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out) 2 (bits.reverse++out) := by
    funext s
    fin_cases s <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple]
  have hframe : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (metadataCode i) S
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse++out))=
      Function.update S (.builder (.meta i)) (bits.reverse++out) := by
    rw [hdata,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ (metadataCode_injective i),
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ (metadataCode_injective i) hS]
    rfl
  rw [hframe] at hr
  exact ⟨hr,hc⟩

/-- Reverse the actual original combined stream onto the parser's reader.
The initial input tape is consumed and the failed final pop is charged. -/
theorem boot_call (bits : List Bool) (v : Local) :
    let S := Function.update (fun _ : Bank => []) .input bits.reverse
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (bits.length+1) ⟨some (.boot 0),v,S⟩=
      some ⟨some (.parse 0 (.read (.read .unary))),putIO v none,
        Function.update (fun _ : Bank => []) .reader bits⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (bits.length+1) ⟨some (.boot 0),v,S⟩=
      bits.length*(2*bits.length+5)+3 := by
  dsimp only
  let S : Bank → List Bool := Function.update (fun _ => []) .input bits.reverse
  have he : (fun s => S (bootCode s))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits.reverse [] := by
    funext s
    fin_cases s <;> simp [S,bootCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,
    List.length_nil,Nat.add_zero] at hr hc
  rw [←he] at hr hc
  obtain ⟨hN,hC⟩ := call_execution bootCode Label.boot
    (.parse 0 (.read (.read .unary))) getIO putIO bootCode_injective
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) 0 v S (bits.length+1) _ hr
  have hframe : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame bootCode S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] bits)=
      Function.update (fun _ : Bank => []) .reader bits := by
    funext bank
    cases bank
    all_goals first
    | exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at bootCode S _ bootCode_injective 0
    | exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at bootCode S _ bootCode_injective 1
    | (rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside bootCode S _ _ (by
          intro s; fin_cases s <;> simp [bootCode])]; simp [S])
  constructor
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hframe] using hN
  · exact hC.trans hc

private theorem fifth_factors (a b W : ℕ) :
    (a*W^5)*(b*W^5)=(a*b)*W^10 := by ring

/-- The whole numerical producer reaches its first actual TM2 stop with a
uniform accumulated sweep bound, before any native gate bytes are built. -/
theorem numeric_complete : ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
    ∃ ticks v,
      0<ticks ∧ ticks≤C*W^5 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun numericProgram ticks
        (BitStackTM2.boot (RawSchedulePreparedWord.initial A Ω T E Z))=
        some ⟨none,v,NativeWord.numericTapes A Ω T E Z⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock numericProgram ticks
        (BitStackTM2.boot (RawSchedulePreparedWord.initial A Ω T E Z))≤C*W^10 := by
  obtain ⟨Cs,_,hsource⟩ := RawSchedulePreparedWord.complete_prepared_source_execution
  let Ct := (Cs+2)*(2*Cs+29)
  let C := Ct+(Cs+2)
  refine ⟨C,by dsimp only [C,Ct]; positivity,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1
  dsimp only
  let r := (computedRawSchedule A Ω T E Z).value
  let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
  let W := L+r.frequencyBits+1
  let B := Cs*W^5
  let H := 2*L+10+B
  let first := RawSchedulePreparedWord.initial A Ω T E Z
  let last := RawSchedulePreparedWord.final A Ω T E Z
  have hs := hsource A Ω T E Z ha haw he he1 hz hz1
  dsimp only at hs
  have hrun : bitStackRun RawSchedulePreparedWord.program B first=last := hs.1
  have hhalt : RawSchedulePreparedWord.program
      (bitStackRun RawSchedulePreparedWord.program B first).pc=.halt := by
    rw [hrun]
    exact hs.2.1
  have hspace : ∀ j≤B,bitStackStoredBits
      (bitStackRun RawSchedulePreparedWord.program j first)≤H := hs.2.2.2.2
  obtain ⟨j,v,hj,_,_,hrun2,_,_,_,hclock,_,_⟩ :=
    BitStackTM2.bit_stack_tm2_execution.2 RawSchedulePreparedWord.compiled.states 191
      RawSchedulePreparedWord.program RawSchedulePreparedWord.compiled.entry
      first.tapes B H hhalt hspace
  have hactual : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun numericProgram (j+2) (BitStackTM2.boot first)=
      some ⟨none,v,NativeWord.numericTapes A Ω T E Z⟩ := by
    have hr' : bitStackRun RawSchedulePreparedWord.program B
        (⟨RawSchedulePreparedWord.compiled.entry,first.tapes⟩ :
          BitStackConfig RawSchedulePreparedWord.compiled.states 191)=last := hrun
    have hcfg : BitStackTM2.stopped
        (bitStackRun RawSchedulePreparedWord.program B
          (⟨RawSchedulePreparedWord.compiled.entry,first.tapes⟩ :
            BitStackConfig RawSchedulePreparedWord.compiled.states 191)) v=
        (⟨none,v,NativeWord.numericTapes A Ω T E Z⟩ :
          TM2.Cfg (fun _ : Fin 191 => Bool) NumericLabel Symbol) :=
      (congrArg (fun x => BitStackTM2.stopped x v) hr').trans (by rfl)
    exact hrun2.trans (congrArg some hcfg)
  have hW : 1≤W := by dsimp only [W]; omega
  have hL : L≤W := by dsimp only [W]; omega
  have hw5 : W≤W^5 := Nat.le_pow (by decide)
  have hone : 1≤W^5 := Nat.one_le_pow 5 W hW
  have hH : H≤(Cs+12)*W^5 := by
    dsimp only [H,B]
    nlinarith only [hL,hw5,hone]
  have hsteps : j+2≤(Cs+2)*W^5 := by
    change j≤Cs*W^5 at hj
    nlinarith only [hj,hone]
  have hmax : 2*H+5≤(2*Cs+29)*W^5 := by
    nlinarith only [hH,hone]
  have hclock' : (j+2)*(2*H+5)≤Ct*W^10 := by
    calc
      _≤((Cs+2)*W^5)*((2*Cs+29)*W^5) := Nat.mul_le_mul hsteps hmax
      _=Ct*W^10 := fifth_factors (Cs+2) (2*Cs+29) W
  refine ⟨j+2,v,by omega,hsteps.trans (Nat.mul_le_mul_right _ ?_),hactual,
    hclock.trans (hclock'.trans (Nat.mul_le_mul_right _ ?_))⟩
  all_goals dsimp only [C]; omega

theorem pack_call (i : Fin 8) (v : Local) (S : Bank → List Bool)
    (bits out : List Bool)
    (hS : ∀ s,S (frameCode i s)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] out s) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.pack i (.copy false .emit)),v,S⟩=
        some ⟨some (afterPack i),putIO v none,
          Function.update S .packed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.pack i (.copy false .emit)),v,S⟩≤
        10000*(1+bits.length+out.length)^3 := by
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.complete bits out (getIO v)
  have he : (fun s => S (frameCode i s))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] out :=
    funext hS
  rw [←he] at hr hc
  obtain ⟨hN,hC⟩ := call_execution (frameCode i) (Label.pack i) (afterPack i)
    getIO putIO (frameCode_injective i) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program (fun _ => rfl)
    (.copy false .emit) v S ticks _ hr
  have hdata : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out)=
      Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] out)
        .output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out) := by
    funext s
    cases s <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store]
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (frameCode i) S
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store bits.reverse [] [] [] [] (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out))=
      Function.update S .packed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++out) := by
    rw [hdata,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ (frameCode_injective i),
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ (frameCode_injective i) hS]
    rfl
  refine ⟨ticks,?_,hC.trans_le hc⟩
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hN

theorem emitter_call (params : List (List Bool)) (v : Local) (S : Bank → List Bool)
    (hS : ∀ s,S (emitterCode s)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.store (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.initial (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan params 0)) s) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.emitter (.start 0)),v,S⟩=
        some ⟨some cleanupEntry,putEmitter v last,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame emitterCode S
            (Function.update (fun _ => []) (.inl Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.Work.output)
              (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit params 0 [] NativeWord.fixedPlan).reverse)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.emitter (.start 0)),v,S⟩≤
        3000000000000000*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget NativeWord.fixedPlan params 0)^12 := by
  obtain ⟨ticks,last,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.complete NativeWord.fixedPlan params 0 (getEmitter v)
  have he : (fun s => S (emitterCode s))=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.store (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.initial (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan params 0)) :=
    funext hS
  rw [←he] at hr hc
  obtain ⟨hN,hC⟩ := call_execution emitterCode Label.emitter cleanupEntry
    getEmitter putEmitter emitterCode_injective (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.program (fun _ => rfl)
    (.start 0) v S ticks _ hr
  refine ⟨ticks,last,?_,hC.trans_le hc⟩
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.output_store] using hN

theorem cleanup_call (i : Fin cleanupBanks.length) (v : Local) (S : Bank → List Bool) :
    let bank := cleanupCode i 0
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((S bank).length+1) ⟨some (.cleanup i 0),v,S⟩=
      some ⟨some (afterCleanup i),putIO v none,Function.update S bank []⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((S bank).length+1) ⟨some (.cleanup i 0),v,S⟩=
      (S bank).length^2+3*(S bank).length+3 := by
  dsimp only
  let bits := S (cleanupCode i 0)
  have hinj : Function.Injective (cleanupCode i) := fun _ _ _ => Subsingleton.elim _ _
  have he : (fun s => S (cleanupCode i s))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits := by
    funext s
    have hs : s=0 := Subsingleton.elim _ _
    subst s
    rfl
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run bits (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock bits (getIO v)
  rw [←he] at hr hc
  obtain ⟨hN,hC⟩ := call_execution (cleanupCode i) (Label.cleanup i) (afterCleanup i)
    getIO putIO hinj (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) 0 v S (bits.length+1) _ hr
  have hdata : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []=
      Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits) 0 [] := by
    funext s
    have hs : s=0 := Subsingleton.elim _ _
    subst s
    rfl
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (cleanupCode i) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack [])=
      Function.update S (cleanupCode i 0) [] := by
    rw [hdata,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ hinj,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ hinj (fun s => congrFun he s)]
  constructor
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hN
  · exact hC.trans hc

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


def framedParseCost (bits tail : List Bool) : ℕ :=
  5000*(bits.length+1)*(1+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail).length)^2

theorem parse_six (fields : Fin 6 → List Bool) (v : Local) :
    let tail6 : List Bool := []
    let tail5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 5)++tail6
    let tail4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 4)++tail5
    let tail3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 3)++tail4
    let tail2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 2)++tail3
    let tail1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 1)++tail2
    let tail0 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 0)++tail1
    let S0 := Function.update (fun _ : Bank => []) .reader tail0
    let S1 := Function.update (Function.update S0 .reader tail1)
      (parseDestination 0) (fields 0).reverse
    let S2 := Function.update (Function.update S1 .reader tail2)
      (parseDestination 1) (fields 1).reverse
    let S3 := Function.update (Function.update S2 .reader tail3)
      (parseDestination 2) (fields 2).reverse
    let S4 := Function.update (Function.update S3 .reader tail4)
      (parseDestination 3) (fields 3).reverse
    let S5 := Function.update (Function.update S4 .reader tail5)
      (parseDestination 4) (fields 4).reverse
    let S6 := Function.update (Function.update S5 .reader tail6)
      (parseDestination 5) (fields 5).reverse
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.parse 0 (.read (.read .unary))),v,S0⟩=
        some ⟨some (.metadata 0 .emit),putParse v last,S6⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.parse 0 (.read (.read .unary))),v,S0⟩≤
        framedParseCost (fields 0) tail1+framedParseCost (fields 1) tail2+framedParseCost (fields 2) tail3+framedParseCost (fields 3) tail4+framedParseCost (fields 4) tail5+framedParseCost (fields 5) tail6 := by
  dsimp only
  let tail6 : List Bool := []
  let tail5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 5)++tail6
  let tail4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 4)++tail5
  let tail3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 3)++tail4
  let tail2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 2)++tail3
  let tail1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 1)++tail2
  let tail0 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 0)++tail1
  let S0 := Function.update (fun _ : Bank => []) .reader tail0
  let S1 := Function.update (Function.update S0 .reader tail1)
    (parseDestination 0) (fields 0).reverse
  let S2 := Function.update (Function.update S1 .reader tail2)
    (parseDestination 1) (fields 1).reverse
  let S3 := Function.update (Function.update S2 .reader tail3)
    (parseDestination 2) (fields 2).reverse
  let S4 := Function.update (Function.update S3 .reader tail4)
    (parseDestination 3) (fields 3).reverse
  let S5 := Function.update (Function.update S4 .reader tail5)
    (parseDestination 4) (fields 4).reverse
  let S6 := Function.update (Function.update S5 .reader tail6)
    (parseDestination 5) (fields 5).reverse
  let v0 := v
  obtain ⟨ticks0,last0,hr0,hc0⟩ := parse_call_updated 0 v0 S0 (fields 0) tail1 [] (by
    intro s
    cases s <;> simp [parseCode,parseDestination,S0,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,tail0])
  let v1 := putParse v0 last0
  have e0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.parse 0 (.read (.read .unary))),v0,S0⟩
      ⟨some (.parse 1 (.read (.read .unary))),v1,S1⟩ (framedParseCost (fields 0) tail1) := by
    refine ⟨ticks0,?_,?_⟩
    · simpa [afterParse,S1,v1] using hr0
    · simpa only [List.length_nil,Nat.add_zero,framedParseCost] using hc0
  obtain ⟨ticks1,last1,hr1,hc1⟩ := parse_call_updated 1 v1 S1 (fields 1) tail2 [] (by
    intro s
    cases s <;> simp [parseCode,parseDestination,S0,S1,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,tail1])
  let v2 := putParse v1 last1
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.parse 1 (.read (.read .unary))),v1,S1⟩
      ⟨some (.parse 2 (.read (.read .unary))),v2,S2⟩ (framedParseCost (fields 1) tail2) := by
    refine ⟨ticks1,?_,?_⟩
    · simpa [afterParse,S2,v2] using hr1
    · simpa only [List.length_nil,Nat.add_zero,framedParseCost] using hc1
  obtain ⟨ticks2,last2,hr2,hc2⟩ := parse_call_updated 2 v2 S2 (fields 2) tail3 [] (by
    intro s
    cases s <;> simp [parseCode,parseDestination,S0,S1,S2,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,tail2])
  let v3 := putParse v2 last2
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.parse 2 (.read (.read .unary))),v2,S2⟩
      ⟨some (.parse 3 (.read (.read .unary))),v3,S3⟩ (framedParseCost (fields 2) tail3) := by
    refine ⟨ticks2,?_,?_⟩
    · simpa [afterParse,S3,v3] using hr2
    · simpa only [List.length_nil,Nat.add_zero,framedParseCost] using hc2
  obtain ⟨ticks3,last3,hr3,hc3⟩ := parse_call_updated 3 v3 S3 (fields 3) tail4 [] (by
    intro s
    cases s <;> simp [parseCode,parseDestination,S0,S1,S2,S3,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,tail3])
  let v4 := putParse v3 last3
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.parse 3 (.read (.read .unary))),v3,S3⟩
      ⟨some (.parse 4 (.read (.read .unary))),v4,S4⟩ (framedParseCost (fields 3) tail4) := by
    refine ⟨ticks3,?_,?_⟩
    · simpa [afterParse,S4,v4] using hr3
    · simpa only [List.length_nil,Nat.add_zero,framedParseCost] using hc3
  obtain ⟨ticks4,last4,hr4,hc4⟩ := parse_call_updated 4 v4 S4 (fields 4) tail5 [] (by
    intro s
    cases s <;> simp [parseCode,parseDestination,S0,S1,S2,S3,S4,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,tail4])
  let v5 := putParse v4 last4
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.parse 4 (.read (.read .unary))),v4,S4⟩
      ⟨some (.parse 5 (.read (.read .unary))),v5,S5⟩ (framedParseCost (fields 4) tail5) := by
    refine ⟨ticks4,?_,?_⟩
    · simpa [afterParse,S5,v5] using hr4
    · simpa only [List.length_nil,Nat.add_zero,framedParseCost] using hc4
  obtain ⟨ticks5,last5,hr5,hc5⟩ := parse_call_updated 5 v5 S5 (fields 5) tail6 [] (by
    intro s
    cases s <;> simp [parseCode,parseDestination,S0,S1,S2,S3,S4,S5,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,tail5])
  let v6 := putParse v5 last5
  have e5 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.parse 5 (.read (.read .unary))),v5,S5⟩
      ⟨some (.metadata 0 .emit),v6,S6⟩ (framedParseCost (fields 5) tail6) := by
    refine ⟨ticks5,?_,?_⟩
    · simpa [afterParse,S6,v6] using hr5
    · simpa only [List.length_nil,Nat.add_zero,framedParseCost] using hc5
  obtain ⟨ticks,hr,hc⟩ := (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5)
  refine ⟨ticks,last5,?_,hc⟩
  simpa only [v6,v5,v4,v3,v2,v1,v0,putParse] using hr

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


def metadataCopyCost (bits : List Bool) : ℕ := bits.length*(5*bits.length+12)+7

theorem metadata_five (values : Fin 5 → List Bool) (v : Local) (S : Bank → List Bool)
    (hreverse : ∀ i,S (.metadataReverse i)=(values i).reverse)
    (hempty : ∀ i,S (.builder (.meta i))=[])
    (hrestore : S .copyRestore=[]) :
    let S1 := Function.update S (.builder (.meta 0)) (values 0)
    let S2 := Function.update S1 (.builder (.meta 1)) (values 1)
    let S3 := Function.update S2 (.builder (.meta 2)) (values 2)
    let S4 := Function.update S3 (.builder (.meta 3)) (values 3)
    let S5 := Function.update S4 (.builder (.meta 4)) (values 4)
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.metadata 0 .emit),v,S⟩=
        some ⟨some (.numeric none),putIO v none,S5⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.metadata 0 .emit),v,S⟩≤
        metadataCopyCost (values 0)+metadataCopyCost (values 1)+
        metadataCopyCost (values 2)+metadataCopyCost (values 3)+metadataCopyCost (values 4) := by
  dsimp only
  let S1 := Function.update S (.builder (.meta 0)) (values 0)
  let S2 := Function.update S1 (.builder (.meta 1)) (values 1)
  let S3 := Function.update S2 (.builder (.meta 2)) (values 2)
  let S4 := Function.update S3 (.builder (.meta 3)) (values 3)
  let S5 := Function.update S4 (.builder (.meta 4)) (values 4)
  let v' := putIO v none
  obtain ⟨hr0,hc0⟩ := metadata_call_updated 0 v S (values 0).reverse [] (by
    intro s
    fin_cases s <;> simp [metadataCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,hreverse,hempty,hrestore])
  have e0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.metadata 0 .emit),v,S⟩
      ⟨some (.metadata 1 .emit),v',S1⟩ (metadataCopyCost (values 0)) := by
    refine ⟨2*(values 0).reverse.length+3,?_,?_⟩
    · simpa [afterMetadata,S1,v',putIO] using hr0
    · simpa only [List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,metadataCopyCost] using hc0.le
  obtain ⟨hr1,hc1⟩ := metadata_call_updated 1 v' S1 (values 1).reverse [] (by
    intro s
    fin_cases s <;> simp [metadataCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,S1,hreverse,hempty,hrestore])
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.metadata 1 .emit),v',S1⟩
      ⟨some (.metadata 2 .emit),v',S2⟩ (metadataCopyCost (values 1)) := by
    refine ⟨2*(values 1).reverse.length+3,?_,?_⟩
    · simpa [afterMetadata,S2,v',putIO] using hr1
    · simpa only [List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,metadataCopyCost] using hc1.le
  obtain ⟨hr2,hc2⟩ := metadata_call_updated 2 v' S2 (values 2).reverse [] (by
    intro s
    fin_cases s <;> simp [metadataCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,S1,S2,hreverse,hempty,hrestore])
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.metadata 2 .emit),v',S2⟩
      ⟨some (.metadata 3 .emit),v',S3⟩ (metadataCopyCost (values 2)) := by
    refine ⟨2*(values 2).reverse.length+3,?_,?_⟩
    · simpa [afterMetadata,S3,v',putIO] using hr2
    · simpa only [List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,metadataCopyCost] using hc2.le
  obtain ⟨hr3,hc3⟩ := metadata_call_updated 3 v' S3 (values 3).reverse [] (by
    intro s
    fin_cases s <;> simp [metadataCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,S1,S2,S3,hreverse,hempty,hrestore])
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.metadata 3 .emit),v',S3⟩
      ⟨some (.metadata 4 .emit),v',S4⟩ (metadataCopyCost (values 3)) := by
    refine ⟨2*(values 3).reverse.length+3,?_,?_⟩
    · simpa [afterMetadata,S4,v',putIO] using hr3
    · simpa only [List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,metadataCopyCost] using hc3.le
  obtain ⟨hr4,hc4⟩ := metadata_call_updated 4 v' S4 (values 4).reverse [] (by
    intro s
    fin_cases s <;> simp [metadataCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,S1,S2,S3,S4,hreverse,hempty,hrestore])
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.metadata 4 .emit),v',S4⟩
      ⟨some (.numeric none),v',S5⟩ (metadataCopyCost (values 4)) := by
    refine ⟨2*(values 4).reverse.length+3,?_,?_⟩
    · simpa [afterMetadata,S5,v',putIO] using hr4
    · simpa only [List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,metadataCopyCost] using hc4.le
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


def inputFields (number : List Bool) (values : Fin 5 → List Bool) : Fin 6 → List Bool :=
  ![number,values 0,values 1,values 2,values 3,values 4]

def framedFields (number : List Bool) (values : Fin 5 → List Bool) : List Bool :=
  [number,values 0,values 1,values 2,values 3,values 4].flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed

def parsedInputStore (number : List Bool) (values : Fin 5 → List Bool) : Bank → List Bool
  | .builder (.numeric i) => if i=184 then number.reverse else []
  | .metadataReverse i => (values i).reverse
  | _ => []

def numericInputStore (number : List Bool) (values : Fin 5 → List Bool) : Bank → List Bool
  | .builder (.numeric i) => if i=184 then number.reverse else []
  | .builder (.meta i) => values i
  | .metadataReverse i => (values i).reverse
  | _ => []

def parseInputCost (fields : Fin 6 → List Bool) : ℕ :=
  let tail6 : List Bool := []
  let tail5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 5)++tail6
  let tail4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 4)++tail5
  let tail3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 3)++tail4
  let tail2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 2)++tail3
  let tail1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 1)++tail2
  framedParseCost (fields 0) tail1+framedParseCost (fields 1) tail2+framedParseCost (fields 2) tail3+framedParseCost (fields 3) tail4+framedParseCost (fields 4) tail5+framedParseCost (fields 5) tail6

theorem parse_input_complete (number : List Bool) (values : Fin 5 → List Bool) (v : Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.parse 0 (.read (.read .unary))),v,
          Function.update (fun _ : Bank => []) .reader (framedFields number values)⟩=
        some ⟨some (.metadata 0 .emit),putParse v last,parsedInputStore number values⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.parse 0 (.read (.read .unary))),v,
          Function.update (fun _ : Bank => []) .reader (framedFields number values)⟩≤
        parseInputCost (inputFields number values) := by
  let fields := inputFields number values
  let tail6 : List Bool := []
  let tail5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 5)++tail6
  let tail4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 4)++tail5
  let tail3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 3)++tail4
  let tail2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 2)++tail3
  let tail1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 1)++tail2
  let tail0 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 0)++tail1
  let S0 := Function.update (fun _ : Bank => []) .reader tail0
  let S1 := Function.update (Function.update S0 .reader tail1) (parseDestination 0) (fields 0).reverse
  let S2 := Function.update (Function.update S1 .reader tail2) (parseDestination 1) (fields 1).reverse
  let S3 := Function.update (Function.update S2 .reader tail3) (parseDestination 2) (fields 2).reverse
  let S4 := Function.update (Function.update S3 .reader tail4) (parseDestination 3) (fields 3).reverse
  let S5 := Function.update (Function.update S4 .reader tail5) (parseDestination 4) (fields 4).reverse
  let S6 := Function.update (Function.update S5 .reader tail6) (parseDestination 5) (fields 5).reverse
  obtain ⟨ticks,last,hr,hc⟩ := parse_six fields v
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.parse 0 (.read (.read .unary))),v,S0⟩=
    some ⟨some (.metadata 0 .emit),putParse v last,S6⟩ at hr
  have hfinal : S6=parsedInputStore number values := by
    funext bank
    cases bank with
    | builder b =>
      cases b with
      | numeric i =>
        by_cases hi : i=184
        · subst i
          simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination,fields,inputFields]
        · simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination,fields,inputFields,hi]
      | «meta» i => simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination]
      | work w => simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination]
    | metadataReverse i =>
      fin_cases i <;> simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination,fields,inputFields]
    | input | reader | packed | copyRestore =>
      simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination,tail6]
    | parseWork s => simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination]
    | frameWork s => simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination]
    | emitter s => simp [S6,S5,S4,S3,S2,S1,S0,parsedInputStore,parseDestination]
  have hstart : S0=Function.update (fun _ : Bank => []) .reader (framedFields number values) := by
    simp [S0,tail0,tail1,tail2,tail3,tail4,tail5,tail6,fields,inputFields,framedFields,
      List.flatMap_cons,List.flatMap_nil]
  rw [hfinal,hstart] at hr
  refine ⟨ticks,last,hr,?_⟩
  simpa only [parseInputCost,←hstart] using hc

theorem metadata_input_complete (number : List Bool) (values : Fin 5 → List Bool) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.metadata 0 .emit),v,parsedInputStore number values⟩=
        some ⟨some (.numeric none),putIO v none,numericInputStore number values⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.metadata 0 .emit),v,parsedInputStore number values⟩≤
        metadataCopyCost (values 0)+metadataCopyCost (values 1)+metadataCopyCost (values 2)+
          metadataCopyCost (values 3)+metadataCopyCost (values 4) := by
  obtain ⟨ticks,hr,hc⟩ := metadata_five values v (parsedInputStore number values)
    (fun _ => rfl) (fun _ => rfl) rfl
  have hfinal :
      Function.update (Function.update (Function.update (Function.update
        (Function.update (parsedInputStore number values) (.builder (.meta 0)) (values 0))
        (.builder (.meta 1)) (values 1)) (.builder (.meta 2)) (values 2))
        (.builder (.meta 3)) (values 3)) (.builder (.meta 4)) (values 4)=
      numericInputStore number values := by
    funext bank
    cases bank with
    | builder b =>
      cases b with
      | numeric i => simp [parsedInputStore,numericInputStore]
      | «meta» i => fin_cases i <;> simp [numericInputStore]
      | work w => simp [parsedInputStore,numericInputStore]
    | metadataReverse i => simp [parsedInputStore,numericInputStore]
    | input | reader | packed | copyRestore => simp [parsedInputStore,numericInputStore]
    | parseWork s => simp [parsedInputStore,numericInputStore]
    | frameWork s => simp [parsedInputStore,numericInputStore]
    | emitter s => simp [parsedInputStore,numericInputStore]
  rw [hfinal] at hr
  exact ⟨ticks,hr,hc⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


theorem initial_numeric_tapes (A Ω T E Z : BinaryRationalInput) (i : Fin 191) :
    (RawSchedulePreparedWord.initial A Ω T E Z).tapes i=
      if i=184 then (rawScheduleInputStream A Ω T E Z).reverse else [] := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (@Fin.snoc 190 (fun _ : Fin 191 => List Bool)
      (RawSchedulePreparedWord.sourceFrame A Ω T E Z) [] (Fin.last 190))=[]
    simp only [Fin.snoc_last]
  · change (@Fin.snoc 190 (fun _ : Fin 191 => List Bool)
      (RawSchedulePreparedWord.sourceFrame A Ω T E Z) [] j.castSucc)=_
    rw [Fin.snoc_castSucc]
    by_cases hj : j=RawScheduleProducer.reg 184
    · subst j
      rfl
    · have hj' : j.castSucc≠(184 : Fin 191) := by
        intro h
        apply hj
        apply Fin.castSucc_injective 190
        exact h.trans (by decide)
      simp only [RawSchedulePreparedWord.sourceFrame,Function.update_of_ne hj,if_neg hj']

theorem numeric_input_complete : ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ)
      (v : Local),getIO v=none →
    let r := (computedRawSchedule A Ω T E Z).value
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
    let S := numericInputStore (rawScheduleInputStream A Ω T E Z)
      (NativeWord.metadata n p q i₀ rounds)
    ∃ ticks last,
      0<ticks ∧ ticks≤C*W^5 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.numeric none),v,S⟩=
        some (NativeWord.numericCheckpoint A Ω T E Z n p q i₀ rounds (putIO v last)) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.numeric none),v,S⟩≤C*W^10 := by
  obtain ⟨C,hC,hnum⟩ := numeric_complete
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds v hio
  dsimp only
  let S := numericInputStore (rawScheduleInputStream A Ω T E Z)
    (NativeWord.metadata n p q i₀ rounds)
  obtain ⟨ticks,last,ht,hb,hr,hc⟩ := hnum A Ω T E Z ha haw he he1 hz hz1
  have heq : (fun i => S (numericCode i))=(RawSchedulePreparedWord.initial A Ω T E Z).tapes := by
    funext i
    rw [initial_numeric_tapes]
    rfl
  have hfirst : (⟨some none,getIO v,fun i => S (numericCode i)⟩ :
      TM2.Cfg (fun _ : Fin 191 => Bool) NumericLabel Symbol)=
      BitStackTM2.boot (RawSchedulePreparedWord.initial A Ω T E Z) := by
    rw [hio,heq]
    rfl
  rw [←hfirst] at hr hc
  obtain ⟨hN,hC⟩ := call_execution numericCode Label.numeric
    (.builder NativeWordBuilder.entry) getIO putIO numericCode_injective
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) numericProgram
    (fun _ => rfl) none v S ticks _ hr
  have hframe : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame numericCode S (NativeWord.numericTapes A Ω T E Z)=
      NativeWord.numericCheckpointStore A Ω T E Z n p q i₀ rounds := by
    funext bank
    cases bank with
    | builder b =>
      cases b with
      | numeric i => exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at numericCode S _ numericCode_injective i
      | «meta» i =>
        rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside numericCode S _ _ (by intro j; simp [numericCode])]
        rfl
      | work w =>
        rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside numericCode S _ _ (by intro j; simp [numericCode])]
        rfl
    | metadataReverse i =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside numericCode S _ _ (by intro j; simp [numericCode])]
      rfl
    | input | reader | packed | copyRestore =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside numericCode S _ _ (by intro j; simp [numericCode])]
      rfl
    | parseWork s =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside numericCode S _ _ (by intro j; simp [numericCode])]
      rfl
    | frameWork s =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside numericCode S _ _ (by intro j; simp [numericCode])]
      rfl
    | emitter s =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside numericCode S _ _ (by intro j; simp [numericCode])]
      rfl
  refine ⟨ticks,last,ht,hb,?_,hC.trans_le hc⟩
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hframe,
    NativeWord.numericCheckpoint] using hN

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


theorem prependLiteral_step (bits : List Bool) (bank : Bank)
    (q : TM2.Stmt (fun _ : Bank => Bool) Label Local)
    (v : Local) (S : Bank → List Bool) :
    TM2.stepAux (prependLiteral bits bank q) v S=
      TM2.stepAux q v (Function.update S bank (bits++S bank)) := by
  induction bits generalizing q with
  | nil => simp only [prependLiteral,List.foldl_nil,List.nil_append,Function.update_eq_self]
  | cons b bs ih =>
    change TM2.stepAux (prependLiteral bs bank (.push bank (fun _ => b) q)) v S=_
    rw [ih]
    simp only [TM2.stepAux,Function.update_self,Function.update_idem,List.cons_append]

theorem seed_run (v : Local) (S : Bank → List Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .seed,v,S⟩=
      some ⟨some (.pack 7 (.copy false .emit)),v,
        Function.update S .packed (false::S .packed)⟩ := rfl

theorem prefix_run (v : Local) (S : Bank → List Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .prefix,v,S⟩=
      some ⟨some (.toEmitter 0),v,
        Function.update S .packed (fixedPrefix++S .packed)⟩ := by
  change some (TM2.stepAux (program .prefix) v S)=_
  rw [program,prependLiteral_step]
  rfl

theorem to_emitter_call (v : Local) (S : Bank → List Bool)
    (bits : List Bool) (hinput : S .packed=bits)
    (houtput : S emitterInputBank=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (bits.length+1) ⟨some (.toEmitter 0),v,S⟩=
      some ⟨some (.emitter (.start 0)),putIO v none,
        Function.update (Function.update S .packed []) emitterInputBank bits.reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (bits.length+1) ⟨some (.toEmitter 0),v,S⟩=
      bits.length*(2*bits.length+5)+3 := by
  have he : (fun s => S (emitterTransferCode s))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits [] := by
    funext s
    fin_cases s <;> simp [emitterTransferCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,hinput,houtput]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO v)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  rw [←he] at hr hc
  obtain ⟨hN,hC⟩ := call_execution emitterTransferCode Label.toEmitter (.emitter (.start 0))
    getIO putIO emitterTransferCode_injective (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    0 v S (bits.length+1) _ hr
  have hdata : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] bits.reverse=
      Function.update (Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits []) 0 []) 1 bits.reverse := by
    funext s
    fin_cases s <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair]
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame emitterTransferCode S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] bits.reverse)=
      Function.update (Function.update S .packed []) emitterInputBank bits.reverse := by
    rw [hdata,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ emitterTransferCode_injective,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ emitterTransferCode_injective,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ emitterTransferCode_injective (fun s => congrFun he s)]
    rfl
  constructor
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hN
  · exact hC.trans hc

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


def clearedBanks (S : Bank → List Bool) (banks : List Bank) : Bank → List Bool :=
  banks.foldl (fun T bank => Function.update T bank []) S

def cleanupAt (i : ℕ) : Label :=
  if h : i<cleanupBanks.length then .cleanup ⟨i,h⟩ 0 else .done

private theorem cleanup_segment (remaining : ℕ) :
    ∀ start,start+remaining=cleanupBanks.length →
    ∀ (v : Local) (S : Bank → List Bool) (H : ℕ),
      (∀ bank,(S bank).length≤H) →
      ∃ ticks last,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (cleanupAt start),v,S⟩=
          some ⟨some .done,last,clearedBanks S (cleanupBanks.drop start)⟩ ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (cleanupAt start),v,S⟩≤
          remaining*(H^2+3*H+3) := by
  induction remaining with
  | zero =>
    intro start hend v S H hS
    have he : start=cleanupBanks.length := by omega
    subst start
    refine ⟨0,v,?_,?_⟩
    · change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 0 ⟨some .done,v,S⟩=some ⟨some .done,v,S⟩
      rfl
    · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Nat.zero_mul,le_refl]
  | succ remaining ih =>
    intro start hend v S H hS
    have hlt : start<cleanupBanks.length := by omega
    let index : Fin cleanupBanks.length := ⟨start,hlt⟩
    let bank := cleanupCode index 0
    let S1 := Function.update S bank []
    have hS1 : ∀ b,(S1 b).length≤H := by
      intro b
      by_cases hb : b=bank
      · simp [S1,hb]
      · simpa only [S1,Function.update_of_ne hb] using hS b
    obtain ⟨hr,hc⟩ := cleanup_call index v S
    obtain ⟨tailTicks,last,hTail,hTailCost⟩ :=
      ih (start+1) (by omega) (putIO v none) S1 H hS1
    have eDrain : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (cleanupAt start),v,S⟩
        ⟨some (cleanupAt (start+1)),putIO v none,S1⟩ (H^2+3*H+3) := by
      refine ⟨(S bank).length+1,?_,?_⟩
      · simpa [cleanupAt,afterCleanup,index,hlt,S1,bank] using hr
      · rw [cleanupAt,dif_pos hlt]
        change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((S (cleanupCode index 0)).length+1)
          ⟨some (.cleanup index 0),v,S⟩≤_
        rw [hc]
        have hl := hS bank
        have hsq := Nat.pow_le_pow_left hl 2
        nlinarith only [hl,hsq]
    have eTail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        ⟨some (cleanupAt (start+1)),putIO v none,S1⟩
        ⟨some .done,last,clearedBanks S1 (cleanupBanks.drop (start+1))⟩
        (remaining*(H^2+3*H+3)) := ⟨tailTicks,hTail,hTailCost⟩
    obtain ⟨ticks,hRun,hCost⟩ := eDrain.trans eTail
    have hclear : clearedBanks S1 (cleanupBanks.drop (start+1))=
        clearedBanks S (cleanupBanks.drop start) := by
      rw [List.drop_eq_getElem_cons hlt]
      rfl
    rw [hclear] at hRun
    refine ⟨ticks,last,hRun,?_⟩
    simpa only [Nat.succ_mul,Nat.add_comm] using hCost

theorem cleanup_complete (v : Local) (S : Bank → List Bool) (H : ℕ)
    (hS : ∀ bank,(S bank).length≤H) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some cleanupEntry,v,S⟩=
        some ⟨some .done,last,clearedBanks S cleanupBanks⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some cleanupEntry,v,S⟩≤
        cleanupBanks.length*(H^2+3*H+3) := by
  simpa only [cleanupAt,cleanupEntry,List.drop_zero] using
    cleanup_segment cleanupBanks.length 0 (by omega) v S H hS

private theorem clearedBanks_at (S : Bank → List Bool) (banks : List Bank) (bank : Bank) :
    clearedBanks S banks bank=if bank∈banks then [] else S bank := by
  induction banks generalizing S with
  | nil => simp [clearedBanks]
  | cons b bs ih =>
    change clearedBanks (Function.update S b []) bs bank=_
    rw [ih]
    by_cases hb : bank∈bs
    · simp [hb]
    · by_cases he : bank=b
      · subst bank
        simp [hb]
      · simp [hb,he]

private theorem builder_in_cleanup (b : NativeWordBuilder.Bank) :
    Bank.builder b∈cleanupBanks := by
  cases b with
  | numeric i => simp [cleanupBanks,NativeWordBuilder.banks]
  | «meta» i => simp [cleanupBanks,NativeWordBuilder.banks]
  | work w => cases w <;> simp [cleanupBanks,NativeWordBuilder.banks,NativeWordBuilder.workList]

private theorem metadata_in_cleanup (i : Fin 5) : Bank.metadataReverse i∈cleanupBanks := by
  simp [cleanupBanks]

private theorem emitter_not_cleanup (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Slot) : Bank.emitter s∉cleanupBanks := by
  simp [cleanupBanks]

def postEmitterStore (builder : NativeWordBuilder.Bank → List Bool)
    (metadata : Fin 5 → List Bool) (output : List Bool) : Bank → List Bool
  | .builder b => builder b
  | .metadataReverse i => metadata i
  | .emitter (.inl .output) => output.reverse
  | _ => []

theorem cleared_postEmitterStore (builder : NativeWordBuilder.Bank → List Bool)
    (metadata : Fin 5 → List Bool) (output : List Bool) :
    clearedBanks (postEmitterStore builder metadata output) cleanupBanks=
      Function.update (fun _ : Bank => []) outputBank output.reverse := by
  funext bank
  rw [clearedBanks_at]
  cases bank with
  | builder b => simp [builder_in_cleanup,outputBank]
  | metadataReverse i => simp [metadata_in_cleanup,outputBank]
  | emitter s =>
    rw [if_neg (emitter_not_cleanup s)]
    cases s with
    | inl w => cases w <;> simp [postEmitterStore,outputBank]
    | inr a => simp [postEmitterStore,outputBank]
  | input | reader | packed | copyRestore => simp [postEmitterStore,outputBank]
  | parseWork s => simp [postEmitterStore,outputBank]
  | frameWork s => simp [postEmitterStore,outputBank]

theorem cleanup_and_stop (v : Local) (builder : NativeWordBuilder.Bank → List Bool)
    (metadata : Fin 5 → List Bool) (output : List Bool) (H : ℕ)
    (hS : ∀ bank,(postEmitterStore builder metadata output bank).length≤H) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some cleanupEntry,v,postEmitterStore builder metadata output⟩=
        some (final output last) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some cleanupEntry,v,postEmitterStore builder metadata output⟩≤
        cleanupBanks.length*(H^2+3*H+3)+1 := by
  obtain ⟨ticks,last,hr,hc⟩ := cleanup_complete v _ H hS
  rw [cleared_postEmitterStore] at hr
  refine ⟨ticks+1,last,?_,?_⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some]
    rfl
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program ticks 1 _ _ hr]
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks _+1≤_
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


private theorem pack_projection (params : Fin 8 → List Bool) (S : Bank → List Bool)
    (hsource : ∀ i,S (parameterSource i)=(params i).reverse)
    (hwork : ∀ s,S (.frameWork s)=[]) (i : Fin 8) (out : List Bool) :
    ∀ s,(Function.update S .packed out) (frameCode i s)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store (params i).reverse [] [] [] [] out s := by
  intro s
  cases s with
  | source =>
    have hne : parameterSource i≠.packed := by
      unfold parameterSource
      split <;> simp
    simpa only [frameCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store,Function.update_of_ne hne] using hsource i
  | output => simp [frameCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store]
  | restore => simpa [frameCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .restore
  | copy => simpa [frameCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .copy
  | count => simpa [frameCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .count
  | temporary => simpa [frameCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .temporary
  | markers => simpa [frameCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .markers
  | header => simpa [frameCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.store] using hwork .header

def packInputCost (params : Fin 8 → List Bool) : ℕ :=
  let out0 : List Bool := [false]
  let out1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 7)++out0
  let out2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 6)++out1
  let out3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)++out2
  let out4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)++out3
  let out5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 3)++out4
  let out6 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 2)++out5
  let out7 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 1)++out6
  4+10000*(1+(params 7).length+out0.length)^3+10000*(1+(params 6).length+out1.length)^3+10000*(1+(params 5).length+out2.length)^3+10000*(1+(params 4).length+out3.length)^3+10000*(1+(params 3).length+out4.length)^3+10000*(1+(params 2).length+out5.length)^3+10000*(1+(params 1).length+out6.length)^3+10000*(1+(params 0).length+out7.length)^3

theorem pack_eight (params : Fin 8 → List Bool) (v : Local) (S : Bank → List Bool)
    (hsource : ∀ i,S (parameterSource i)=(params i).reverse)
    (hwork : ∀ s,S (.frameWork s)=[]) (hpacked : S .packed=[]) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some .seed,v,S⟩=
        some ⟨some .prefix,putIO v none,
          Function.update S .packed
            ([params 0,params 1,params 2,params 3,params 4,params 5,params 6,params 7].flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed++[false])⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some .seed,v,S⟩≤packInputCost params := by
  let out0 : List Bool := [false]
  let out1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 7)++out0
  let out2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 6)++out1
  let out3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)++out2
  let out4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)++out3
  let out5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 3)++out4
  let out6 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 2)++out5
  let out7 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 1)++out6
  let out8 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 0)++out7
  let S0 := Function.update S .packed out0
  let S1 := Function.update S .packed out1
  let S2 := Function.update S .packed out2
  let S3 := Function.update S .packed out3
  let S4 := Function.update S .packed out4
  let S5 := Function.update S .packed out5
  let S6 := Function.update S .packed out6
  let S7 := Function.update S .packed out7
  let S8 := Function.update S .packed out8
  let v' := putIO v none
  have eSeed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .seed,v,S⟩
      ⟨some (.pack 7 (.copy false .emit)),v,S0⟩ 4 := by
    refine ⟨1,?_,?_⟩
    · simpa only [hpacked,S0,out0] using seed_run v S
    · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hpacked]
  obtain ⟨ticks0,hr0,hc0⟩ := pack_call 7 v S0 (params 7) out0
    (pack_projection params S hsource hwork 7 out0)
  have e0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack 7 (.copy false .emit)),v,S0⟩
      ⟨some (.pack 6 (.copy false .emit)),v',S1⟩ (10000*(1+(params 7).length+out0.length)^3) := by
    refine ⟨ticks0,?_,hc0⟩
    simpa [afterPack,S0,S1,out1,v',putIO] using hr0
  obtain ⟨ticks1,hr1,hc1⟩ := pack_call 6 v' S1 (params 6) out1
    (pack_projection params S hsource hwork 6 out1)
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack 6 (.copy false .emit)),v',S1⟩
      ⟨some (.pack 5 (.copy false .emit)),v',S2⟩ (10000*(1+(params 6).length+out1.length)^3) := by
    refine ⟨ticks1,?_,hc1⟩
    simpa [afterPack,S1,S2,out2,v',putIO] using hr1
  obtain ⟨ticks2,hr2,hc2⟩ := pack_call 5 v' S2 (params 5) out2
    (pack_projection params S hsource hwork 5 out2)
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack 5 (.copy false .emit)),v',S2⟩
      ⟨some (.pack 4 (.copy false .emit)),v',S3⟩ (10000*(1+(params 5).length+out2.length)^3) := by
    refine ⟨ticks2,?_,hc2⟩
    simpa [afterPack,S2,S3,out3,v',putIO] using hr2
  obtain ⟨ticks3,hr3,hc3⟩ := pack_call 4 v' S3 (params 4) out3
    (pack_projection params S hsource hwork 4 out3)
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack 4 (.copy false .emit)),v',S3⟩
      ⟨some (.pack 3 (.copy false .emit)),v',S4⟩ (10000*(1+(params 4).length+out3.length)^3) := by
    refine ⟨ticks3,?_,hc3⟩
    simpa [afterPack,S3,S4,out4,v',putIO] using hr3
  obtain ⟨ticks4,hr4,hc4⟩ := pack_call 3 v' S4 (params 3) out4
    (pack_projection params S hsource hwork 3 out4)
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack 3 (.copy false .emit)),v',S4⟩
      ⟨some (.pack 2 (.copy false .emit)),v',S5⟩ (10000*(1+(params 3).length+out4.length)^3) := by
    refine ⟨ticks4,?_,hc4⟩
    simpa [afterPack,S4,S5,out5,v',putIO] using hr4
  obtain ⟨ticks5,hr5,hc5⟩ := pack_call 2 v' S5 (params 2) out5
    (pack_projection params S hsource hwork 2 out5)
  have e5 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack 2 (.copy false .emit)),v',S5⟩
      ⟨some (.pack 1 (.copy false .emit)),v',S6⟩ (10000*(1+(params 2).length+out5.length)^3) := by
    refine ⟨ticks5,?_,hc5⟩
    simpa [afterPack,S5,S6,out6,v',putIO] using hr5
  obtain ⟨ticks6,hr6,hc6⟩ := pack_call 1 v' S6 (params 1) out6
    (pack_projection params S hsource hwork 1 out6)
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack 1 (.copy false .emit)),v',S6⟩
      ⟨some (.pack 0 (.copy false .emit)),v',S7⟩ (10000*(1+(params 1).length+out6.length)^3) := by
    refine ⟨ticks6,?_,hc6⟩
    simpa [afterPack,S6,S7,out7,v',putIO] using hr6
  obtain ⟨ticks7,hr7,hc7⟩ := pack_call 0 v' S7 (params 0) out7
    (pack_projection params S hsource hwork 0 out7)
  have e7 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack 0 (.copy false .emit)),v',S7⟩
      ⟨some (.prefix),v',S8⟩ (10000*(1+(params 0).length+out7.length)^3) := by
    refine ⟨ticks7,?_,hc7⟩
    simpa [afterPack,S7,S8,out8,v',putIO] using hr7
  obtain ⟨ticks,hr,hc⟩ := ((((((((eSeed.trans e0).trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7)
  have hout : out8=
      [params 0,params 1,params 2,params 3,params 4,params 5,params 6,params 7].flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed++[false] := by
    simp [out8,out7,out6,out5,out4,out3,out2,out1,out0,List.append_assoc]
  refine ⟨ticks,?_,?_⟩
  · simpa only [S8,hout] using hr
  · exact hc

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine


namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing

attribute [local irreducible] computedRawSchedule

def inputPrefixCost (number : List Bool) (values : Fin 5 → List Bool) : ℕ :=
  let bits := framedFields number values
  bits.length*(2*bits.length+5)+3+parseInputCost (inputFields number values)+
    (metadataCopyCost (values 0)+metadataCopyCost (values 1)+
      metadataCopyCost (values 2)+metadataCopyCost (values 3)+metadataCopyCost (values 4))

theorem run_positive_of_label_ne (ticks : ℕ) (first last : NativeWord.StackConfig)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks first=some last) (hl : first.l≠last.l) :
    0<ticks := by
  cases ticks with
  | zero =>
    change some first=some last at hr
    exact False.elim (hl (congrArg TM2.Cfg.l (Option.some.inj hr)))
  | succ ticks => exact Nat.succ_pos ticks

theorem original_numeric_checkpoint : ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
    let r := (computedRawSchedule A Ω T E Z).value
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
    ∃ ticks v,0<ticks ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (initial A Ω T E Z n p q i₀ rounds)=
        some (NativeWord.numericCheckpoint A Ω T E Z n p q i₀ rounds v) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial A Ω T E Z n p q i₀ rounds)≤
        inputPrefixCost (rawScheduleInputStream A Ω T E Z)
          (NativeWord.metadata n p q i₀ rounds)+C*W^10 ∧
      getBuilder v=default ∧ getEmitter v=default := by
  obtain ⟨C,hC,hNumeric⟩ := numeric_input_complete
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  dsimp only
  let number := rawScheduleInputStream A Ω T E Z
  let values := NativeWord.metadata n p q i₀ rounds
  let bits := framedFields number values
  let v0 : Local := default
  let v1 := putIO v0 none
  obtain ⟨hBoot,hBootClock⟩ := boot_call bits v0
  obtain ⟨parseTicks,parseLast,hParse,hParseClock⟩ := parse_input_complete number values v1
  let v2 := putParse v1 parseLast
  obtain ⟨metaTicks,hMeta,hMetaClock⟩ := metadata_input_complete number values v2
  let v3 := putIO v2 none
  obtain ⟨numericTicks,numericLast,_,_,hNum,hNumClock⟩ :=
    hNumeric A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds v3 rfl
  let v4 := putIO v3 numericLast
  have eBoot : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (initial A Ω T E Z n p q i₀ rounds)
      ⟨some (.parse 0 (.read (.read .unary))),v1,
        Function.update (fun _ : Bank => []) .reader bits⟩
      (bits.length*(2*bits.length+5)+3) :=
    ⟨bits.length+1,hBoot,hBootClock.le⟩
  have eParse : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.parse 0 (.read (.read .unary))),v1,
        Function.update (fun _ : Bank => []) .reader bits⟩
      ⟨some (.metadata 0 .emit),v2,parsedInputStore number values⟩
      (parseInputCost (inputFields number values)) := ⟨parseTicks,hParse,hParseClock⟩
  have eMeta : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.metadata 0 .emit),v2,parsedInputStore number values⟩
      ⟨some (.numeric none),v3,numericInputStore number values⟩
      (metadataCopyCost (values 0)+metadataCopyCost (values 1)+
        metadataCopyCost (values 2)+metadataCopyCost (values 3)+metadataCopyCost (values 4)) :=
    ⟨metaTicks,hMeta,hMetaClock⟩
  have eNum : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.numeric none),v3,numericInputStore number values⟩
      (NativeWord.numericCheckpoint A Ω T E Z n p q i₀ rounds v4)
      (C*(A.bits+Ω.bits+T.bits+E.bits+Z.bits+
        (computedRawSchedule A Ω T E Z).value.frequencyBits+1)^10) :=
    ⟨numericTicks,hNum,hNumClock⟩
  have hAll := ((eBoot.trans eParse).trans eMeta).trans eNum
  obtain ⟨ticks,hr,hc⟩ := hAll
  have ht : 0<ticks := run_positive_of_label_ne ticks _ _ hr (by
    intro h
    exact Label.noConfusion (Option.some.inj h))
  refine ⟨ticks,v4,ht,hr,?_,rfl,rfl⟩
  exact hc

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine


namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


def emitterPreparedStore (builder : NativeWordBuilder.Bank → List Bool)
    (metadata : Fin 5 → List Bool) (input : List Bool) : Bank → List Bool :=
  Function.update (postEmitterStore builder metadata []) emitterInputBank input.reverse

theorem emitter_prepared_projection (builder : NativeWordBuilder.Bank → List Bool)
    (metadata : Fin 5 → List Bool) (input : List Bool) :
    ∀ s,emitterPreparedStore builder metadata input (emitterCode s)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.store (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.initial input) s := by
  intro s
  cases s with
  | inl w => cases w <;> rfl
  | inr w => rfl

theorem emitter_prepared_call (params : List (List Bool)) (v : Local)
    (builder : NativeWordBuilder.Bank → List Bool) (metadata : Fin 5 → List Bool) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.emitter (.start 0)),v,
          emitterPreparedStore builder metadata (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan params 0)⟩=
        some ⟨some cleanupEntry,putEmitter v last,
          postEmitterStore builder metadata (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit params 0 [] NativeWord.fixedPlan)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.emitter (.start 0)),v,
          emitterPreparedStore builder metadata (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan params 0)⟩≤
        3000000000000000*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget NativeWord.fixedPlan params 0)^12 := by
  let S := emitterPreparedStore builder metadata (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan params 0)
  obtain ⟨ticks,last,hr,hc⟩ := emitter_call params v S
    (emitter_prepared_projection builder metadata _)
  have hframe : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame emitterCode S
      (Function.update (fun _ => []) (.inl Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.Work.output)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit params 0 [] NativeWord.fixedPlan).reverse)=
      postEmitterStore builder metadata (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit params 0 [] NativeWord.fixedPlan) := by
    funext bank
    cases bank with
    | emitter s =>
      change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame emitterCode S
        (Function.update (fun _ => []) (.inl Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.Work.output)
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit params 0 [] NativeWord.fixedPlan).reverse) (emitterCode s)=_
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at emitterCode S _ emitterCode_injective s]
      cases s with
      | inl w => cases w <;> rfl
      | inr w => rfl
    | builder b =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside emitterCode S _ _ (by intro s; simp [emitterCode])]
      rfl
    | metadataReverse i =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside emitterCode S _ _ (by intro s; simp [emitterCode])]
      rfl
    | input | reader | packed | copyRestore =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside emitterCode S _ _ (by intro s; simp [emitterCode])]
      rfl
    | parseWork s =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside emitterCode S _ _ (by intro s; simp [emitterCode])]
      rfl
    | frameWork s =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside emitterCode S _ _ (by intro s; simp [emitterCode])]
      rfl
  rw [hframe] at hr
  exact ⟨ticks,last,hr,hc⟩

private theorem framedParseCost_le (bits tail : List Bool) (I : ℕ)
    (hI : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail).length≤I) :
    framedParseCost bits tail≤5000*(I+1)^3 := by
  have hf := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge bits
  have hb : bits.length+1≤I+1 := by
    simp only [List.length_append] at hI
    omega
  have hbase : 1+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail).length≤I+1 := by omega
  have hpow := Nat.pow_le_pow_left hbase 2
  calc
    _≤5000*(I+1)*(I+1)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5000 hb) hpow
    _=5000*(I+1)^3 := by ring

theorem parse_input_cost_le (fields : Fin 6 → List Bool) (I : ℕ)
    (hI : ([fields 0,fields 1,fields 2,fields 3,fields 4,fields 5].flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed).length≤I) :
    parseInputCost fields≤30000*(I+1)^3 := by
  let t6 : List Bool := []
  let t5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 5)++t6
  let t4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 4)++t5
  let t3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 3)++t4
  let t2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 2)++t3
  let t1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 1)++t2
  have h0 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 0)++t1).length≤I := by
    simpa only [t1,t2,t3,t4,t5,t6,List.flatMap_cons,List.flatMap_nil] using hI
  have h1 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 1)++t2).length≤I := by
    rw [List.length_append] at h0
    change t1.length≤I
    omega
  have h2 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 2)++t3).length≤I := by
    rw [List.length_append] at h1
    change t2.length≤I
    omega
  have h3 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 3)++t4).length≤I := by
    rw [List.length_append] at h2
    change t3.length≤I
    omega
  have h4 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 4)++t5).length≤I := by
    rw [List.length_append] at h3
    change t4.length≤I
    omega
  have h5 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields 5)++t6).length≤I := by
    rw [List.length_append] at h4
    change t5.length≤I
    omega
  have hc0 := framedParseCost_le (fields 0) t1 I h0
  have hc1 := framedParseCost_le (fields 1) t2 I h1
  have hc2 := framedParseCost_le (fields 2) t3 I h2
  have hc3 := framedParseCost_le (fields 3) t4 I h3
  have hc4 := framedParseCost_le (fields 4) t5 I h4
  have hc5 := framedParseCost_le (fields 5) t6 I h5
  change framedParseCost (fields 0) t1+framedParseCost (fields 1) t2+
    framedParseCost (fields 2) t3+framedParseCost (fields 3) t4+
    framedParseCost (fields 4) t5+framedParseCost (fields 5) t6≤_
  omega

private theorem metadataCopyCost_le (bits : List Bool) (I : ℕ) (hI : bits.length≤I) :
    metadataCopyCost bits≤24*(I+1)^2 := by
  have hm := Nat.mul_le_mul hI (show 5*bits.length+12≤5*I+12 by omega)
  change bits.length*(5*bits.length+12)+7≤_
  nlinarith only [hm]

private theorem boot_cost_le_square (I : ℕ) : I*(2*I+5)+3≤8*(I+1)^2 := by
  nlinarith

private theorem successor_square_le_cube (I : ℕ) : (I+1)^2≤(I+1)^3 := by
  calc
    _=(I+1)^2*1 := (Nat.mul_one _).symm
    _≤(I+1)^2*(I+1) := Nat.mul_le_mul_left _ (by omega)
    _=(I+1)^3 := by ring

private theorem prefix_sum_le_cube (I boot parse m0 m1 m2 m3 m4 : ℕ)
    (hb : boot≤8*(I+1)^2) (hp : parse≤30000*(I+1)^3)
    (h0 : m0≤24*(I+1)^2) (h1 : m1≤24*(I+1)^2)
    (h2 : m2≤24*(I+1)^2) (h3 : m3≤24*(I+1)^2) (h4 : m4≤24*(I+1)^2) :
    boot+parse+(m0+m1+m2+m3+m4)≤40000*(I+1)^3 := by
  have hpow := successor_square_le_cube I
  omega

theorem input_prefix_cost_le (number : List Bool) (values : Fin 5 → List Bool) :
    inputPrefixCost number values≤40000*((framedFields number values).length+1)^3 := by
  let I := (framedFields number values).length
  have hfield (i : Fin 5) : (values i).length≤I := by
    have h0 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (values 0)
    have h1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (values 1)
    have h2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (values 2)
    have h3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (values 3)
    have h4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (values 4)
    have htotal : I=(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed number).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (values 0)).length+
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (values 1)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (values 2)).length+
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (values 3)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (values 4)).length := by
      simp [I,framedFields,List.length_append,Nat.add_assoc]
    fin_cases i
    · change (values 0).length≤I
      omega
    · change (values 1).length≤I
      omega
    · change (values 2).length≤I
      omega
    · change (values 3).length≤I
      omega
    · change (values 4).length≤I
      omega
  have hp : parseInputCost (inputFields number values)≤30000*(I+1)^3 := by
    apply parse_input_cost_le
    simp [I,inputFields,framedFields]
  have hm0 := metadataCopyCost_le (values 0) I (hfield 0)
  have hm1 := metadataCopyCost_le (values 1) I (hfield 1)
  have hm2 := metadataCopyCost_le (values 2) I (hfield 2)
  have hm3 := metadataCopyCost_le (values 3) I (hfield 3)
  have hm4 := metadataCopyCost_le (values 4) I (hfield 4)
  have hb := boot_cost_le_square I
  change I*(2*I+5)+3+parseInputCost (inputFields number values)+
    (metadataCopyCost (values 0)+metadataCopyCost (values 1)+
      metadataCopyCost (values 2)+metadataCopyCost (values 3)+metadataCopyCost (values 4))≤_
  exact prefix_sum_le_cube I _ _ _ _ _ _ _ hb hp hm0 hm1 hm2 hm3 hm4

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
