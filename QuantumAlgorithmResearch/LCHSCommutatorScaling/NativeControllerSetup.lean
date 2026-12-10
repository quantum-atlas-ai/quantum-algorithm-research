import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMacroExecution
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical

abbrev SourceConfig := TM2.Cfg (fun _ : Bank => Bool) Label Local
abbrev Store := Bank → Bits

/-- Projection used only to prove actual classical segments of the fixed code. -/
noncomputable def setupSource (l : Label) : Statement :=
  match code l with
  | .classical q => q
  | _ => .halt

def sourceConfig (l : Label) (v : Local) (S : Store) : SourceConfig := ⟨some l,v,S⟩

theorem setup_get_put_io (v : Local) (s : Option Bool) : getIO (putIO v s)=s := rfl
theorem setup_put_put_io (v : Local) (s t : Option Bool) :
    putIO (putIO v s) t=putIO v t := rfl
theorem setup_put_get_io (v : Local) : putIO v (getIO v)=v := rfl
theorem setup_get_put_frame (v : Local) (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) :
    getFrame (putFrame v s)=s := rfl
theorem setup_put_put_frame (v : Local) (s t : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) :
    putFrame (putFrame v s) t=putFrame v t := rfl
theorem setup_put_get_frame (v : Local) : putFrame v (getFrame v)=v := rfl

theorem setup_pair_injective (a b : Bank) (h : a≠b) :
    Function.Injective (pair a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pair]

theorem setup_frame_eq {K : Type} [DecidableEq K]
    (ports : K → Bank) (hinj : Function.Injective ports)
    (saved target : Store) (data : K → Bits)
    (hat : ∀ k,target (ports k)=data k)
    (hoff : ∀ j,(∀ k,ports k≠j) → target j=saved j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports saved data=target := by
  funext j
  by_cases h : ∃ k,ports k=j
  · obtain ⟨k,rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at ports saved data hinj,hat]
  · have h' : ∀ k,ports k≠j := fun k hk => h ⟨k,hk⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside ports saved data j h',hoff j h']

/-- Actual callee execution, retaining the whole external frame and local state. -/
theorem setup_framed_call {K L σ : Type} [DecidableEq K]
    (ports : K → Bank) (hinj : Function.Injective ports)
    (labels : L → Label) (returnTo : Label) (get : Local → σ)
    (put : Local → σ → Local)
    (hget : ∀ v s,get (put v s)=s)
    (hput : ∀ v s t,put (put v s) t=put v t)
    (hrestore : ∀ v,put v (get v)=v)
    (M : L → TM2.Stmt (fun _ : K => Bool) L σ)
    (hcode : ∀ l,setupSource (labels l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt ports labels returnTo get put (M l))
    (entry : L) (v : Local) (saved : Store) (before after : K → Bits)
    (w : σ) (ticks budget : ℕ)
    (hbefore : ∀ k,saved (ports k)=before k)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M ticks ⟨some entry,get v,before⟩=some ⟨none,w,after⟩)
    (hc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M ticks ⟨some entry,get v,before⟩≤budget) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (labels entry) v saved)
      (sourceConfig returnTo (put v w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports saved after)) budget := by
  have hsame := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same ports saved before hinj hbefore
  obtain ⟨hN,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution ports labels returnTo get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports saved)
    (fun S k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at ports saved S hinj k)
    (fun S k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update ports saved S hinj k bits)
    hget hput M setupSource hcode v ticks _ _ hr
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
      Option.getD_none,hsame,hrestore,sourceConfig] using hN
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hsame,hrestore,
      sourceConfig] using hC.le.trans hc

def writePair (S : Store) (a b : Bank) (x y : Bits) : Store :=
  Function.update (Function.update S a x) b y

theorem setup_transfer (job : TransferJob) (v : Local) (S : Store)
    (xs ys : Bits)
    (h0 : S (transferBanks job 0)=xs) (h1 : S (transferBanks job 1)=ys) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.transfer job 0) v S)
      (sourceConfig (afterTransfer job) (putIO v none)
        (writePair S (transferBanks job 0) (transferBanks job 1) [] (xs.reverse++ys)))
      (xs.length*(2*(xs.length+ys.length)+5)+3) := by
  have hinj : Function.Injective (transferBanks job) := by
    cases job <;> exact setup_pair_injective _ _ (by decide)
  have hb : ∀ k,S (transferBanks job k)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair xs ys k := by
    intro k; fin_cases k <;> assumption
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run xs ys (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock xs ys (getIO v)
  have he := setup_framed_call (transferBanks job) hinj (Label.transfer job)
    (afterTransfer job) getIO putIO setup_get_put_io setup_put_put_io setup_put_get_io
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) 0 v S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair xs ys)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (xs.reverse++ys)) none (xs.length+1) _ hb hr hc.le
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (transferBanks job) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (xs.reverse++ys))=
      writePair S (transferBanks job 0) (transferBanks job 1) [] (xs.reverse++ys) := by
    apply setup_frame_eq _ hinj
    · intro k
      have hneq : transferBanks job 0≠transferBanks job 1 :=
        fun h => (by decide : (0 : Fin 2)≠1) (hinj h)
      fin_cases k <;> simp [writePair,hneq]
    · intro j hj
      simp [writePair,Function.update_of_ne (Ne.symm (hj 0)),
        Function.update_of_ne (Ne.symm (hj 1))]
  simpa only [hf] using he

theorem setup_parse_ports_injective (i : Fin 5) : Function.Injective (parseCode i) := by
  intro a b h
  cases a <;> cases b <;> simp_all [parseCode]

theorem setup_parse_field (i : Fin 5) (v : Local) (S : Store) (bits tail : Bits)
    (hreader : S .reader=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail)
    (hout : S (.original i)=[])
    (hfresh : ∀ s,s≠.reader → s≠.output → S (parseCode i s)=[]) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.parse i (.read (.read .unary))) v S)
      (sourceConfig (afterParse i) v'
        (writePair S .reader (.original i) tail bits.reverse))
      (5000*(bits.length+1)*(1+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail).length)^2) := by
  obtain ⟨ticks,w,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.complete bits tail [] (getFrame v)
  have hb : ∀ s,S (parseCode i s)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail) [] [] [] s := by
    intro s
    cases s <;> simp_all [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,parseCode]
  have he := setup_framed_call (parseCode i) (setup_parse_ports_injective i)
    (Label.parse i) (afterParse i) getFrame putFrame
    setup_get_put_frame setup_put_put_frame setup_put_get_frame
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program (fun _ => rfl) (.read (.read .unary)) v S
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed bits++tail) [] [] [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] (bits.reverse++[])) w ticks _ hb hr hc
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (parseCode i) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] (bits.reverse++[]))=
      writePair S .reader (.original i) tail bits.reverse := by
    apply setup_frame_eq _ (setup_parse_ports_injective i)
    · intro s
      cases s <;> simp_all [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,parseCode,writePair]
    · intro j hj
      have hr' : j≠Bank.reader := Ne.symm (hj .reader)
      have ho' : j≠Bank.original i := Ne.symm (hj .output)
      simp [writePair,Function.update_of_ne hr',Function.update_of_ne ho']
  refine ⟨putFrame v w,?_⟩
  rw [hf] at he
  simpa only [List.length_nil,Nat.add_zero] using he

/-- Bit-stack lowering never uses an incoming local value for control. A pop
overwrites it before either branch; pushes and the boot have fixed destinations. -/
theorem setup_bitstack_step_local {states bankCount : ℕ}
    (P : Fin states → BitStackInstruction states bankCount) (entry : Fin states)
    (c : BitStackTM2.Config states bankCount) (v : Option Bool) :
    ∃ w,TM2.step (BitStackTM2.program P entry) {c with var := v}=
      (TM2.step (BitStackTM2.program P entry) c).map (fun d => {d with var := w}) := by
  rcases c with ⟨label,u,S⟩
  cases label with
  | none => exact ⟨v,rfl⟩
  | some label =>
    cases label with
    | none => exact ⟨v,rfl⟩
    | some pc =>
      cases h : P pc with
      | halt => exact ⟨v,by simp only [TM2.step,BitStackTM2.program,h,
          BitStackTM2.lowerInstruction,TM2.stepAux,Option.map_some]⟩
      | push i b next => exact ⟨v,by simp only [TM2.step,BitStackTM2.program,h,
          BitStackTM2.lowerInstruction,TM2.stepAux,Option.map_some]⟩
      | pop i empty zero one =>
        refine ⟨(S i).head?,?_⟩
        cases hbits : S i with
        | nil => simp [TM2.step,BitStackTM2.program,h,BitStackTM2.lowerInstruction,
            TM2.stepAux,hbits]
        | cons bit rest =>
          cases bit <;> simp [TM2.step,BitStackTM2.program,h,
            BitStackTM2.lowerInstruction,TM2.stepAux,hbits]

theorem setup_bitstack_clock_local {states bankCount : ℕ}
    (P : Fin states → BitStackInstruction states bankCount) (entry : Fin states)
    (l : BitStackTM2.Label states) (v w : Option Bool) (S : Fin bankCount → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (BitStackTM2.program P entry l) v S=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (BitStackTM2.program P entry l) w S := by
  cases l with
  | none => rfl
  | some pc =>
    cases h : P pc <;>
      simp only [BitStackTM2.program,h,BitStackTM2.lowerInstruction,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

theorem setup_bitstack_run_local {states bankCount : ℕ}
    (P : Fin states → BitStackInstruction states bankCount) (entry : Fin states)
    (ticks : ℕ) (first last : BitStackTM2.Config states bankCount)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (BitStackTM2.program P entry) ticks first=some last)
    (v : Option Bool) :
    ∃ w,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (BitStackTM2.program P entry) ticks {first with var := v}=
      some {last with var := w} ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (BitStackTM2.program P entry) ticks {first with var := v}=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (BitStackTM2.program P entry) ticks first := by
  induction ticks generalizing first last v with
  | zero =>
    have he : first=last := Option.some.inj hr
    subst last
    exact ⟨v,rfl,rfl⟩
  | succ ticks ih =>
    rcases first with ⟨label,old,S⟩
    cases label with
    | none => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,Option.bind_none,reduceCtorEq] at hr
    | some l =>
      cases hs : TM2.step (BitStackTM2.program P entry) ⟨some l,old,S⟩ with
      | none => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_none,reduceCtorEq] at hr
      | some next =>
        have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (BitStackTM2.program P entry) ticks next=some last := by
          simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
        obtain ⟨u,hu⟩ := setup_bitstack_step_local P entry ⟨some l,old,S⟩ v
        rw [hs,Option.map_some] at hu
        obtain ⟨w,hw,hc⟩ := ih next last ht u
        refine ⟨w,?_,?_⟩
        · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hu,Option.bind_some,hw]
        · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hu,hs]
          rw [setup_bitstack_clock_local P entry l v old S,hc]

theorem setup_copy (job : CopyJob) (v : Local) (S : Store) (bits : Bits)
    (hb : ∀ k,S (copyBanks job k)=(binaryCopyInput bits).tapes k) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.copy job none) v S)
      (sourceConfig (afterCopy job) v'
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (copyBanks job) S (binaryCopyOutput bits).tapes))
      ((5*bits.length+4)*(12*bits.length+9)) := by
  obtain ⟨hcopy,hhalt,_,hheight⟩ := binary_stack_copy_execution bits
  have hinput : (⟨0,(binaryCopyInput bits).tapes⟩ : BitStackConfig 9 3)=
      binaryCopyInput bits := rfl
  obtain ⟨j,w,hj,_,_,hr,_,_,_,hc,_,_⟩ := BitStackTM2.bit_stack_tm2_execution.2
    9 3 binaryCopyProgram 0 (binaryCopyInput bits).tapes (5*bits.length+2)
    (6*bits.length+2) (by rw [hinput,hcopy]; exact hhalt) hheight
  have hr' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (BitStackTM2.program binaryCopyProgram 0) (j+2)
      (BitStackTM2.boot (binaryCopyInput bits))=
      some (BitStackTM2.stopped (binaryCopyOutput bits) w) := by
    simpa only [hinput,hcopy] using hr
  obtain ⟨z,hz,hzc⟩ := setup_bitstack_run_local binaryCopyProgram 0 (j+2) _ _ hr' (getIO v)
  have hc' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (BitStackTM2.program binaryCopyProgram 0) (j+2)
      ⟨some none,getIO v,(binaryCopyInput bits).tapes⟩≤
      (5*bits.length+4)*(12*bits.length+9) := by
    dsimp only [BitStackTM2.boot] at hzc
    rw [hzc]
    have hfac : 2*(6*bits.length+2)+5=12*bits.length+9 := by omega
    rw [hfac] at hc
    exact hc.trans (Nat.mul_le_mul_right _ (by omega))
  have hinj : Function.Injective (copyBanks job) := by
    intro a b h
    cases job <;> fin_cases a <;> fin_cases b <;> simp_all [copyBanks]
  refine ⟨putIO v z,?_⟩
  exact setup_framed_call (copyBanks job) hinj (Label.copy job) (afterCopy job)
    getIO putIO setup_get_put_io setup_put_put_io setup_put_get_io
    (BitStackTM2.program binaryCopyProgram 0) (fun _ => rfl) none v S
    (binaryCopyInput bits).tapes (binaryCopyOutput bits).tapes z (j+2) _ hb
    (by simpa only [BitStackTM2.boot,BitStackTM2.stopped] using hz) hc'

theorem setup_g105 :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 → ∀ (v : Local) (S : Store),
    (∀ i,S (.schedule i)=(RawScheduleMachine.initial A Ω T E Z).stk i) →
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.schedule none) v S)
      (sourceConfig (.transfer .scalar 0) v'
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Bank.schedule S
          (RawScheduleMachine.final (computedRawSchedule A Ω T E Z).value none).stk))
      (C*(A.bits+Ω.bits+T.bits+E.bits+Z.bits+
        (computedRawSchedule A Ω T E Z).value.frequencyBits+1)^6) := by
  obtain ⟨C,hC,hsource⟩ := RawScheduleMachine.raw_schedule_tm2_execution
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 v S hS
  obtain ⟨ticks,w,_,_,hr,_,_,_,hc,_,_⟩ := hsource A Ω T E Z ha haw he he1 hz hz1
  obtain ⟨z,hz',hclock⟩ := setup_bitstack_run_local
    RawScheduleProducer.rawScheduleSerializedProgram
    RawScheduleProducer.rawScheduleSerializedCompiled.entry ticks _ _ hr (getIO v)
  have hh : Function.Injective Bank.schedule := fun _ _ h => Bank.schedule.inj h
  refine ⟨putIO v z,?_⟩
  apply setup_framed_call Bank.schedule hh Label.schedule (.transfer .scalar 0)
    getIO putIO setup_get_put_io setup_put_put_io setup_put_get_io
    RawScheduleMachine.rawScheduleTM2 (fun _ => rfl) none v S
    (RawScheduleMachine.initial A Ω T E Z).stk
    (RawScheduleMachine.final (computedRawSchedule A Ω T E Z).value none).stk z ticks _ hS
  · simpa only [RawScheduleMachine.rawScheduleTM2,RawScheduleMachine.initial,
      RawScheduleMachine.final,TM2.init,
      show (default : RawScheduleMachine.Control)=none from rfl] using hz'
  · exact hclock.le.trans hc

def originalFields (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) : Fin 5 → Bits :=
  ![rawScheduleInputStream A Ω T E Z,n.bits,NativeWord.pauliBits p,
    NativeWord.pauliBits q,NativeWord.basisBits i₀]

def fieldsStream (fields : Fin 5 → Bits) : Bits :=
  (List.ofFn fields).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed

def parsedOriginals (fields : Fin 5 → Bits) (k : ℕ) : Store
  | .reader => ((List.ofFn fields).drop k).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed
  | .original i => if i.val < k then (fields i).reverse else []
  | _ => []

def originalsOnly (fields : Fin 5 → Bits) : Store
  | .original i => (fields i).reverse
  | _ => []

theorem parsed_originals_reader (fields : Fin 5 → Bits) (i : Fin 5) :
    parsedOriginals fields i.val .reader=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields i)++parsedOriginals fields (i.val+1) .reader := by
  fin_cases i <;> simp [parsedOriginals,List.ofFn_succ]

theorem parsed_originals_update (fields : Fin 5 → Bits) (i : Fin 5) :
    writePair (parsedOriginals fields i.val) .reader (.original i)
      (parsedOriginals fields (i.val+1) .reader) (fields i).reverse=
      parsedOriginals fields (i.val+1) := by
  funext b
  cases b <;> simp only [writePair,Function.update_apply,parsedOriginals]
  all_goals try simp
  rename_i j
  by_cases h : j=i
  · subst j
    simp
  · have hv : j.val≠i.val := fun he => h (Fin.ext he)
    have he : (j < i) ↔ (j ≤ i) := by
      change (j.val < i.val) ↔ (j.val ≤ i.val)
      omega
    simp [h,he]

theorem parsed_originals_complete (fields : Fin 5 → Bits) :
    parsedOriginals fields 5=originalsOnly fields := by
  funext b
  cases b <;> simp [parsedOriginals,originalsOnly,List.ofFn_succ]

def parseOriginalCost (fields : Fin 5 → Bits) (i : Fin 5) : ℕ :=
  5000*((fields i).length+1)*(1+
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields i)++
      parsedOriginals fields (i.val+1) .reader).length)^2

theorem setup_parse_original_step (fields : Fin 5 → Bits) (i : Fin 5) (v : Local) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.parse i (.read (.read .unary))) v (parsedOriginals fields i.val))
      (sourceConfig (afterParse i) v' (parsedOriginals fields (i.val+1)))
      (parseOriginalCost fields i) := by
  obtain ⟨v',h⟩ := setup_parse_field i v (parsedOriginals fields i.val)
    (fields i) (parsedOriginals fields (i.val+1) .reader)
    (parsed_originals_reader fields i) (by simp [parsedOriginals])
    (by intro s hs ho; cases s <;> simp_all [parseCode,parsedOriginals])
  refine ⟨v',?_⟩
  simpa only [parsed_originals_update,parseOriginalCost] using h

theorem setup_parse_originals (fields : Fin 5 → Bits) (v : Local) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.parse 0 (.read (.read .unary))) v (parsedOriginals fields 0))
      (sourceConfig (.copy .schedule none) v' (originalsOnly fields))
      ((((parseOriginalCost fields 0+parseOriginalCost fields 1)+
        parseOriginalCost fields 2)+parseOriginalCost fields 3)+parseOriginalCost fields 4) := by
  obtain ⟨v₁,h₀⟩ := setup_parse_original_step fields 0 v
  obtain ⟨v₂,h₁⟩ := setup_parse_original_step fields 1 v₁
  obtain ⟨v₃,h₂⟩ := setup_parse_original_step fields 2 v₂
  obtain ⟨v₄,h₃⟩ := setup_parse_original_step fields 3 v₃
  obtain ⟨v₅,h₄⟩ := setup_parse_original_step fields 4 v₄
  have he := (((h₀.trans h₁).trans h₂).trans h₃).trans h₄
  refine ⟨v₅,?_⟩
  simpa [afterParse,parsed_originals_complete] using he

theorem setup_boot_originals (fields : Fin 5 → Bits) (v : Local) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.transfer .boot 0) v
        (Function.update (fun _ => []) Bank.input (fieldsStream fields).reverse))
      (sourceConfig (.copy .schedule none) v' (originalsOnly fields))
      ((fieldsStream fields).length*(2*(fieldsStream fields).length+5)+3+
        ((((parseOriginalCost fields 0+parseOriginalCost fields 1)+
          parseOriginalCost fields 2)+parseOriginalCost fields 3)+parseOriginalCost fields 4)) := by
  let S : Store := Function.update (fun _ => []) Bank.input (fieldsStream fields).reverse
  have hb := setup_transfer .boot v S (fieldsStream fields).reverse []
    (by simp [S,transferBanks,pair]) (by simp [S,transferBanks,pair])
  have hs : writePair S .input .reader [] (fieldsStream fields)=
      parsedOriginals fields 0 := by
    funext b
    cases b <;> simp [S,writePair,parsedOriginals,fieldsStream]
  have hb' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.transfer .boot 0) v S)
      (sourceConfig (.parse 0 (.read (.read .unary))) (putIO v none) (parsedOriginals fields 0))
      ((fieldsStream fields).length*(2*(fieldsStream fields).length+5)+3) := by
    simpa [transferBanks,pair,afterTransfer,hs] using hb
  obtain ⟨v',hp⟩ := setup_parse_originals fields (putIO v none)
  exact ⟨v',hb'.trans hp⟩

theorem setup_bitstack_completed {states bankCount : ℕ}
    (P : Fin states → BitStackInstruction states bankCount) (entry : Fin states)
    (tapes : Fin bankCount → Bits) (fuel : ℕ)
    (hhalt : P (bitStackRun P fuel ⟨entry,tapes⟩).pc=.halt) (v : Option Bool) :
    ∃ ticks w,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (BitStackTM2.program P entry) ticks ⟨some none,v,tapes⟩=
      some ⟨none,w,(bitStackRun P fuel ⟨entry,tapes⟩).tapes⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (BitStackTM2.program P entry) ticks ⟨some none,v,tapes⟩≤
        (fuel+2)*(2*(bitStackStoredBits (⟨entry,tapes⟩ : BitStackConfig states bankCount)+fuel)+5) := by
  have hh : ∀ k≤fuel,bitStackStoredBits (bitStackRun P k ⟨entry,tapes⟩)≤
      bitStackStoredBits (⟨entry,tapes⟩ : BitStackConfig states bankCount)+fuel := by
    intro k hk
    exact (BitStackAssembly.run_stored P _ k).trans (Nat.add_le_add_left hk _)
  obtain ⟨j,w,hj,_,_,hr,_,_,_,hc,_,_⟩ := BitStackTM2.bit_stack_tm2_execution.2
    states bankCount P entry tapes fuel _ hhalt hh
  obtain ⟨z,hz,hzc⟩ := setup_bitstack_run_local P entry (j+2) _ _ hr v
  refine ⟨j+2,z,?_,?_⟩
  · simpa only [BitStackTM2.boot,BitStackTM2.stopped] using hz
  · dsimp only [BitStackTM2.boot] at hzc
    rw [hzc]
    exact hc.trans (Nat.mul_le_mul_right _ (by omega))

theorem setup_scalar_field (i : Fin 22) (v : Local) (S : Store) (xs rest : Bits)
    (hb : ∀ k,S (scalarCode i k)=![rawScheduleFrame xs++rest,[],[]] k) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.scalar i none) v S)
      (sourceConfig (.scalarDone i) v'
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (scalarCode i) S (![rest,[],xs] : Fin 3 → Bits)))
      ((5*xs.length+4)*(2*((rawScheduleFrame xs++rest).length+(5*xs.length+2))+5)) := by
  have hraw := RawScheduleProducer.parser_local_run xs rest
  obtain ⟨ticks,w,hr,hc⟩ := setup_bitstack_completed rawScheduleParseFieldProgram 0
    (![rawScheduleFrame xs++rest,[],[]] : Fin 3 → Bits) (5*xs.length+2)
    (by rw [hraw]; rfl) (getIO v)
  have hinj : Function.Injective (scalarCode i) := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [scalarCode,scalarDestination] <;> split_ifs at h
  refine ⟨putIO v w,?_⟩
  apply setup_framed_call (scalarCode i) hinj (Label.scalar i) (.scalarDone i)
    getIO putIO setup_get_put_io setup_put_put_io setup_put_get_io
    (BitStackTM2.program rawScheduleParseFieldProgram 0) (fun _ => rfl)
    none v S (![rawScheduleFrame xs++rest,[],[]]) (![rest,[],xs]) w ticks _ hb
  · simpa only [hraw] using hr
  · simpa [bitStackStoredBits,Fin.sum_univ_succ,Matrix.cons_val,Nat.add_assoc] using hc

theorem setup_drain (job : DrainJob) (v : Local) (S : Store) (bits : Bits)
    (hb : S (drainBank job)=bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.drain job 0) v S)
      (sourceConfig (afterDrain job) (putIO v none) (Function.update S (drainBank job) []))
      (bits.length^2+3*bits.length+3) := by
  have hinj : Function.Injective (drainCode (drainBank job)) := by
    intro a b _
    exact Subsingleton.elim a b
  have he := setup_framed_call (drainCode (drainBank job)) hinj (Label.drain job)
    (afterDrain job) getIO putIO setup_get_put_io setup_put_put_io setup_put_get_io
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) 0 v S
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []) none (bits.length+1) _
    (fun _ => hb) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run bits (getIO v)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock bits (getIO v)).le
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (drainCode (drainBank job)) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack [])=
      Function.update S (drainBank job) [] := by
    apply setup_frame_eq _ hinj
    · intro k
      simp [drainCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
    · intro j hj
      exact Function.update_of_ne (Ne.symm (hj 0)) [] S
  simpa only [hf] using he

theorem setup_emit (job : EmitJob) (v : Local) (S : Store) (bits out : Bits)
    (hb : ∀ k,S (emitBanks job k)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.emit job .emit) v S)
      (sourceConfig (afterEmit job) (putIO v none)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (emitBanks job) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse++out))))
      (bits.length*(5*bits.length+2*out.length+12)+7) := by
  have hinj : Function.Injective (emitBanks job) := by
    intro a b h
    cases job <;> fin_cases a <;> fin_cases b <;> simp_all [emitBanks]
  exact setup_framed_call (emitBanks job) hinj (Label.emit job) (afterEmit job)
    getIO putIO setup_get_put_io setup_put_put_io setup_put_get_io
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl) .emit v S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse++out)) none (2*bits.length+3) _ hb
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits out (getIO v)).1 (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits out (getIO v)).2.le

theorem setup_increment (job : IncrementJob) (v : Local) (S : Store) (bits : Bits)
    (hb : ∀ k,S (pair (incrementBank job) .counterTemporary k)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits [] k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.increment job .carry) v S)
      (sourceConfig (afterIncrement job) (putIO v none)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (pair (incrementBank job) .counterTemporary) S
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word bits) [])))
      (50*(1+bits.length)^2) := by
  obtain ⟨ticks,_,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.complete bits [] (getIO v)
  have hinj : Function.Injective (pair (incrementBank job) .counterTemporary) := by
    cases job <;> exact setup_pair_injective _ _ (by decide)
  apply setup_framed_call _ hinj (Label.increment job) (afterIncrement job)
    getIO putIO setup_get_put_io setup_put_put_io setup_put_get_io
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.program (fun _ => rfl) .carry v S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word bits) []) none ticks _ hb
  · simpa only [List.reverse_nil,List.nil_append] using hr
  · simpa only [List.length_nil,Nat.add_zero] using hc

theorem setup_copy_frame (job : CopyJob) (S : Store) (bits : Bits)
    (hb : ∀ k,S (copyBanks job k)=(binaryCopyInput bits).tapes k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (copyBanks job) S (binaryCopyOutput bits).tapes=
      Function.update S (copyBanks job 1) bits := by
  have hinj : Function.Injective (copyBanks job) := by
    intro a b h
    cases job <;> fin_cases a <;> fin_cases b <;> simp_all [copyBanks]
  apply setup_frame_eq _ hinj
  · intro k
    have h01 : copyBanks job 0≠copyBanks job 1 :=
      fun he => (by decide : (0 : Fin 3)≠1) (hinj he)
    have h21 : copyBanks job 2≠copyBanks job 1 :=
      fun he => (by decide : (2 : Fin 3)≠1) (hinj he)
    fin_cases k <;> simp [Function.update_of_ne,h01,h21,hb,binaryCopyInput,binaryCopyOutput]
  · intro b hb'
    simp only [Function.update_of_ne (Ne.symm (hb' 1))]

theorem setup_schedule_input (fields : Fin 5 → Bits) (i : Fin 191) :
    Function.update (originalsOnly fields) (.schedule 184) (fields 0).reverse (.schedule i)=
      if i=184 then (fields 0).reverse else [] := by
  by_cases h : i=184
  · subst i; simp
  · simp [h,originalsOnly]

theorem setup_schedule_output_frame (fields : Fin 5 → Bits) (input output : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Bank.schedule
      (Function.update (originalsOnly fields) (.schedule 184) input)
      (Function.update (fun _ : Fin 191 => []) 185 output)=
      Function.update (originalsOnly fields) (.schedule 185) output := by
  have hinj : Function.Injective Bank.schedule := fun _ _ h => Bank.schedule.inj h
  apply setup_frame_eq _ hinj
  · intro i
    by_cases h : i=185
    · subst i; simp
    · simp [h,originalsOnly]
  · intro b hb
    simp only [Function.update_of_ne (Ne.symm (hb 184)),
      Function.update_of_ne (Ne.symm (hb 185))]

theorem setup_scalar_reader_frame (fields : Fin 5 → Bits) (output : Bits) :
    writePair (Function.update (originalsOnly fields) (.schedule 185) output.reverse)
      (.schedule 185) .scalarReader [] (output.reverse.reverse++[])=
      Function.update (originalsOnly fields) .scalarReader output := by
  funext b
  by_cases h1 : b=Bank.schedule 185
  · subst b; simp [writePair,originalsOnly]
  · by_cases h2 : b=Bank.scalarReader
    · subst b; simp [writePair]
    · simp [writePair,h1,h2]

def setupInputStore (fields : Fin 5 → Bits) : Store :=
  Function.update (fun _ => []) .input (fieldsStream fields).reverse

def setupScalarStore (fields : Fin 5 → Bits) (r : RawGeneratedSchedule) : Store :=
  Function.update (originalsOnly fields) .scalarReader (rawScheduleOutputStream r)

def setupParsingCost (fields : Fin 5 → Bits) : ℕ :=
  (fieldsStream fields).length*(2*(fieldsStream fields).length+5)+3+
    ((((parseOriginalCost fields 0+parseOriginalCost fields 1)+
      parseOriginalCost fields 2)+parseOriginalCost fields 3)+parseOriginalCost fields 4)

/-- Concrete original-input execution through G105 and the paid output reversal.
All five original fields are still present; every schedule bank has been cleared. -/
theorem setup_to_scalar_reader :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (v : Local),
    let fields := originalFields A Ω T E Z n p q i₀
    let r := (computedRawSchedule A Ω T E Z).value
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.transfer .boot 0) v (setupInputStore fields))
      (sourceConfig (.scalar 0 none) v' (setupScalarStore fields r))
      (((setupParsingCost fields+
        (5*(fields 0).length+4)*(12*(fields 0).length+9))+C*W^6)+
        (rawScheduleOutputStream r).length*(2*(rawScheduleOutputStream r).length+5)+3) := by
  obtain ⟨C,hC,hsource⟩ := setup_g105
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ v
  let fields := originalFields A Ω T E Z n p q i₀
  let r := (computedRawSchedule A Ω T E Z).value
  obtain ⟨v₁,h₁⟩ := setup_boot_originals fields v
  have hb : ∀ k,originalsOnly fields (copyBanks .schedule k)=
      (binaryCopyInput (fields 0).reverse).tapes k := by
    intro k; fin_cases k <;> rfl
  obtain ⟨v₂,h₂⟩ := setup_copy .schedule v₁ (originalsOnly fields) (fields 0).reverse hb
  have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.copy .schedule none) v₁ (originalsOnly fields))
      (sourceConfig (.schedule none) v₂
        (Function.update (originalsOnly fields) (.schedule 184) (fields 0).reverse))
      ((5*(fields 0).length+4)*(12*(fields 0).length+9)) := by
    rw [setup_copy_frame .schedule _ _ hb] at h₂
    simpa only [copyBanks,afterCopy,List.length_reverse,Matrix.cons_val] using h₂
  obtain ⟨v₃,h₃⟩ := hsource A Ω T E Z ha haw he he1 hz hz1 v₂
    (Function.update (originalsOnly fields) (.schedule 184) (fields 0).reverse)
    (by intro i
        change _=Function.update (fun _ : Fin 191 => []) 184
          (rawScheduleInputStream A Ω T E Z).reverse i
        rw [setup_schedule_input]
        by_cases hi : i=184
        · subst i; simp [fields,originalFields]
        · simp [hi])
  have h₃' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.schedule none) v₂
        (Function.update (originalsOnly fields) (.schedule 184) (fields 0).reverse))
      (sourceConfig (.transfer .scalar 0) v₃
        (Function.update (originalsOnly fields) (.schedule 185) (rawScheduleOutputStream r).reverse))
      (C*(A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1)^6) := by
    simpa only [RawScheduleMachine.final,setup_schedule_output_frame] using h₃
  have h₄ := setup_transfer .scalar v₃
    (Function.update (originalsOnly fields) (.schedule 185) (rawScheduleOutputStream r).reverse)
    (rawScheduleOutputStream r).reverse []
    (by simp [transferBanks,pair]) (by simp [transferBanks,pair,originalsOnly])
  have h₄' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.transfer .scalar 0) v₃
        (Function.update (originalsOnly fields) (.schedule 185) (rawScheduleOutputStream r).reverse))
      (sourceConfig (.scalar 0 none) (putIO v₃ none) (setupScalarStore fields r))
      ((rawScheduleOutputStream r).length*(2*(rawScheduleOutputStream r).length+5)+3) := by
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.transfer .scalar 0) v₃
        (Function.update (originalsOnly fields) (.schedule 185) (rawScheduleOutputStream r).reverse))
      (sourceConfig (.scalar 0 none) (putIO v₃ none)
        (writePair (Function.update (originalsOnly fields) (.schedule 185)
          (rawScheduleOutputStream r).reverse) (.schedule 185) .scalarReader []
          ((rawScheduleOutputStream r).reverse.reverse++[])))
      ((rawScheduleOutputStream r).reverse.length*
        (2*((rawScheduleOutputStream r).reverse.length+[].length)+5)+3) at h₄
    rw [setup_scalar_reader_frame] at h₄
    simpa only [List.length_reverse,List.length_nil,Nat.add_zero,setupScalarStore] using h₄
  refine ⟨putIO v₃ none,?_⟩
  simpa only [setupInputStore,setupParsingCost,Nat.add_assoc] using ((h₁.trans h₂').trans h₃').trans h₄'

def rawFieldCost (xs rest : Bits) : ℕ :=
  (5*xs.length+4)*(2*((rawScheduleFrame xs++rest).length+(5*xs.length+2))+5)

theorem setup_scalar_exact (i : Fin 22) (v : Local) (S : Store) (xs rest : Bits)
    (hb : ∀ k,S (scalarCode i k)=![rawScheduleFrame xs++rest,[],[]] k) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.scalar i none) v S)
      (sourceConfig (.scalarDone i) v'
        (writePair S .scalarReader (scalarDestination i) rest xs)) (rawFieldCost xs rest) := by
  obtain ⟨v',he⟩ := setup_scalar_field i v S xs rest hb
  have hinj : Function.Injective (scalarCode i) := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [scalarCode,scalarDestination] <;> split_ifs at h
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (scalarCode i) S (![rest,[],xs] : Fin 3 → Bits)=
      writePair S .scalarReader (scalarDestination i) rest xs := by
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (scalarCode i) S (![rest,[],xs] : Fin 3 → Bits)=
      writePair S (scalarCode i 0) (scalarCode i 2) rest xs
    apply setup_frame_eq _ hinj
    · intro k
      have h02 : scalarCode i 0≠scalarCode i 2 :=
        fun h => (by decide : (0 : Fin 3)≠2) (hinj h)
      have h10 : scalarCode i 1≠scalarCode i 0 :=
        fun h => (by decide : (1 : Fin 3)≠0) (hinj h)
      have h12 : scalarCode i 1≠scalarCode i 2 :=
        fun h => (by decide : (1 : Fin 3)≠2) (hinj h)
      fin_cases k <;> simp [writePair,h02,h10,h12,hb]
    · intro b hb'
      simp only [writePair,Function.update_of_ne (Ne.symm (hb' 0)),
        Function.update_of_ne (Ne.symm (hb' 2))]
  exact ⟨v',by simpa only [hf,rawFieldCost] using he⟩

theorem setup_scalar_done (i : Fin 22) (v : Local) (S : Store) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.scalarDone i) v S)
      (sourceConfig (afterScalar i) v S) 1 := by
  exact ⟨1,rfl,le_rfl⟩

def scalarReaderStore (fields : Fin 5 → Bits) (reader : Bits) : Store :=
  Function.update (originalsOnly fields) .scalarReader reader

theorem scalar_discard_clear (fields : Fin 5 → Bits) (before rest xs : Bits) :
    Function.update (writePair (scalarReaderStore fields before)
      .scalarReader .discard rest xs) .discard []=scalarReaderStore fields rest := by
  funext b
  by_cases h1 : b=Bank.scalarReader
  · subst b; simp [writePair,scalarReaderStore]
  · by_cases h2 : b=Bank.discard
    · subst b; simp [writePair,scalarReaderStore,originalsOnly]
    · simp [writePair,scalarReaderStore,h1,h2]

def rawSkipCost : List Bits → Bits → ℕ
  | [],_ => 0
  | xs::rest,tail =>
      ((rawFieldCost xs (rest.flatMap rawScheduleFrame++tail)+1)+
        (xs.length^2+3*xs.length+3))+rawSkipCost rest tail

/-- The first twenty signed payloads are genuinely read and drained. The
iteration index here is a proof index for the already fixed finite labels. -/
theorem setup_skip_twenty (fields : Fin 5 → Bits) (xs : List Bits) (tail : Bits)
    (i : ℕ) (hlen : i+xs.length=20) (v : Local) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.scalar ⟨i,by omega⟩ none) v
        (scalarReaderStore fields (xs.flatMap rawScheduleFrame++tail)))
      (sourceConfig (.scalar 20 none) v' (scalarReaderStore fields tail))
      (rawSkipCost xs tail) := by
  induction xs generalizing i v with
  | nil =>
    have hi : i=20 := by simpa only [List.length_nil,Nat.add_zero] using hlen
    subst i
    refine ⟨v,0,?_,le_rfl⟩
    simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,List.flatMap_nil,List.nil_append]
    rfl
  | cons x xs ih =>
    have hi : i<20 := by simp only [List.length_cons] at hlen; omega
    let idx : Fin 22 := ⟨i,by omega⟩
    let didx : Fin 20 := ⟨i,hi⟩
    let rest := xs.flatMap rawScheduleFrame++tail
    let S := scalarReaderStore fields ((x::xs).flatMap rawScheduleFrame++tail)
    have hd : scalarDestination idx=.discard := by
      simp [scalarDestination,idx,show i≠20 by omega,show i≠21 by omega]
    have hb : ∀ k,S (scalarCode idx k)=![rawScheduleFrame x++rest,[],[]] k := by
      intro k
      fin_cases k <;>
        simp [S,rest,scalarReaderStore,scalarCode,hd,originalsOnly,List.flatMap_cons,List.append_assoc]
    obtain ⟨v₁,h₁⟩ := setup_scalar_exact idx v S x rest hb
    rw [hd] at h₁
    let T := writePair S .scalarReader .discard rest x
    have h₂ := setup_scalar_done idx v₁ T
    have ha : afterScalar idx=.drain (.scalar didx) 0 := by simp [afterScalar,idx,didx,hi]
    rw [ha] at h₂
    have h₃ := setup_drain (.scalar didx) v₁ T x
      (by simp [T,writePair,drainBank])
    have hf : Function.update T .discard []=scalarReaderStore fields rest := by
      exact scalar_discard_clear fields _ rest x
    have h₃' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (.drain (.scalar didx) 0) v₁ T)
        (sourceConfig (.scalar ⟨i+1,by omega⟩ none) (putIO v₁ none)
          (scalarReaderStore fields rest)) (x.length^2+3*x.length+3) := by
      simpa only [drainBank,afterDrain,didx,hf] using h₃
    have hlen' : i+1+xs.length=20 := by simp only [List.length_cons] at hlen; omega
    obtain ⟨v₂,h₄⟩ := ih (i+1) hlen' (putIO v₁ none)
    refine ⟨v₂,?_⟩
    simpa only [rawSkipCost,idx,S,T,rest] using ((h₁.trans h₂).trans h₃').trans h₄

theorem setup_integer_tail (r : RawGeneratedSchedule) :
    r.integers.take 20++[(r.windowBits : ℤ),(r.retryFuel : ℤ)]=r.integers := by
  simp [RawGeneratedSchedule.integers,RawGeneratedSchedule.fractions]

theorem setup_integer_prefix_length (r : RawGeneratedSchedule) :
    (r.integers.take 20).length=20 := by
  simp [RawGeneratedSchedule.integers,RawGeneratedSchedule.fractions]

theorem setup_signed_nat (n : ℕ) : rawScheduleSignedEncoding (n : ℤ)=false::n.bits := by
  simp [rawScheduleSignedEncoding]

theorem setup_window_sign (v : Local) (S : Store) (w : ℕ)
    (hw : S .window=false::w.bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .windowSign v S)
      (sourceConfig (.scalar 21 none) (putIO v (some false))
        (Function.update S .window w.bits)) (2*w.bits.length+4) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,putIO,hw]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,putIO,hw]
    omega

theorem setup_cap_sign (v : Local) (S : Store) (cap : ℕ)
    (hc : S .cap=false::cap.bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .capSign v S)
      (sourceConfig (.emit .dimension .emit) (putIO v (some false))
        (Function.update S .cap cap.bits)) (2*cap.bits.length+4) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,putIO,hc]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,putIO,hc]
    omega

def numericBase (fields : Fin 5 → Bits) (w cap : ℕ) : Store
  | .window => w.bits
  | .cap => cap.bits
  | b => originalsOnly fields b

def rawTail (w cap : ℕ) : Bits :=
  rawScheduleFrame (false::w.bits)++rawScheduleFrame (false::cap.bits)

def rawTailCost (w cap : ℕ) : ℕ :=
  ((((rawFieldCost (false::w.bits) (rawScheduleFrame (false::cap.bits))+1)+
    (2*w.bits.length+4))+rawFieldCost (false::cap.bits) [])+1)+(2*cap.bits.length+4)

theorem setup_tail_fields (fields : Fin 5 → Bits) (w cap : ℕ) (v : Local) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.scalar 20 none) v (scalarReaderStore fields (rawTail w cap)))
      (sourceConfig (.emit .dimension .emit) v' (numericBase fields w cap))
      (rawTailCost w cap) := by
  let S₀ := scalarReaderStore fields (rawTail w cap)
  obtain ⟨v₁,h₁⟩ := setup_scalar_exact 20 v S₀ (false::w.bits)
    (rawScheduleFrame (false::cap.bits))
    (by intro k; fin_cases k <;>
        simp [S₀,rawTail,scalarReaderStore,scalarCode,scalarDestination,originalsOnly])
  let S₁ := writePair S₀ .scalarReader .window (rawScheduleFrame (false::cap.bits)) (false::w.bits)
  have h₁' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.scalar 20 none) v S₀)
      (sourceConfig (.scalarDone 20) v₁ S₁)
      (rawFieldCost (false::w.bits) (rawScheduleFrame (false::cap.bits))) := by
    simpa [scalarDestination,Fin.coe_ofNat_eq_mod,S₁] using h₁
  have h₂ := setup_scalar_done 20 v₁ S₁
  have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.scalarDone 20) v₁ S₁)
      (sourceConfig .windowSign v₁ S₁) 1 := by
    simpa [afterScalar,Fin.coe_ofNat_eq_mod] using h₂
  have h₃ := setup_window_sign v₁ S₁ w (by simp [S₁,writePair])
  let S₂ := Function.update S₁ .window w.bits
  obtain ⟨v₂,h₄⟩ := setup_scalar_exact 21 (putIO v₁ (some false)) S₂ (false::cap.bits) []
    (by intro k; fin_cases k <;>
        simp [S₂,S₁,writePair,S₀,scalarReaderStore,scalarCode,scalarDestination,originalsOnly])
  let S₃ := writePair S₂ .scalarReader .cap [] (false::cap.bits)
  have h₄' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.scalar 21 none) (putIO v₁ (some false)) S₂)
      (sourceConfig (.scalarDone 21) v₂ S₃) (rawFieldCost (false::cap.bits) []) := by
    simpa [scalarDestination,Fin.coe_ofNat_eq_mod,S₃] using h₄
  have h₅ := setup_scalar_done 21 v₂ S₃
  have h₅' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.scalarDone 21) v₂ S₃)
      (sourceConfig .capSign v₂ S₃) 1 := by
    simpa [afterScalar,Fin.coe_ofNat_eq_mod] using h₅
  have h₆ := setup_cap_sign v₂ S₃ cap (by simp [S₃,writePair])
  have hf : Function.update S₃ .cap cap.bits=numericBase fields w cap := by
    funext b
    cases b <;> simp [S₃,S₂,S₁,S₀,numericBase,scalarReaderStore,writePair,originalsOnly]
  refine ⟨putIO v₂ (some false),?_⟩
  simpa only [hf,rawTailCost,S₀,S₁,S₂,S₃] using
    ((((h₁'.trans h₂').trans h₃).trans h₄').trans h₅').trans h₆

theorem setup_output_stream_split (r : RawGeneratedSchedule) :
    rawScheduleOutputStream r=
      ((r.integers.take 20).map rawScheduleSignedEncoding).flatMap rawScheduleFrame++
        rawTail r.windowBits r.retryFuel := by
  unfold rawScheduleOutputStream
  conv_lhs => rw [←setup_integer_tail r]
  simp only [List.map_append,List.flatMap_append,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,setup_signed_nat,rawTail]

def rawExtractionCost (r : RawGeneratedSchedule) : ℕ :=
  rawSkipCost ((r.integers.take 20).map rawScheduleSignedEncoding)
    (rawTail r.windowBits r.retryFuel)+rawTailCost r.windowBits r.retryFuel

theorem setup_extract (fields : Fin 5 → Bits) (r : RawGeneratedSchedule) (v : Local) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.scalar 0 none) v (setupScalarStore fields r))
      (sourceConfig (.emit .dimension .emit) v' (numericBase fields r.windowBits r.retryFuel))
      (rawExtractionCost r) := by
  have hl : 0+((r.integers.take 20).map rawScheduleSignedEncoding).length=20 := by
    simp only [List.length_map,setup_integer_prefix_length,Nat.zero_add]
  obtain ⟨v₁,h₁⟩ := setup_skip_twenty fields
    ((r.integers.take 20).map rawScheduleSignedEncoding) (rawTail r.windowBits r.retryFuel) 0 hl v
  obtain ⟨v₂,h₂⟩ := setup_tail_fields fields r.windowBits r.retryFuel v₁
  refine ⟨v₂,?_⟩
  simpa [rawExtractionCost,setupScalarStore,scalarReaderStore,setup_output_stream_split]
    using h₁.trans h₂

theorem setup_emit_exact (job : EmitJob) (v : Local) (S : Store) (bits out : Bits)
    (hb : ∀ k,S (emitBanks job k)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.emit job .emit) v S)
      (sourceConfig (afterEmit job) (putIO v none)
        (Function.update S (emitBanks job 2) (bits.reverse++out)))
      (bits.length*(5*bits.length+2*out.length+12)+7) := by
  have he := setup_emit job v S bits out hb
  have hinj : Function.Injective (emitBanks job) := by
    intro a b h
    cases job <;> fin_cases a <;> fin_cases b <;> simp_all [emitBanks]
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (emitBanks job) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse++out))=
      Function.update S (emitBanks job 2) (bits.reverse++out) := by
    apply setup_frame_eq _ hinj
    · intro k
      have h02 : emitBanks job 0≠emitBanks job 2 :=
        fun h => (by decide : (0 : Fin 3)≠2) (hinj h)
      have h12 : emitBanks job 1≠emitBanks job 2 :=
        fun h => (by decide : (1 : Fin 3)≠2) (hinj h)
      fin_cases k <;> simp [h02,h12,hb,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple]
    · intro b hb'
      simp only [Function.update_of_ne (Ne.symm (hb' 2))]
  simpa only [hf] using he

theorem setup_increment_exact (job : IncrementJob) (v : Local) (S : Store) (bits : Bits)
    (hb : S (incrementBank job)=bits) (ht : S .counterTemporary=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.increment job .carry) v S)
      (sourceConfig (afterIncrement job) (putIO v none)
        (Function.update S (incrementBank job) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word bits)))
      (50*(1+bits.length)^2) := by
  have hports : ∀ k,S (pair (incrementBank job) .counterTemporary k)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits [] k := by
    intro k; fin_cases k <;> assumption
  have he := setup_increment job v S bits hports
  have hinj : Function.Injective (pair (incrementBank job) .counterTemporary) := by
    cases job <;> exact setup_pair_injective _ _ (by decide)
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (pair (incrementBank job) .counterTemporary) S
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word bits) [])=
      Function.update S (incrementBank job) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word bits) := by
    apply setup_frame_eq _ hinj
    · intro k
      have h10 : Bank.counterTemporary≠incrementBank job := by
        cases job <;> decide
      fin_cases k <;> simp [pair,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,h10,ht]
    · intro b hb'
      have hne : b≠incrementBank job := Ne.symm (hb' 0)
      simp only [Function.update_of_ne hne]
  simpa only [hf] using he

theorem setup_qubits_shift (v : Local) (S : Store) (bits : Bits) (hb : S .qubits=bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .qubitsShift v S)
      (sourceConfig (.increment .qubits1 .carry) v
        (Function.update S .qubits (false::bits))) (2*bits.length+4) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,hb]
  · change 1+(2*(S .qubits).length+3)≤2*bits.length+4
    rw [hb]
    omega

def setupFrame (fields : Fin 5 → Bits) (w cap n : ℕ) : Store
  | .dimension => n.bits
  | .qubits => (2*n+3).bits
  | .remaining => cap.bits
  | b => numericBase fields w cap b

def setupMetadataCost (n cap : ℕ) : ℕ :=
  ((((((n.bits.length*(5*n.bits.length+12)+7)+
    (5*n.bits.length+4)*(12*n.bits.length+9))+(2*n.bits.length+4))+
    50*(1+(false::n.bits).length)^2)+50*(1+(2*n+1).bits.length)^2)+
    50*(1+(2*n+2).bits.length)^2)+(5*cap.bits.length+4)*(12*cap.bits.length+9)

/-- The first increment is valid even for the noncanonical zero word `[false]`.
All following counter values are canonical binary words. -/
theorem setup_finish_metadata (fields : Fin 5 → Bits) (w cap n : ℕ)
    (hn : fields 1=n.bits) (v : Local) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.emit .dimension .emit) v (numericBase fields w cap))
      (sourceConfig .setupDone v' (setupFrame fields w cap n))
      (setupMetadataCost n cap) := by
  let S₀ := numericBase fields w cap
  let S₁ := Function.update S₀ .dimension n.bits
  have h₁ := setup_emit_exact .dimension v S₀ n.bits.reverse []
    (by intro k; fin_cases k <;> simp [S₀,numericBase,originalsOnly,emitBanks,hn])
  have h₁' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.emit .dimension .emit) v S₀)
      (sourceConfig (.copy .qubits none) (putIO v none) S₁)
      (n.bits.length*(5*n.bits.length+12)+7) := by
    simpa only [afterEmit,emitBanks,List.reverse_reverse,List.append_nil,
      List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,Matrix.cons_val,S₁] using h₁
  have hb₂ : ∀ k,S₁ (copyBanks .qubits k)=(binaryCopyInput n.bits).tapes k := by
    intro k; fin_cases k <;> simp [S₁,S₀,numericBase,originalsOnly,copyBanks,binaryCopyInput]
  obtain ⟨v₂,h₂⟩ := setup_copy .qubits (putIO v none) S₁ n.bits hb₂
  let S₂ := Function.update S₁ .qubits n.bits
  have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.copy .qubits none) (putIO v none) S₁)
      (sourceConfig .qubitsShift v₂ S₂) ((5*n.bits.length+4)*(12*n.bits.length+9)) := by
    rw [setup_copy_frame .qubits S₁ n.bits hb₂] at h₂
    simpa only [copyBanks,afterCopy,Matrix.cons_val,S₂] using h₂
  have h₃ := setup_qubits_shift v₂ S₂ n.bits (by simp [S₂])
  let S₃ := Function.update S₂ .qubits (false::n.bits)
  have h₄ := setup_increment_exact .qubits1 v₂ S₃ (false::n.bits)
    (by simp [S₃,incrementBank])
    (by simp [S₃,S₂,S₁,S₀,numericBase,originalsOnly])
  have hw₁ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word (false::n.bits)=(2*n+1).bits := by
    simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word,←Nat.bit1_bits]
  let S₄ := Function.update S₃ .qubits (2*n+1).bits
  have h₄' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.increment .qubits1 .carry) v₂ S₃)
      (sourceConfig (.increment .qubits2 .carry) (putIO v₂ none) S₄)
      (50*(1+(false::n.bits).length)^2) := by
    simpa only [afterIncrement,incrementBank,hw₁] using h₄
  have h₅ := setup_increment_exact .qubits2 (putIO v₂ none) S₄ (2*n+1).bits
    (by simp [S₄,incrementBank])
    (by simp [S₄,S₃,S₂,S₁,S₀,numericBase,originalsOnly])
  let S₅ := Function.update S₄ .qubits (2*n+2).bits
  have h₅' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.increment .qubits2 .carry) (putIO v₂ none) S₄)
      (sourceConfig (.increment .qubits3 .carry) (putIO v₂ none) S₅)
      (50*(1+(2*n+1).bits.length)^2) := by
    simpa only [afterIncrement,incrementBank,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word_bits,
      setup_put_put_io,Nat.add_assoc] using h₅
  have h₆ := setup_increment_exact .qubits3 (putIO v₂ none) S₅ (2*n+2).bits
    (by simp [S₅,incrementBank])
    (by simp [S₅,S₄,S₃,S₂,S₁,S₀,numericBase,originalsOnly])
  let S₆ := Function.update S₅ .qubits (2*n+3).bits
  have h₆' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.increment .qubits3 .carry) (putIO v₂ none) S₅)
      (sourceConfig (.copy .remaining none) (putIO v₂ none) S₆)
      (50*(1+(2*n+2).bits.length)^2) := by
    simpa only [afterIncrement,incrementBank,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word_bits,
      setup_put_put_io,Nat.add_assoc] using h₆
  have hb₇ : ∀ k,S₆ (copyBanks .remaining k)=(binaryCopyInput cap.bits).tapes k := by
    intro k; fin_cases k <;>
      simp [S₆,S₅,S₄,S₃,S₂,S₁,S₀,numericBase,originalsOnly,copyBanks,binaryCopyInput]
  obtain ⟨v₇,h₇⟩ := setup_copy .remaining (putIO v₂ none) S₆ cap.bits hb₇
  have hf : Function.update S₆ .remaining cap.bits=setupFrame fields w cap n := by
    funext b
    cases b <;>
      simp [S₆,S₅,S₄,S₃,S₂,S₁,S₀,setupFrame,numericBase]
  have h₇' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.copy .remaining none) (putIO v₂ none) S₆)
      (sourceConfig .setupDone v₇ (setupFrame fields w cap n))
      ((5*cap.bits.length+4)*(12*cap.bits.length+9)) := by
    rw [setup_copy_frame .remaining S₆ cap.bits hb₇] at h₇
    have hport : copyBanks .remaining 1=Bank.remaining := rfl
    rw [hport,hf] at h₇
    simpa only [afterCopy] using h₇
  refine ⟨v₇,?_⟩
  simpa only [setupMetadataCost,S₀,S₁,S₂,S₃,S₄,S₅,S₆] using
    (((((h₁'.trans h₂').trans h₃).trans h₄').trans h₅').trans h₆').trans h₇'

theorem setup_execution :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (v : Local),
    let fields := originalFields A Ω T E Z n p q i₀
    let r := (computedRawSchedule A Ω T E Z).value
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.transfer .boot 0) v (setupInputStore fields))
      (sourceConfig .setupDone v' (setupFrame fields r.windowBits r.retryFuel n))
      (((((setupParsingCost fields+(5*(fields 0).length+4)*(12*(fields 0).length+9))+
        C*W^6)+(rawScheduleOutputStream r).length*
        (2*(rawScheduleOutputStream r).length+5)+3)+rawExtractionCost r)+
        setupMetadataCost n r.retryFuel) := by
  obtain ⟨C,hC,hsource⟩ := setup_to_scalar_reader
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ v
  obtain ⟨v₁,h₁⟩ := hsource A Ω T E Z ha haw he he1 hz hz1 n p q i₀ v
  obtain ⟨v₂,h₂⟩ := setup_extract (originalFields A Ω T E Z n p q i₀)
    (computedRawSchedule A Ω T E Z).value v₁
  obtain ⟨v₃,h₃⟩ := setup_finish_metadata (originalFields A Ω T E Z n p q i₀)
    (computedRawSchedule A Ω T E Z).value.windowBits
    (computedRawSchedule A Ω T E Z).value.retryFuel n rfl v₂
  exact ⟨v₃,(h₁.trans h₂).trans h₃⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
