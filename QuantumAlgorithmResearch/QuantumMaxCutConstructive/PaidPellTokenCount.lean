import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIndexEnumeration
import Qatlib.Concepts.FreshCopyExec.QpeConsumers.FreshCopyExecution
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Count an actual stream of original Pell tokens. Every token is parsed,
its two returned work words are drained, and one real tally bit is pushed.
LengthCounter consumes that tally to construct the binary count; NatEmit
serializes it, and both retained counter and markers are physically drained. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenCount

abbrev Token := ℕ × ℕ × ℕ × Bool
def token (a : Token) : Bits := PaidPellIndexEnumeration.encodeNatural a.1 a.2.1 a.2.2.1 a.2.2.2
def stream (xs : List Token) : Bits := xs.flatMap token
abbrev input := stream
theorem stream_cons (a : Token) (xs : List Token) : stream (a::xs)=token a++stream xs := rfl
theorem token_input (a : Token) (tail : Bits) : token a++tail=
 PaidPellTokenInput.input a.1 a.2.1 a.2.2.1 a.2.2.2 tail := rfl
theorem token_length_pos (a : Token) : 0<(token a).length := by
 simp only [token,PaidPellIndexEnumeration.encodeNatural,List.length_append,natBits_length]
 omega
theorem length_le_input (xs : List Token) : xs.length ≤(input xs).length := by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>
  have h:=token_length_pos a
  simp only [input,stream_cons,List.length_cons,List.length_append] at ih ⊢
  omega

inductive Slot where
 | token (k : PaidPellTokenInput.Slot) | tally | count | temporary | markers | output
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1) | check | bridge (l : Fin 1) | token (l : PaidPellTokenInput.Label)
 | drain (sign : Bool) (l : Fin 1) | bump | length (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.Label)
 | emit (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | clear (markers : Bool) (l : Fin 1) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := PaidPellTokenInput.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .token PaidPellTokenInput.rawSlot
abbrev outputSlot : Slot := .output
def getToken (v : Local) := v.1
def putToken (v : Local) (w : PaidPellTokenInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def startCode : Fin 2→Slot | 0=>rawSlot | _=>.token PaidPellTokenInput.readerSlot
def bridgeCode : Fin 2→Slot | 0=>.token PaidPellTokenInput.readerSlot | _=>rawSlot
def drainSlot (sign : Bool) : Slot := .token (if sign then PaidPellTokenInput.signSlot else PaidPellTokenInput.rstSlot)
def clearSlot (markers : Bool) : Slot := if markers then .markers else .count
def lengthCode : Fin 4→Slot | 0=>.count | 1=>.temporary | 2=>.markers | _=>.tally
def emitCode : Fin 3→Slot | 0=>.count | 1=>.temporary | _=>.output
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start .check getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .check=>.pop (.token PaidPellTokenInput.readerSlot) putIO
    (.branch (fun v=>(getIO v).isSome)
      (.push (.token PaidPellTokenInput.readerSlot) (fun v=>(getIO v).getD false)
       (.load (fun v=>putIO v default) (.goto (fun _=>.bridge 0))))
      (.load (fun v=>putIO v default) (.goto (fun _=>.length .count))))
 | .bridge l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bridgeCode Label.bridge (.token default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .token l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.token Label.token (.drain false 0) getToken putToken (PaidPellTokenInput.program l)
 | .drain s l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>drainSlot s) (Label.drain s)
    (if s then .bump else .drain true 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .bump=>.push .tally (fun _=>false) (.load (fun _=>default) (.goto (fun _=>.check)))
 | .length l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt lengthCode Label.length (.emit .count) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program l)
 | .emit l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emit (.clear false 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .clear s l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>clearSlot s) (Label.clear s)
    (if s then .done else .clear true 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done=>.load (fun _=>default) .halt
def state (raw reader rst sign tally count markers out : Bits) : Slot→Bits
 | .token k=>PaidPellTokenInput.state raw reader [] rst [] sign k
 | .tally=>tally | .count=>count | .markers=>markers | .output=>out | _=>[]
def initial (xs : List Token) : Config := TM2.init rawSlot (input xs).reverse
def finalState (count : ℕ) : Slot→Bits := Function.update (fun _=>[]) outputSlot (natBits count).reverse
def budget (xs : List Token) : ℕ := 1000000*(1+(input xs).length)^3

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label) (ret : Label)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→T j=S j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),v,S⟩ ⟨some ret,put v last,T⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
  hg hp M program hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
 have hf:=frame_eq code hinj S T t hT hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
    Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc
private theorem startCode_injective : Function.Injective startCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [startCode,rawSlot]
private theorem bridgeCode_injective : Function.Injective bridgeCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [bridgeCode,rawSlot]
private theorem lengthCode_injective : Function.Injective lengthCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [lengthCode]
private theorem emitCode_injective : Function.Injective emitCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [emitCode]

theorem start_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
  ⟨some .check,default,state [] bits [] [] [] [] [] []⟩ (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse : Config)=
  ⟨some (.start 0),default,state bits.reverse [] [] [] [] [] [] []⟩ := by
  change (⟨some (.start 0),default,Function.update (fun _=>[]) rawSlot bits.reverse⟩ : Config)=_
  congr 1;funext k;cases k with
  | token k=>cases k <;> simp [state,rawSlot,PaidPellTokenInput.state,PaidPellTokenInput.rawSlot]
  | _=>rfl
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_injective Label.start .check getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases k <;> rfl
 · intro j hj;cases j with
   | token k=>cases k <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim
   | _=>rfl

theorem check_nil_call (tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .check,default,state [] [] [] [] tally [] [] []⟩
  ⟨some (.length .count),default,state [] [] [] [] tally [] [] []⟩ 3 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,PaidPellTokenInput.state,getIO,putIO]
   rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,TM2.stepAux,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,
    PaidPellTokenInput.state,getIO,putIO]
theorem check_cons_call (bit : Bool) (bits tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .check,default,state [] (bit::bits) [] [] tally [] [] []⟩
  ⟨some (.bridge 0),default,state [] (bit::bits) [] [] tally [] [] []⟩
  (20*(1+(bit::bits).length)^2) := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,PaidPellTokenInput.state,getIO,putIO]
   rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,TM2.stepAux,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,
    PaidPellTokenInput.state,getIO,putIO]
   nlinarith only [Nat.zero_le bits.length,Nat.zero_le (bits.length^2)]

theorem bridge_call (bits tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.bridge 0),default,state [] bits [] [] tally [] [] []⟩
  ⟨some (.token default),default,state bits.reverse [] [] [] tally [] [] []⟩
  (20*(1+bits.length)^2) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift bridgeCode bridgeCode_injective Label.bridge (.token default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases k <;> rfl
 · intro j hj;cases j with
   | token k=>cases k <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim
   | _=>rfl

theorem token_call (a : Token) (tail tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.token default),default,state (token a++tail).reverse [] [] [] tally [] [] []⟩
  ⟨some (.drain false 0),default,state [] tail
   (PaidPellTokenInput.rstWord a.1 a.2.1 a.2.2.1).reverse [a.2.2.2] tally [] [] []⟩
  (50000*(1+(token a++tail).length)^2) := by
 have e:=lift Slot.token (fun _ _ h=>Slot.token.inj h) Label.token (.drain false 0)
  getToken putToken (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidPellTokenInput.program (fun _=>rfl) default
  (state (token a++tail).reverse [] [] [] tally [] [] [])
  (state [] tail (PaidPellTokenInput.rstWord a.1 a.2.1 a.2.2.1).reverse [a.2.2.2] tally [] [] [])
  (PaidPellTokenInput.initial a.1 a.2.1 a.2.2.1 a.2.2.2 tail).stk
  (PaidPellTokenInput.finalState a.1 a.2.1 a.2.2.1 a.2.2.2 tail)
  default default _ (PaidPellTokenInput.source_exec a.1 a.2.1 a.2.2.1 a.2.2.2 tail)
  (by intro k;cases k <;> simp [state,PaidPellTokenInput.state,PaidPellTokenInput.initial,
    TM2.init,PaidPellTokenInput.rawSlot,←token_input])
  (by intro k;cases k <;> rfl)
  (by intro j hj;cases j with | token k=>exact (hj k rfl).elim | _=>rfl)
 have hdefault : putToken (default : Local) default = default := rfl
 simpa only [hdefault,PaidPellTokenInput.budget,PaidPellTokenInput.budgetCoefficient,←token_input] using e

theorem drain_rst_call (reader rst sign tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain false 0),default,state [] reader rst sign tally [] [] []⟩
  ⟨some (.drain true 0),default,state [] reader [] sign tally [] [] []⟩
  (rst.length^2+3*rst.length+3) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run rst (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock rst (getIO default)
 refine lift (fun _ : Fin 1=>drainSlot false) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain false) (.drain true 0) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨rst.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k;fin_cases k;rfl
 · intro k;fin_cases k;rfl
 · intro j hj;cases j with
   | token k=>cases k <;> first | rfl | exact (hj 0 rfl).elim
   | _=>rfl
theorem drain_sign_call (reader sign tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain true 0),default,state [] reader [] sign tally [] [] []⟩
  ⟨some .bump,default,state [] reader [] [] tally [] [] []⟩
  (sign.length^2+3*sign.length+3) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run sign (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock sign (getIO default)
 refine lift (fun _ : Fin 1=>drainSlot true) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain true) .bump getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨sign.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k;fin_cases k;rfl
 · intro k;fin_cases k;rfl
 · intro j hj;cases j with
   | token k=>cases k <;> first | rfl | exact (hj 0 rfl).elim
   | _=>rfl
theorem bump_call (reader tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .bump,default,state [] reader [] [] tally [] [] []⟩
  ⟨some .check,default,state [] reader [] [] (false::tally) [] [] []⟩
  (2*tally.length+4) := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state]
   funext j;cases j <;> rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,TM2.stepAux,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state]
   omega

theorem step_call (a : Token) (xs : List Token) (tally : Bits) (W : ℕ)
 (hl : (stream (a::xs)).length+tally.length+(a::xs).length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .check,default,state [] (stream (a::xs)) [] [] tally [] [] []⟩
  ⟨some .check,default,state [] (stream xs) [] [] (false::tally) [] [] []⟩
  (60000*(1+W)^2) := by
 have hnonempty : stream (a::xs)≠[] := by
  have h:=token_length_pos a
  simp only [stream_cons,List.length_append] at hl
  intro he
  have hz:=congrArg List.length he
  simp only [stream_cons,List.length_append,List.length_nil] at hz
  omega
 have e0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some .check,default,state [] (stream (a::xs)) [] [] tally [] [] []⟩
  ⟨some (.bridge 0),default,state [] (stream (a::xs)) [] [] tally [] [] []⟩
  (20*(1+(stream (a::xs)).length)^2) := by
  cases he:stream (a::xs) with
  | nil=>exact (hnonempty he).elim
  | cons bit bits=>exact check_cons_call bit bits tally
 have e1:=bridge_call (stream (a::xs)) tally
 have e2:=token_call a (stream xs) tally
 rw [←stream_cons] at e2
 have e3:=drain_rst_call (stream xs)
  (PaidPellTokenInput.rstWord a.1 a.2.1 a.2.2.1).reverse [a.2.2.2] tally
 have e4:=drain_sign_call (stream xs) [a.2.2.2] tally
 have e5:=bump_call (stream xs) tally
 apply (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).mono
 have hreader : (stream (a::xs)).length ≤ W := by omega
 have htally : tally.length ≤ W := by omega
 have hrst : (PaidPellTokenInput.rstWord a.1 a.2.1 a.2.2.1).reverse.length ≤ W := by
  have htok : (PaidPellTokenInput.rstWord a.1 a.2.1 a.2.2.1).length ≤ (token a).length := by
   simp only [PaidPellTokenInput.rstWord,token,PaidPellIndexEnumeration.encodeNatural,List.length_append]
   omega
  simp only [List.length_reverse]
  simp only [stream_cons,List.length_append] at hreader
  omega
 have hpow:=Nat.pow_le_pow_left (Nat.add_le_add_left hreader 1) 2
 have hrstpow:=Nat.pow_le_pow_left hrst 2
 have hpos : 1 ≤(1+W)^2 := Nat.one_le_pow 2 _ (by omega)
 change 20*(1+(stream (a::xs)).length)^2+20*(1+(stream (a::xs)).length)^2+
  50000*(1+(stream (a::xs)).length)^2+
  ((PaidPellTokenInput.rstWord a.1 a.2.1 a.2.2.1).reverse.length^2+
   3*(PaidPellTokenInput.rstWord a.1 a.2.1 a.2.2.1).reverse.length+3)+
  (1^2+3*1+3)+(2*tally.length+4) ≤ _
 nlinarith only [hpow,hrstpow,hrst,htally,hpos,Nat.zero_le W]

theorem scan_exec (xs : List Token) (tally : Bits) (W : ℕ)
 (hl : (stream xs).length+tally.length+xs.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .check,default,state [] (stream xs) [] [] tally [] [] []⟩
  ⟨some (.length .count),default,state [] [] [] [] (List.replicate xs.length false++tally) [] [] []⟩
  (60000*xs.length*(1+W)^2+3) := by
 induction xs generalizing tally with
 | nil=>simpa only [stream,List.flatMap_nil,List.length_nil,List.replicate_zero,List.nil_append,
     Nat.mul_zero,Nat.zero_mul,Nat.zero_add] using check_nil_call tally
 | cons a xs ih=>
  have es:=step_call a xs tally W hl
  have ht : (stream xs).length+(false::tally).length+xs.length ≤ W := by
   simp only [stream_cons,List.length_append,List.length_cons] at hl ⊢
   omega
  have et:=ih (false::tally) ht
  have he : List.replicate xs.length false++(false::tally)=
   List.replicate (a::xs).length false++tally := by
   simp only [List.length_cons,List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]
  rw [he] at et
  apply (es.trans et).mono
  simp only [List.length_cons]
  ring_nf
  omega

theorem length_call (tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.length .count),default,state [] [] [] [] tally [] [] []⟩
  ⟨some (.emit .count),default,state [] [] [] [] [] tally.length.bits
   (List.replicate tally.length true) []⟩
  (100*(tally.length+1)*(1+2*tally.length)^2) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.complete 0 tally [] (getIO default)
 simp only [Nat.zero_add,List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift lengthCode lengthCode_injective Label.length (.emit .count) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases k <;> rfl
 · intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim
theorem emit_call (m : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.emit .count),default,state [] [] [] [] [] m.bits (List.replicate m true) []⟩
  ⟨some (.clear false 0),default,state [] [] [] [] [] m.bits
   (List.replicate m true) (natBits m).reverse⟩ (100*(1+m.bits.length)^2) := by
 obtain ⟨hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete m [] (getIO default)
 simp only [List.append_nil,List.length_nil] at hr hc
 refine lift emitCode emitCode_injective Label.emit (.clear false 0) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨4*m.bits.length+5,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases k <;> rfl
 · intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim
theorem clear_count_call (count markers out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.clear false 0),default,state [] [] [] [] [] count markers out⟩
  ⟨some (.clear true 0),default,state [] [] [] [] [] [] markers out⟩
  (count.length^2+3*count.length+3) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run count (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock count (getIO default)
 refine lift (fun _ : Fin 1=>clearSlot false) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.clear false) (.clear true 0) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) default _ _ _ _ _ _ _ ⟨count.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k;fin_cases k;rfl
 · intro k;fin_cases k;rfl
 · intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim
theorem clear_markers_call (markers out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.clear true 0),default,state [] [] [] [] [] [] markers out⟩
  ⟨some .done,default,state [] [] [] [] [] [] [] out⟩
  (markers.length^2+3*markers.length+3) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run markers (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock markers (getIO default)
 refine lift (fun _ : Fin 1=>clearSlot true) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.clear true) .done getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) default _ _ _ _ _ _ _ ⟨markers.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k;fin_cases k;rfl
 · intro k;fin_cases k;rfl
 · intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim
theorem clean_state (out : Bits) : state [] [] [] [] [] [] [] out=
 Function.update (fun _=>[]) outputSlot out := by
 funext j;cases j with
 | token k=>cases k <;> simp [state,PaidPellTokenInput.state,outputSlot]
 | _=>simp [state,outputSlot]

theorem finish_exec (tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.length .count),default,state [] [] [] [] tally [] [] []⟩
  ⟨none,default,finalState tally.length⟩ (1000*(1+tally.length)^3) := by
 let m:=tally.length
 have e0:=length_call tally
 have e1:=emit_call m
 have e2:=clear_count_call m.bits (List.replicate m true) (natBits m).reverse
 have e3:=clear_markers_call (List.replicate m true) (natBits m).reverse
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state [] [] [] [] [] [] [] (natBits m).reverse⟩
  ⟨none,default,state [] [] [] [] [] [] [] (natBits m).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=(((e0.trans e1).trans e2).trans e3).trans ed
 rw [clean_state] at ee
 apply ee.mono
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le m
 have hb2:=Nat.pow_le_pow_left hb 2
 have hemit:=Nat.pow_le_pow_left (Nat.add_le_add_left hb 1) 2
 change 100*(m+1)*(1+2*m)^2+100*(1+m.bits.length)^2+
  (m.bits.length^2+3*m.bits.length+3)+
  ((List.replicate m true).length^2+3*(List.replicate m true).length+3)+1 ≤1000*(1+m)^3
 simp only [List.length_replicate]
 nlinarith only [hb,hb2,hemit,Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3)]

theorem source_exec (xs : List Token) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial xs) ⟨none,default,finalState xs.length⟩ (budget xs) := by
 let N:=(input xs).length
 let W:=2*N
 have hlen : xs.length ≤ N:=length_le_input xs
 have e0:=start_call (input xs)
 have e1:=scan_exec xs [] W (by
  change N+[].length+xs.length ≤2*N
  simp only [List.length_nil,Nat.add_zero]
  omega)
 have e2:=finish_exec (List.replicate xs.length false)
 simp only [List.append_nil] at e1
 simp only [List.length_replicate] at e2
 apply ((e0.trans e1).trans e2).mono
 have h23 : (1+N)^2 ≤(1+N)^3:=Nat.pow_le_pow_right (by omega) (by decide)
 have hpos : 1 ≤(1+N)^3:=Nat.one_le_pow 3 _ (by omega)
 have hfinish:=Nat.pow_le_pow_left (Nat.add_le_add_left hlen 1) 3
 have hscan : 60000*xs.length*(1+W)^2 ≤240000*(1+N)^3 := by
  calc
   _ ≤60000*N*(2*(1+N))^2 := by gcongr;dsimp [W];omega
   _ ≤240000*(1+N)^3 := by ring_nf;omega
 change 20*(1+N)^2+(60000*xs.length*(1+W)^2+3)+1000*(1+xs.length)^3 ≤1000000*(1+N)^3
 omega

theorem output_length_bound (xs : List Token) : (natBits xs.length).length ≤2*(input xs).length+1 := by
 have h:=length_le_input xs
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le xs.length
 rw [natBits_length]
 omega

/-- The raw machine is fixed before every original token stream. No count,
header, parameter table, clock or child run is supplied. -/
theorem raw_count :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ xs : List Token, Runs M (input xs) (natBits xs.length)
  (coef*(1+(input xs).length)^3) (coef*(1+(input xs).length)^3) := by
 obtain ⟨q,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨q,2000000*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro xs
 obtain ⟨ticks,hr,hclock⟩:=source_exec xs
 have h:=hM (input xs) (natBits xs.length) ticks default hr
 have hout:=output_length_bound xs
 have hp:=Nat.pow_le_pow_left (Nat.add_le_add_left hout 1) 2
 have h23 : (1+(input xs).length)^2 ≤(1+(input xs).length)^3 :=
  Nat.pow_le_pow_right (by omega) (by decide)
 have hb : (1+(input xs).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input xs).reverse)+
  (1+(natBits xs.length).length)^2 ≤2000000*(1+(input xs).length)^3 := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input xs).reverse)
   ≤1000000*(1+(input xs).length)^3 at hclock
  nlinarith only [hclock,hp,h23,Nat.zero_le (input xs).length]
 have hm : C*((1+(input xs).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input xs).reverse)+
  (1+(natBits xs.length).length)^2) ≤(2000000*C)*(1+(input xs).length)^3 := by
  calc
   _ ≤C*(2000000*(1+(input xs).length)^3) := Nat.mul_le_mul_left C hb
   _ =_ := by ring
 exact runs_mono h hm hm

def ofIndex {k : ℕ} (i : PellRationalSelection.Index k) : Token :=
 (i.1.1.val,i.1.2.1.val,i.1.2.2.val,i.2)
theorem input_indices {k : ℕ} (xs : List (PellRationalSelection.Index k)) :
 input (xs.map ofIndex)=xs.flatMap PaidPellIndexEnumeration.encodeIndex := by
 simp only [input,stream,List.flatMap_map]
 rfl

theorem pell_count :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (xs : List (PellRationalSelection.Index k)),
  Runs M (xs.flatMap PaidPellIndexEnumeration.encodeIndex) (natBits xs.length)
   (coef*(1+(xs.flatMap PaidPellIndexEnumeration.encodeIndex).length)^3)
   (coef*(1+(xs.flatMap PaidPellIndexEnumeration.encodeIndex).length)^3) := by
 obtain ⟨q,C,M,hC,hM⟩:=raw_count
 refine ⟨q,C,M,hC,?_⟩
 intro k xs
 simpa only [input_indices,List.length_map] using hM (xs.map ofIndex)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenCount
