import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Preserve one original natural prefix while physically invoking a fixed raw
machine on the remaining actual word. All parser, flag, simulation and packing
operations are charged; the parent has only its two concatenated input words. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefixCall
inductive Slot where
 | front (j : PaidPellPrecisionParity.Slot) | call (j : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | pack (j : PaidIndexedScoreInputPack.Slot) | result
 deriving DecidableEq,Fintype
inductive Label (qM : ℕ) where
 | front (l : PaidPellPrecisionParity.Label) | discard | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM)
 | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qM : ℕ) : Inhabited (Label qM) := ⟨.front default⟩
abbrev Local := PaidPellPrecisionParity.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qM : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qM) Local
abbrev rawSlot : Slot := .front PaidPellPrecisionParity.rawSlot
abbrev outputSlot : Slot := .pack PaidIndexedScoreInputPack.outputSlot
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellPrecisionParity.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,v.2.1,w)
def callCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot | .raw=>.front .tail | .output=>.result | j=>.call j
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.front .precision | .precision=>.result | j=>.pack j
def program {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) :
 Label qM→TM2.Stmt (fun _ : Slot=>Bool) (Label qM) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front .discard getFront putFront (PaidPellPrecisionParity.program l)
 | .discard=>.pop (.front .parity) putIO (.load (fun v=>putIO v default) (.goto (fun _=>.call default)))
 | .call l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt callCode Label.call (.pack default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 kept : Bits
 flag : Bits
 input : Bits
 result : Bits
 output : Bits
def empty : Store:=⟨[],[],[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .front j=>match j with
   | .raw=>X.raw | .precision=>X.kept | .parity=>X.flag | .tail=>X.input | _=>[]
 | .call _=>[]
 | .pack j=>match j with | .output=>X.output | _=>[]
 | .result=>X.result
def input (w : ℕ) (bits : Bits) := natBits w++bits
def output (w : ℕ) (bits : Bits) := natBits w++bits
def initial {qM : ℕ} (w : ℕ) (bits : Bits) : Config qM:=TM2.init rawSlot (input w bits).reverse
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def budget (w : ℕ) (bits out : Bits) (time : ℕ) := PaidPellPrecisionParity.budget w bits+20+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget bits.length time+PaidIndexedScoreInputPack.budget (natBits w) out [] []+1

def sourceSize (n o t : ℕ) := 1000*(1+n)^2+20+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n t+200*(1+n+o)^2+1
def sizeBudget (n o t : ℕ) := (1+n)^2+sourceSize n o t+(1+n+o)^2
private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
  classical
  funext j
  by_cases h:∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {qM : ℕ}
    (Mraw : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label qM) (ret : Label qM) (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program Mraw (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (X Y : Slot→Bits) (a b : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,a⟩ ⟨none,last,b⟩ B)
    (hX : ∀ k,X (code k)=a k) (hY : ∀ k,Y (code k)=b k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program Mraw) ⟨some (labels l),default,X⟩ ⟨some ret,put default last,Y⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bit)
    hg hp M (program Mraw) hcode default ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X a hinj hX
  have hf:=frame_eq code hinj X Y b hY ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc


private theorem callCode_inj : Function.Injective callCode := by
 intro a b h;cases a <;> cases b <;> simp_all [callCode]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]
section Execution
variable {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
def fronted (w : ℕ) (bits : Bits) : Store:=
 {empty with kept:=(natBits w).reverse,flag:=[decide (Even w)],input:=bits.reverse}
theorem front_call (w : ℕ) (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial w bits) ⟨some .discard,default,state (fronted w bits)⟩
 (PaidPellPrecisionParity.budget w bits) := by
 let X:Store:={empty with raw:=(input w bits).reverse}
 have e:=lift M Slot.front (fun _ _ h=>Slot.front.inj h) Label.front .discard getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellPrecisionParity.program (fun _=>rfl)
  (state X) (state (fronted w bits)) (PaidPellPrecisionParity.initial w bits).stk
  (PaidPellPrecisionParity.finalState w bits) default default _ (PaidPellPrecisionParity.source_exec w bits)
  (by intro j;cases j <;> simp [state,X,empty,input,PaidPellPrecisionParity.initial,TM2.init,
    PaidPellPrecisionParity.rawSlot,PaidPellPrecisionParity.input])
  (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with | front j=>exact (hj j rfl).elim | _=>rfl)
 have hi:initial (qM:=qM) w bits=⟨some (.front default),default,state X⟩:=by
  unfold initial TM2.init
  congr 1
  funext j;cases j with
  | front j=>cases j <;> simp [state,X,empty,rawSlot,PaidPellPrecisionParity.rawSlot]
  | call j=>cases j <;> simp [state,rawSlot]
  | pack j=>cases j <;> simp [state,X,empty,rawSlot]
  | _=>simp [state,X,empty,rawSlot]
 rw [hi]
 have hdef : putFront (default : Local) default = default := by
  apply Prod.ext <;> rfl
 simpa only [hdef] using e

theorem discard_call (X : Store) (b : Bool) (h:X.flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .discard,default,state X⟩
  ⟨some (.call default),default,state {X with flag:=[]}⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,h]
   constructor
   · rfl
   · funext j;cases j with | front j=>cases j <;> simp [state] | _=>rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,h]

def called (X : Store) (word : Bits) : Store:={X with input:=[],result:=word.reverse}
theorem call_call (X : Store) (bits word : Bits) (time space : ℕ)
 (hi:X.input=bits.reverse) (he:X.result=[]) (h:Runs M bits word time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call default),default,state X⟩
  ⟨some (.pack default),default,state (called X word)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget bits.length time) := by
 have e:=lift M callCode callCode_inj Label.call (.pack default) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _=>rfl)
  (state X) (state (called X word)) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=qM) bits).stk
  (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot word.reverse) default default _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M bits word time space h)
  (by intro j;cases j with | raw=>exact hi | output=>exact he | _=>rfl)
  (by intro j;cases j <;> simp [callCode,state,called,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
  (by intro j hj;cases j with
   | front j=>cases j with | tail=>exact (hj .raw rfl).elim | _=>rfl
   | result=>exact (hj .output rfl).elim
   | _=>rfl)
 have hdef : putCall (default : Local) default = default := by
  apply Prod.ext <;> rfl
 simpa only [hdef] using e

def packed (X : Store) (word : Bits) : Store:={X with kept:=[],result:=[],output:=word.reverse}
theorem pack_call (X : Store) (kept result : Bits)
 (hP:X.kept=kept.reverse) (hR:X.result=result.reverse) (he:X.output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.pack default),default,state X⟩
  ⟨some .done,default,state (packed X (kept++result))⟩
  (PaidIndexedScoreInputPack.budget kept result [] []) := by
 have e:=lift M packCode packCode_inj Label.pack .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  (state X) (state (packed X (kept++result))) (PaidIndexedScoreInputPack.initial kept result [] []).stk
  (PaidIndexedScoreInputPack.finalState kept result [] []) default default _ (PaidIndexedScoreInputPack.source_exec kept result [] [])
  (by intro j;rw [PaidIndexedScoreInputPack.initial_state];cases j <;> simp [packCode,state,hP,hR,he,
   PaidIndexedScoreInputPack.targetSlot,PaidIndexedScoreInputPack.precisionSlot,PaidIndexedScoreInputPack.coordinatesSlot,PaidIndexedScoreInputPack.signSlot])
  (by intro j;cases j <;> simp [packCode,state,packed,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord])
  (by intro j hj;cases j with
   | front j=>cases j with | precision=>exact (hj .target rfl).elim | _=>rfl
   | result=>exact (hj .precision rfl).elim
   | pack j=>cases j <;> first | exact (hj .output rfl).elim | rfl
   | _=>rfl)
 have hdef : putIO (default : Local) default = default := by
  apply Prod.ext <;> rfl
 simpa only [hdef] using e
end Execution

theorem source_exec {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
 (w : ℕ) (bits out : Bits) (time space : ℕ) (h:Runs M bits out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial w bits) ⟨none,default,finalState (output w out)⟩ (budget w bits out time) := by
 let X0:=fronted w bits
 let X1:Store:={X0 with flag:=[]}
 let X2:=called X1 out
 let X3:=packed X2 (output w out)
 have e0:=front_call M w bits
 have e1:=discard_call M X0 (decide (Even w)) rfl
 have e2:=call_call M X1 bits out time space rfl rfl h
 have e3:=pack_call M X2 (natBits w) out rfl rfl rfl
 have hf:state X3=finalState (output w out):=by
  funext j;cases j with
  | front j=>cases j <;> simp [state,X3,packed,X2,called,X1,X0,fronted,empty,finalState,outputSlot]
  | call j=>cases j <;> simp [state,finalState,outputSlot]
  | pack j=>cases j <;> simp [state,X3,packed,finalState,outputSlot]
  | _=>simp [state,X3,packed,finalState,outputSlot]
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state X3⟩ ⟨none,default,state X3⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((e0.trans e1).trans e2).trans e3).trans ed)
 rw [hf] at ee
 exact ee

theorem output_slot (word : Bits) : finalState word outputSlot=word.reverse:=by simp [finalState]

theorem budget_bound (w : ℕ) (bits out : Bits) (time : ℕ) :
 budget w bits out time≤sourceSize (input w bits).length out.length time := by
 let n:=(input w bits).length
 have hp:=PaidPellPrecisionParity.budget_bound w bits
 have hw:(natBits w).length≤n:=by simp only [n,input,List.length_append];omega
 have hi:bits.length≤n:=by simp only [n,input,List.length_append];omega
 have hc:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget bits.length time≤Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n time:=by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget;gcongr
 have hpack:PaidIndexedScoreInputPack.budget (natBits w) out [] []≤200*(1+n+out.length)^2:=by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  exact Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega) 2)
 change PaidPellPrecisionParity.budget w bits≤1000*(1+n)^2 at hp
 unfold budget sourceSize
 change _≤1000*(1+n)^2+20+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n time+200*(1+n+out.length)^2+1
 omega

theorem sizeBudget_mono {n N o O t T : ℕ} (hn:n≤N) (ho:o≤O) (ht:t≤T) :
 sizeBudget n o t≤sizeBudget N O T := by
 unfold sizeBudget sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- Lift one fixed child machine while preserving an actual original natural
prefix. The wrapper machine and its coefficient precede every runtime field,
child output and child resource bound. Parent space uses the full paid clock. -/
theorem raw_lift {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) :
 ∃ (states coef : ℕ) (N : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (w : ℕ) (bits out : Bits) (time space : ℕ),Runs M bits out time space→
 Runs N (input w bits) (output w out)
  (coef*sizeBudget (input w bits).length out.length time)
  (coef*sizeBudget (input w bits).length out.length time) := by
 obtain ⟨states,N,coef,hcoef,hN⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program M) rawSlot outputSlot
 refine ⟨states,coef,N,hcoef,?_⟩
 intro w bits out time space h
 obtain ⟨ticks,hr,hclock⟩:=source_exec M w bits out time space h
 have hraw:=hN (input w bits) (output w out) ticks default hr
 have hb:=budget_bound w bits out time
 have ho:(output w out).length≤(input w bits).length+out.length:=by
  simp only [output,input,List.length_append];omega
 have ho2:(1+(output w out).length)^2≤(1+(input w bits).length+out.length)^2:=by
  simpa only [Nat.add_assoc] using Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program M) ticks (TM2.init rawSlot (input w bits).reverse)≤budget w bits out time at hclock
 have hf:(1+(input w bits).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program M) ticks
  (TM2.init rawSlot (input w bits).reverse)+(1+(output w out).length)^2≤
  sizeBudget (input w bits).length out.length time:=by
  unfold sizeBudget
  omega
 exact runs_mono hraw (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefixCall
