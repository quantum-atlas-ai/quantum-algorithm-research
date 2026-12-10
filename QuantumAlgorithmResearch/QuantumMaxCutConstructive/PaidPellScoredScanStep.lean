import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStateInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStatePack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! One physical pending-preserving scored scan body. Empty streams are
actually reconstructed. A nonempty stream is popped and restored before its
head token is parsed. The original context and precision are copied for the
actual update call, then consumed while repacking the new canonical state. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanStep
abbrev F := PaidPellScanStateInput.Slot
abbrev T := PaidPellTokenInput.Slot
abbrev C := PaidWordCopy.Slot
abbrev O := PaidFramedPairPack.Slot
abbrev I := PaidIndexedScoreInputPack.Slot
abbrev B := PaidBinaryMachineCall.Slot
abbrev P := PaidPellScanStatePack.Slot
inductive Slot where
  | front (k : F) | token (k : T) | copy (precision : Bool) (k : C)
  | old (k : O) | assemble (k : I) | call (k : B) | pack (k : P)
  | reuseF | result
  deriving DecidableEq, Fintype
inductive Label (q : ℕ) where
  | front (l : PaidPellScanStateInput.Label) | old (l : PaidFramedPairPack.Label)
  | inspect | reuse (stage : Bool) (l : Fin 1) | bridge (l : Fin 1)
  | token (l : PaidPellTokenInput.Label) | copy (precision : Bool) (l : PaidWordCopy.Label)
  | assemble (l : PaidIndexedScoreInputPack.Label) | call (l : PaidBinaryMachineCall.Label q)
  | pack (l : PaidPellScanStatePack.Label) | done
  deriving DecidableEq, Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.front default⟩
abbrev Local := PaidPellScanStateInput.Local × PaidPellTokenInput.Local × PaidBinaryMachineCall.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q) Local
abbrev rawSlot : Slot := .front PaidPellScanStateInput.rawSlot
abbrev outputSlot : Slot := .pack PaidPellScanStatePack.outputSlot
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellScanStateInput.Local) : Local := (w,v.2)
def getToken (v : Local) := v.2.1
def putToken (v : Local) (w : PaidPellTokenInput.Local) : Local := (v.1,w,v.2.2)
def getCall (v : Local) := v.2.2.1
def putCall (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getIO (v : Local) := v.2.2.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,v.2.1,v.2.2.1,w)
def oldCode : O→Slot
  | .left=>.front PaidPellScanStateInput.incPayloadSlot
  | .right=>.front PaidPellScanStateInput.incScoreSlot | k=>.old k
def reuseCode (stage : Bool) : Fin 2→Slot
  | 0=>if stage then .reuseF else .old PaidFramedPairPack.outputSlot
  | _=>if stage then .result else .reuseF
def bridgeCode : Fin 2→Slot
  | 0=>.front PaidPellScanStateInput.readerSlot | _=>.token PaidPellTokenInput.rawSlot
def copyCode (precision : Bool) : C→Slot
  | .source=>.front (if precision then PaidPellScanStateInput.precisionSlot else PaidPellScanStateInput.contextSlot)
  | k=>.copy precision k
def assembleCode : I→Slot
  | .target=>.copy false PaidWordCopy.outputSlot
  | .precision=>.copy true PaidWordCopy.outputSlot
  | .coordinates=>.token PaidPellTokenInput.rstSlot
  | .sign=>.token PaidPellTokenInput.signSlot | k=>.assemble k
def callCode : B→Slot
  | .handoff .first=>.old PaidFramedPairPack.outputSlot
  | .handoff .second=>.assemble PaidIndexedScoreInputPack.outputSlot
  | .call .output=>.result | k=>.call k
def packCode : P→Slot
  | .context=>.front PaidPellScanStateInput.contextSlot
  | .precision=>.front PaidPellScanStateInput.precisionSlot
  | .record=>.result | .reader=>.token PaidPellTokenInput.readerSlot | k=>.pack k
def program {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) :
    Label q→TM2.Stmt (fun _ : Slot=>Bool) (Label q) Local
  | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.old default) getFront putFront (PaidPellScanStateInput.program l)
  | .old l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt oldCode Label.old .inspect getIO putIO (PaidFramedPairPack.program l)
  | .inspect=>.pop (.front PaidPellScanStateInput.readerSlot) putIO
      (.branch (fun v=>(getIO v).isSome)
        (.push (.front PaidPellScanStateInput.readerSlot) (fun v=>(getIO v).getD false)
          (.load (fun v=>putIO v default) (.goto (fun _=>.bridge 0))))
        (.load (fun v=>putIO v default) (.goto (fun _=>.reuse false 0))))
  | .reuse stage l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (reuseCode stage) (Label.reuse stage)
      (if stage then .pack default else .reuse true 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .bridge l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bridgeCode Label.bridge (.token default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .token l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.token Label.token (.copy false default) getToken putToken (PaidPellTokenInput.program l)
  | .copy s l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode s) (Label.copy s)
      (if s then .assemble default else .copy true default) getIO putIO (PaidWordCopy.program l)
  | .assemble l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt assembleCode Label.assemble (.call default) getIO putIO (PaidIndexedScoreInputPack.program l)
  | .call l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt callCode Label.call (.pack default) getCall putCall (PaidBinaryMachineCall.program M l)
  | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidPellScanStatePack.program l)
  | .done=>.load (fun _=>default) .halt

structure Store where
  raw : Bits
  context : Bits
  precision : Bits
  payload : Bits
  score : Bits
  pending : Bits
  tokenRaw : Bits
  tokenReader : Bits
  coordinates : Bits
  sign : Bits
  copied : Bool→Bits
  old : Bits
  current : Bits
  reuse : Bits
  result : Bits
  output : Bits
def empty : Store:=⟨[],[],[],[],[],[],[],[],[],[],fun _=>[],[],[],[],[],[]⟩
def state (S : Store) : Slot→Bits
  | .front k=>match k with
    | .raw=>S.raw | .frame .output=>S.context | .precision=>S.precision
    | .record (.frame .output)=>S.payload | .record .score=>S.score
    | .record (.frame .reader)=>S.pending | _=>[]
  | .token k=>match k with
    | .raw=>S.tokenRaw | .reader=>S.tokenReader | .rst=>S.coordinates | .sign=>S.sign | _=>[]
  | .copy s k=>match k with | .output=>S.copied s | _=>[]
  | .old k=>match k with | .output=>S.old | _=>[]
  | .assemble k=>match k with | .output=>S.current | _=>[]
  | .call _=>[]
  | .pack k=>match k with | .output=>S.output | _=>[]
  | .reuseF=>S.reuse | .result=>S.result
abbrev input := PaidPellScanStateInput.input
def initial {q : ℕ} (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) : Config q :=
  TM2.init rawSlot (input Aword k u x pending).reverse
def finalState (out : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot out.reverse
def recordWord (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := framed u++RedundantGridTable.encode x
def currentInput (Aword : Bits) (k r s t : ℕ) (b : Bool) :=
  PaidIndexedScoreInputPack.outputWord Aword (natBits k) (PaidPellTokenInput.rstWord r s t) [b]
def budgetEmpty (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :=
  PaidPellScanStateInput.budget Aword k u x []+PaidFramedPairPack.budget u (RedundantGridTable.encode x)+20+
    40*(1+(recordWord u x).length)^2+
    PaidPellScanStatePack.budget Aword (natBits k) (recordWord u x) []+1
def budgetCons (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (r s t : ℕ) (b : Bool) (tail out : Bits) (time : ℕ) :=
  PaidPellScanStateInput.budget Aword k u x (PaidPellTokenInput.input r s t b tail)+
    PaidFramedPairPack.budget u (RedundantGridTable.encode x)+
    40*(1+(PaidPellTokenInput.input r s t b tail).length)^2+
    PaidPellTokenInput.budget r s t b tail+PaidWordCopy.budget Aword+PaidWordCopy.budget (natBits k)+
    PaidIndexedScoreInputPack.budget Aword (natBits k) (PaidPellTokenInput.rstWord r s t) [b]+
    PaidBinaryMachineCall.budget (recordWord u x) (currentInput Aword k r s t b) time+
    PaidPellScanStatePack.budget Aword (natBits k) out tail+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
  classical
  funext j
  by_cases h:∃k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {q : ℕ} (R : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label q) (ret : Label q) (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀v w,get (put v w)=w) (hp : ∀v w z,put (put v w) z=put v z)
    (hs : ∀v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀l,program R (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,s⟩ ⟨none,last,t⟩ B)
    (hS : ∀k,S (code k)=s k) (hT : ∀k,T (code k)=t k)
    (ho : ∀j,(∀k,code k≠j)→T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R) ⟨some (labels l),default,S⟩ ⟨some ret,put default last,T⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M (program R) hcode default ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf:=frame_eq code hinj S T t hT ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem oldCode_injective : Function.Injective oldCode := by
  intro a b h;cases a <;> cases b <;> simp_all [oldCode]
private theorem reuseCode_injective (s : Bool) : Function.Injective (reuseCode s) := by
  intro a b h;cases s <;> fin_cases a <;> fin_cases b <;> simp_all [reuseCode]
private theorem bridgeCode_injective : Function.Injective bridgeCode := by
  intro a b h;fin_cases a <;> fin_cases b <;> simp_all [bridgeCode]
private theorem copyCode_injective (s : Bool) : Function.Injective (copyCode s) := by
  intro a b h;cases a <;> cases b <;> simp_all [copyCode]
private theorem assembleCode_injective : Function.Injective assembleCode := by
  intro a b h;cases a <;> cases b <;> simp_all [assembleCode]
private theorem callCode_injective : Function.Injective callCode := by
  intro a b h
  cases a with
  | handoff a=>cases b with
    | handoff b=>cases a <;> cases b <;> simp_all [callCode]
    | call b=>cases a <;> cases b <;> simp_all [callCode]
  | call a=>cases b with
    | handoff b=>cases a <;> cases b <;> simp_all [callCode]
    | call b=>cases a <;> cases b <;> simp_all [callCode]
private theorem packCode_injective : Function.Injective packCode := by
  intro a b h;cases a <;> cases b <;> simp_all [packCode]

def readFront (S : Store) (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) : Store :=
  {S with
    raw := []
    context := Aword.reverse
    precision := (natBits k).reverse
    payload := u.reverse
    score := (RedundantGridTable.encode x).reverse
    pending := pending}
def madeOld (S : Store) (word : Bits) : Store:={S with payload:=[],score:=[],old:=word.reverse}

theorem front_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1)))
    (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial Aword k u x pending)
      ⟨some (.old default),default,state (readFront empty Aword k u x pending)⟩
      (PaidPellScanStateInput.budget Aword k u x pending) := by
  let S : Store:={empty with raw:=(input Aword k u x pending).reverse}
  have e:=lift M Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.old default) getFront putFront
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellScanStateInput.program (fun _=>rfl)
    (state S) (state (readFront empty Aword k u x pending))
    (PaidPellScanStateInput.initial Aword k u x pending).stk (PaidPellScanStateInput.finalState Aword k u x pending)
    default default _ (PaidPellScanStateInput.source_exec Aword k u x pending)
    (by intro j;cases j with
      | frame j=>cases j <;> simp [state,S,empty,PaidPellScanStateInput.initial,PaidPellScanStateInput.rawSlot,TM2.init]
      | record j=>cases j with
        | frame j=>cases j <;> simp [state,S,empty,PaidPellScanStateInput.initial,PaidPellScanStateInput.rawSlot,TM2.init]
        | _=>simp [state,S,empty,PaidPellScanStateInput.initial,PaidPellScanStateInput.rawSlot,TM2.init]
      | _=>simp [state,S,empty,PaidPellScanStateInput.initial,PaidPellScanStateInput.rawSlot,TM2.init])
    (by intro j;cases j with
      | frame j=>cases j <;> rfl
      | record j=>cases j with
        | frame j=>cases j <;> rfl
        | _=>rfl
      | _=>rfl)
    (by intro j hj;cases j with
      | front k=>exact (hj k rfl).elim
      | _=>rfl)
  have hi : (initial (q:=q) Aword k u x pending)=⟨some (.front default),default,state S⟩ := by
    unfold initial TM2.init
    congr 1
    funext j
    cases j with
    | front j=>cases j with
      | frame j=>cases j <;> simp [state,S,empty,rawSlot,PaidPellScanStateInput.rawSlot]
      | record j=>cases j with
        | frame j=>cases j <;> simp [state,S,empty,rawSlot,PaidPellScanStateInput.rawSlot]
        | _=>simp [state,S,empty,rawSlot,PaidPellScanStateInput.rawSlot]
      | _=>simp [state,S,empty,rawSlot,PaidPellScanStateInput.rawSlot]
    | token j=>cases j <;> simp [state,S,empty,rawSlot]
    | copy s j=>cases j <;> simp [state,S,empty,rawSlot]
    | old j=>cases j <;> simp [state,S,empty,rawSlot]
    | assemble j=>cases j <;> simp [state,S,empty,rawSlot]
    | pack j=>cases j <;> simp [state,S,empty,rawSlot]
    | _=>simp [state,S,empty,rawSlot]
  rw [hi]
  have hdefault : putFront (default : Local) default = default := rfl
  simpa only [hdefault] using e

theorem old_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store) (u score : Bits)
    (hu:S.payload=u.reverse) (hs:S.score=score.reverse) (he:S.old=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.old default),default,state S⟩
      ⟨some .inspect,default,state (madeOld S (framed u++score))⟩ (PaidFramedPairPack.budget u score) := by
  have e:=lift M oldCode oldCode_injective Label.old .inspect getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFramedPairPack.program (fun _=>rfl)
    (state S) (state (madeOld S (framed u++score)))
    (PaidFramedPairPack.initial u score).stk (PaidFramedPairPack.finalState u score)
    default default _ (PaidFramedPairPack.source_exec u score)
    (by intro j;cases j with
      | frame j=>cases j <;> rfl
      | _=>simp [oldCode,state,PaidFramedPairPack.initial,PaidFramedPairPack.state,hu,hs,he,
        PaidPellScanStateInput.incPayloadSlot,PaidPellScanStateInput.incScoreSlot])
    (by intro j;cases j with
      | frame j=>cases j <;> simp [oldCode,state,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot]
      | _=>simp [oldCode,state,madeOld,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot,
        PaidPellScanStateInput.incPayloadSlot,PaidPellScanStateInput.incScoreSlot])
    (by intro j hj;cases j with
      | front j=>cases j with
        | frame j=>cases j <;> rfl
        | record j=>cases j with
          | frame j=>cases j <;> first | exact (hj .left rfl).elim | rfl
          | score=>exact (hj .right rfl).elim
          | _=>rfl
        | _=>rfl
      | old j=>cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

theorem inspect_empty {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store) (hp:S.pending=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .inspect,default,state S⟩
      ⟨some (.reuse false 0),default,state S⟩ 20 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,getIO,putIO,hp]
    all_goals rfl
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,getIO,putIO,hp]

theorem inspect_cons {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store) (bit : Bool) (tail : Bits)
    (hp:S.pending=bit::tail) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .inspect,default,state S⟩
      ⟨some (.bridge 0),default,state S⟩ (20*(1+(bit::tail).length)^2) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,getIO,putIO,hp]
    all_goals rfl
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,getIO,putIO,hp]
    nlinarith only [Nat.zero_le tail.length,Nat.zero_le (tail.length^2)]

def reused (S : Store) (stage : Bool) (word : Bits) : Store :=
  if stage then {S with reuse:=[],result:=word.reverse} else {S with old:=[],reuse:=word.reverse}
theorem reuse_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store) (stage : Bool) (word : Bits)
    (hs : state S (reuseCode stage 0)=word) (he : state S (reuseCode stage 1)=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.reuse stage 0),default,state S⟩
      ⟨some (if stage then .pack default else .reuse true 0),default,state (reused S stage word)⟩
      (20*(1+word.length)^2) := by
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  have e:=lift M (reuseCode stage) (reuseCode_injective stage) (Label.reuse stage)
    (if stage then .pack default else .reuse true 0) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    (state S) (state (reused S stage word)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair word []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] word.reverse)
    0 default (20*(1+word.length)^2) ⟨word.length+1,hr,hc.le.trans (by nlinarith)⟩
    (by intro i;fin_cases i <;> simp [hs,he])
    (by intro i;cases stage <;> fin_cases i <;> rfl)
    (by intro j hj;cases stage <;> cases j with
      | old j=>cases j <;> first | exact (hj 0 rfl).elim | rfl
      | reuseF=>first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim
      | result=>first | exact (hj 1 rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

def bridged (S : Store) : Store:={S with pending:=[],tokenRaw:=S.pending.reverse}
theorem bridge_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store) (he:S.tokenRaw=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.bridge 0),default,state S⟩
      ⟨some (.token default),default,state (bridged S)⟩ (20*(1+S.pending.length)^2) := by
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run S.pending [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock S.pending [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  have e:=lift M bridgeCode bridgeCode_injective Label.bridge (.token default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    (state S) (state (bridged S)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair S.pending []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] S.pending.reverse)
    0 default (20*(1+S.pending.length)^2) ⟨S.pending.length+1,hr,hc.le.trans (by nlinarith)⟩
    (by intro i;fin_cases i <;> simp [state,bridgeCode,he,PaidPellScanStateInput.readerSlot,PaidPellTokenInput.rawSlot])
    (by intro i;fin_cases i <;> rfl)
    (by intro j hj;cases j with
      | front j=>cases j with
        | frame j=>cases j <;> rfl
        | record j=>cases j with
          | frame j=>cases j <;> first | exact (hj 0 rfl).elim | rfl
          | _=>rfl
        | _=>rfl
      | token j=>cases j <;> first | exact (hj 1 rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

def readToken (S : Store) (r s t : ℕ) (b : Bool) (tail : Bits) : Store :=
  {S with tokenRaw:=[],tokenReader:=tail,coordinates:=(PaidPellTokenInput.rstWord r s t).reverse,sign:=[b]}
theorem token_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store)
    (r s t : ℕ) (b : Bool) (tail : Bits)
    (hraw:S.tokenRaw=(PaidPellTokenInput.input r s t b tail).reverse)
    (he:S.tokenReader=[] ∧ S.coordinates=[] ∧ S.sign=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.token default),default,state S⟩
      ⟨some (.copy false default),default,state (readToken S r s t b tail)⟩ (PaidPellTokenInput.budget r s t b tail) := by
  have e:=lift M Slot.token (fun _ _ h=>Slot.token.inj h) Label.token (.copy false default) getToken putToken
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellTokenInput.program (fun _=>rfl)
    (state S) (state (readToken S r s t b tail))
    (PaidPellTokenInput.initial r s t b tail).stk (PaidPellTokenInput.finalState r s t b tail)
    default default _ (PaidPellTokenInput.source_exec r s t b tail)
    (by intro j;cases j <;> simp [state,PaidPellTokenInput.initial,TM2.init,PaidPellTokenInput.rawSlot,hraw,he])
    (by intro j;cases j <;> rfl)
    (by intro j hj;cases j with
      | token j=>exact (hj j rfl).elim
      | _=>rfl)
  have hdefault : putToken (default : Local) default = default := rfl
  simpa only [hdefault] using e

theorem copy_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store) (s : Bool) (word : Bits)
    (hs : (if s then S.precision else S.context)=word.reverse) (he:S.copied s=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.copy s default),default,state S⟩
      ⟨some (if s then .assemble default else .copy true default),default,
        state {S with copied:=Function.update S.copied s word.reverse}⟩ (PaidWordCopy.budget word) := by
  have e:=lift M (copyCode s) (copyCode_injective s) (Label.copy s)
    (if s then .assemble default else .copy true default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
    (state S) (state {S with copied:=Function.update S.copied s word.reverse})
    (PaidWordCopy.initial word).stk (PaidWordCopy.finalState word)
    default default _ (PaidWordCopy.source_exec word)
    (by intro j;cases s <;> cases j <;> simp_all [state,copyCode,PaidWordCopy.initial,PaidWordCopy.state,
      PaidPellScanStateInput.contextSlot,PaidPellScanStateInput.precisionSlot])
    (by intro j;cases s <;> cases j <;> simp_all [state,copyCode,PaidWordCopy.finalState,PaidWordCopy.state,
      PaidPellScanStateInput.contextSlot,PaidPellScanStateInput.precisionSlot])
    (by intro j hj;cases j with
      | copy t j=>cases s <;> cases t <;> cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

def assembled (S : Store) (word : Bits) : Store :=
  {S with copied:=fun _=>[],coordinates:=[],sign:=[],current:=word.reverse}
theorem assemble_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store)
    (target precision coordinates sign : Bits)
    (ht:S.copied false=target.reverse) (hp:S.copied true=precision.reverse)
    (hc:S.coordinates=coordinates.reverse) (hs:S.sign=sign.reverse) (he:S.current=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.assemble default),default,state S⟩
      ⟨some (.call default),default,state (assembled S (PaidIndexedScoreInputPack.outputWord target precision coordinates sign))⟩
      (PaidIndexedScoreInputPack.budget target precision coordinates sign) := by
  have e:=lift M assembleCode assembleCode_injective Label.assemble (.call default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
    (state S) (state (assembled S (PaidIndexedScoreInputPack.outputWord target precision coordinates sign)))
    (PaidIndexedScoreInputPack.initial target precision coordinates sign).stk
    (PaidIndexedScoreInputPack.finalState target precision coordinates sign)
    default default _ (PaidIndexedScoreInputPack.source_exec target precision coordinates sign)
    (by intro j;rw [PaidIndexedScoreInputPack.initial_state];cases j <;>
      simp [state,assembleCode,ht,hp,hc,hs,he,PaidPellTokenInput.rstSlot,PaidPellTokenInput.signSlot,PaidWordCopy.outputSlot])
    (by intro j;cases j <;> simp [state,assembleCode,assembled,PaidIndexedScoreInputPack.finalState,
      PaidIndexedScoreInputPack.outputSlot,PaidPellTokenInput.rstSlot,PaidPellTokenInput.signSlot,PaidWordCopy.outputSlot])
    (by intro j hj;cases j with
      | token j=>cases j <;> first | exact (hj .coordinates rfl).elim | exact (hj .sign rfl).elim | rfl
      | copy s j=>cases s <;> cases j <;> first | exact (hj .target rfl).elim | exact (hj .precision rfl).elim | rfl
      | assemble j=>cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

def called (S : Store) (out : Bits) : Store:={S with old:=[],current:=[],result:=out.reverse}
theorem call_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store)
    (left right out : Bits) (time space : ℕ)
    (hl:S.old=left.reverse) (hr:S.current=right.reverse) (he:S.result=[])
    (h:Runs M (left++right) out time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call default),default,state S⟩
      ⟨some (.pack default),default,state (called S out)⟩ (PaidBinaryMachineCall.budget left right time) := by
  have e:=lift M callCode callCode_injective Label.call (.pack default) getCall putCall
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program M) (fun _=>rfl)
    (state S) (state (called S out)) (PaidBinaryMachineCall.initial (q:=q) left right).stk
    (PaidBinaryMachineCall.finalState out) default default _ (PaidBinaryMachineCall.source_exec M left right out time space h)
    (by intro j;cases j with
      | handoff j=>cases j <;> simp [state,callCode,PaidBinaryMachineCall.initial,PaidBinaryMachineCall.state,
        hl,hr,PaidFramedPairPack.outputSlot,PaidIndexedScoreInputPack.outputSlot]
      | call j=>cases j <;> simp [state,callCode,PaidBinaryMachineCall.initial,PaidBinaryMachineCall.state,he])
    (by intro j;cases j with
      | handoff j=>cases j <;> simp [state,callCode,called,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state,
        PaidFramedPairPack.outputSlot,PaidIndexedScoreInputPack.outputSlot]
      | call j=>cases j <;> rfl)
    (by intro j hj;cases j with
      | old j=>cases j <;> first | exact (hj (.handoff .first) rfl).elim | rfl
      | assemble j=>cases j <;> first | exact (hj (.handoff .second) rfl).elim | rfl
      | result=>exact (hj (.call .output) rfl).elim
      | _=>rfl)
  have hdefault : putCall (default : Local) default = default := rfl
  simpa only [hdefault] using e

def packed (S : Store) (word : Bits) : Store :=
  {S with context:=[],precision:=[],result:=[],tokenReader:=[],output:=word.reverse}
theorem pack_call {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store)
    (context precision record pending : Bits)
    (hc:S.context=context.reverse) (hk:S.precision=precision.reverse)
    (hr:S.result=record.reverse) (hp:S.tokenReader=pending) (he:S.output=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.pack default),default,state S⟩
      ⟨some .done,default,state (packed S (PaidPellScanStatePack.outputWord context precision record pending))⟩
      (PaidPellScanStatePack.budget context precision record pending) := by
  have e:=lift M packCode packCode_injective Label.pack .done getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellScanStatePack.program (fun _=>rfl)
    (state S) (state (packed S (PaidPellScanStatePack.outputWord context precision record pending)))
    (PaidPellScanStatePack.initial context precision record pending).stk
    (PaidPellScanStatePack.finalState context precision record pending)
    default default _ (PaidPellScanStatePack.source_exec context precision record pending)
    (by intro j;rw [PaidPellScanStatePack.initial_state];cases j with
      | frame j=>cases j <;> simp [state,packCode]
      | _=>simp [state,packCode,hc,hk,hr,hp,he,PaidPellScanStateInput.contextSlot,
        PaidPellScanStateInput.precisionSlot,PaidPellTokenInput.readerSlot])
    (by intro j;cases j with
      | frame j=>cases j <;> simp [state,packCode,PaidPellScanStatePack.finalState,PaidPellScanStatePack.outputSlot]
      | _=>simp [state,packCode,packed,PaidPellScanStatePack.finalState,PaidPellScanStatePack.outputSlot,
        PaidPellScanStateInput.contextSlot,PaidPellScanStateInput.precisionSlot,PaidPellTokenInput.readerSlot])
    (by intro j hj;cases j with
      | front j=>cases j with
        | frame j=>cases j <;> first | exact (hj .context rfl).elim | rfl
        | precision=>exact (hj .precision rfl).elim
        | record j=>cases j with
          | frame j=>cases j <;> rfl
          | _=>rfl
        | _=>rfl
      | token j=>cases j <;> first | exact (hj .reader rfl).elim | rfl
      | result=>exact (hj .record rfl).elim
      | pack j=>cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

private theorem state_output (out : Bits) : state {empty with output:=out}=Function.update (fun _=>[]) outputSlot out := by
  funext j
  cases j with
  | front j=>cases j with
    | frame j=>cases j <;> simp [state,empty,outputSlot]
    | record j=>cases j with
      | frame j=>cases j <;> simp [state,empty,outputSlot]
      | _=>simp [state,empty,outputSlot]
    | _=>simp [state,empty,outputSlot]
  | token j=>cases j <;> simp [state,empty,outputSlot]
  | copy s j=>cases j <;> simp [state,empty,outputSlot]
  | old j=>cases j <;> simp [state,empty,outputSlot]
  | assemble j=>cases j <;> simp [state,empty,outputSlot]
  | pack j=>cases j <;> simp [state,outputSlot]
  | _=>simp [state,empty,outputSlot]

theorem source_exec_empty {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1)))
    (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial Aword k u x [])
      ⟨none,default,finalState (input Aword k u x [])⟩ (budgetEmpty Aword k u x) := by
  let old:=recordWord u x
  let S1:=readFront empty Aword k u x []
  let S2:=madeOld S1 old
  let S3:=reused S2 false old.reverse
  let S4:=reused S3 true old
  let word:=PaidPellScanStatePack.outputWord Aword (natBits k) old []
  let S5:=packed S4 word
  have e0:=front_call M Aword k u x []
  have e1:=old_call M S1 u (RedundantGridTable.encode x) rfl rfl rfl
  have e2:=inspect_empty M S2 rfl
  have e3:=reuse_call M S2 false old.reverse rfl rfl
  have e4:=reuse_call M S3 true old (by simp [S3,reused,state,reuseCode]) rfl
  have e5:=pack_call M S4 Aword (natBits k) old [] rfl rfl rfl rfl rfl
  have hclean : S5={empty with output:=word.reverse}:=by rfl
  have hword : word=input Aword k u x [] := by
    simp only [word,old,recordWord,PaidPellScanStatePack.outputWord,input,PaidPellScanStateInput.input,
      PaidScoredRecordInput.input,List.append_assoc]
  have hf : state S5=finalState (input Aword k u x []) := by
    rw [hclean,state_output,hword]
    rfl
  have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state S5⟩ ⟨none,default,state S5⟩ 1:=⟨1,rfl,le_rfl⟩
  have ee:=((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans ed)
  rw [hf] at ee
  apply ee.mono
  simp only [List.length_reverse]
  unfold budgetEmpty
  dsimp only [S2,madeOld,S1,readFront,empty,old]
  omega

private theorem inspect_nonempty {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : Store) (hp:S.pending≠[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .inspect,default,state S⟩
      ⟨some (.bridge 0),default,state S⟩ (20*(1+S.pending.length)^2) := by
  cases h:S.pending with
  | nil=>exact (hp h).elim
  | cons bit tail=>simpa only [h] using inspect_cons M S bit tail h

theorem source_exec_cons {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1)))
    (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (r s t : ℕ) (b : Bool) (tail out : Bits) (time space : ℕ)
    (h:Runs M (recordWord u x++currentInput Aword k r s t b) out time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial Aword k u x (PaidPellTokenInput.input r s t b tail))
      ⟨none,default,finalState (PaidPellScanStatePack.outputWord Aword (natBits k) out tail)⟩
      (budgetCons Aword k u x r s t b tail out time) := by
  let pending:=PaidPellTokenInput.input r s t b tail
  let old:=recordWord u x
  let current:=currentInput Aword k r s t b
  let S1:=readFront empty Aword k u x pending
  let S2:=madeOld S1 old
  let S3:=bridged S2
  let S4:=readToken S3 r s t b tail
  let S5 : Store:={S4 with copied:=Function.update S4.copied false Aword.reverse}
  let S6 : Store:={S5 with copied:=Function.update S5.copied true (natBits k).reverse}
  let S7:=assembled S6 current
  let S8:=called S7 out
  let word:=PaidPellScanStatePack.outputWord Aword (natBits k) out tail
  let S9:=packed S8 word
  have e0:=front_call M Aword k u x pending
  have e1:=old_call M S1 u (RedundantGridTable.encode x) rfl rfl rfl
  have hnonempty:S2.pending≠[]:=by
    have hp:0<pending.length:=by
      simp only [pending,PaidPellTokenInput.input,PaidPellTokenInput.rstWord,List.length_append,natBits_length]
      omega
    intro hn
    change pending=[] at hn
    rw [hn] at hp
    exact (Nat.lt_irrefl 0 hp)
  have e2:=inspect_nonempty M S2 hnonempty
  have e3:=bridge_call M S2 rfl
  have e4:=token_call M S3 r s t b tail rfl ⟨rfl,rfl,rfl⟩
  have e5:=copy_call M S4 false Aword rfl rfl
  have e6:=copy_call M S5 true (natBits k) rfl (by simp [S5,S4,readToken,S3,bridged,S2,madeOld,S1,readFront,empty])
  have e7:=assemble_call M S6 Aword (natBits k) (PaidPellTokenInput.rstWord r s t) [b]
    (by simp [S6,S5]) (by simp [S6]) rfl rfl rfl
  have e8:=call_call M S7 old current out time space rfl rfl rfl h
  have e9:=pack_call M S8 Aword (natBits k) out tail rfl rfl rfl rfl rfl
  have hclean:S9={empty with output:=word.reverse}:=by rfl
  have hf:state S9=finalState word:=by rw [hclean,state_output];rfl
  have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state S9⟩ ⟨none,default,state S9⟩ 1:=⟨1,rfl,le_rfl⟩
  have ee:=(((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans ed
  rw [hf] at ee
  apply ee.mono
  unfold budgetCons
  dsimp only [S2,madeOld,S1,readFront,empty,pending,old,current,word]
  omega

theorem output (word : Bits) : finalState word outputSlot=word.reverse := by simp [finalState]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanStep
