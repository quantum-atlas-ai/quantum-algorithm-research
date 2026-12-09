import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Pack actual scan-state banks, with the pending reader still forward.
Two real transfers prepend the incumbent record and precision. FrameCopy
measures the retained context and emits its header into that same reader;
the final transfer and drain leave only the complete reversed state word. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStatePack
inductive Slot where | context | precision | record | reader | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot) | output
 deriving DecidableEq,Fintype
inductive Label where
 | transfer (i : Fin 3) (l : Fin 1) | frame (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Label) | drain (l : Fin 1) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.transfer 0 0⟩
abbrev Local := Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev contextSlot : Slot := .context
abbrev precisionSlot : Slot := .precision
abbrev recordSlot : Slot := .record
abbrev readerSlot : Slot := .reader
abbrev outputSlot : Slot := .output
def sourceSlot : Fin 3→Slot | 0=>.record | 1=>.precision | _=>.reader
def destinationSlot (i : Fin 3) : Slot := if i=2 then .output else .reader
def code (i : Fin 3) : Fin 2→Slot | 0=>sourceSlot i | _=>destinationSlot i
def after : Fin 3→Label | 0=>.transfer 1 0 | 1=>.frame default | _=>.drain 0
def frameCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot→Slot | .source=>.context | .output=>.reader | k=>.frame k
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .transfer i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (code i) (Label.transfer i) (after i) id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .frame l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frameCode Label.frame (.transfer 2 0) id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program l)
 | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.context) Label.drain .done id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 context : Bits
 precision : Bits
 record : Bits
 reader : Bits
 output : Bits

def state (S : Store) : Slot→Bits
 | .context=>S.context | .precision=>S.precision | .record=>S.record
 | .reader=>S.reader | .output=>S.output | .frame _=>[]
def moved (i : Fin 3) (S : Store) : Store := match i with
 | 0=>{S with record:=[],reader:=S.record.reverse++S.reader}
 | 1=>{S with precision:=[],reader:=S.precision.reverse++S.reader}
 | _=>{S with reader:=[],output:=S.reader.reverse++S.output}
def outputWord (context precision record pending : Bits) := framed context++(precision++(record++pending))
def initial (context precision record pending : Bits) : Config :=
 ⟨some default,default,state ⟨context.reverse,precision.reverse,record.reverse,pending,[]⟩⟩
def finalState (context precision record pending : Bits) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (outputWord context precision record pending).reverse
def sizeBudget (C K R P : ℕ) := 100000*(1+C+K+R+P)^3
def budget (context precision record pending : Bits) := sizeBudget context.length precision.length record.length pending.length
private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Label) (ret : Label) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ Local)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret id (fun _ w => w) (P l))
    (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, default, a⟩ ⟨none, default, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), default, S⟩ ⟨some ret, default, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) P program hcode default ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, id_eq, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, id_eq, hi] using hC.trans_le hc

private theorem code_inj (i : Fin 3) : Function.Injective (code i) := by
 intro a b h;fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [code,sourceSlot,destinationSlot]
private theorem frameCode_inj : Function.Injective frameCode := by
 intro a b h;cases a <;> cases b <;> simp_all [frameCode]

theorem transfer_call (i : Fin 3) (S : Store) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer i 0),default,state S⟩
 ⟨some (after i),default,state (moved i S)⟩
 (20*(1+(state S (sourceSlot i)).length+(state S (destinationSlot i)).length)^2) := by
 let src:=state S (sourceSlot i)
 let dst:=state S (destinationSlot i)
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run src dst (default : Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock src dst (default : Symbol)
 refine lift (code i) (code_inj i) (Label.transfer i) (after i) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  _ _ _ _ _ _ ⟨src.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases i <;> fin_cases k <;> rfl
 · intro j hj;fin_cases i <;> cases j with
   | frame k=>cases k <;> rfl
   | _=>first | rfl | exact(hj 0 rfl).elim | exact(hj 1 rfl).elim

theorem frame_call (context tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.frame default),default,state ⟨context.reverse,[],[],tail,[]⟩⟩
 ⟨some (.transfer 2 0),default,state ⟨context.reverse,[],[],framed context++tail,[]⟩⟩
 (10000*(1+context.length+tail.length)^3) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.complete context tail default
 refine lift frameCode frameCode_inj Label.frame (.transfer 2 0) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program (fun _=>rfl)
  _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro j hj;cases j with
   | context=>exact(hj .source rfl).elim
   | reader=>exact(hj .output rfl).elim
   | frame k=>cases k <;> rfl
   | _=>rfl

theorem drain_call (context out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0),default,state ⟨context,[],[],[],out⟩⟩
 ⟨some .done,default,state ⟨[],[],[],[],out⟩⟩ (context.length^2+3*context.length+3) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run context (default : Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock context (default : Symbol)
 refine lift (fun _ : Fin 1=>.context) (fun _ _ _=>Subsingleton.elim _ _) Label.drain .done
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) _ _ _ _ _ _ ⟨context.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k;fin_cases k;rfl
 · intro k;fin_cases k;rfl
 · intro j hj;cases j with
   | context=>exact(hj 0 rfl).elim
   | frame k=>cases k <;> rfl
   | _=>rfl

theorem framed_length_bound (context : Bits) : (framed context).length≤3*context.length+1 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le context.length
 simp only [framed,List.length_append,natBits_length]
 omega

theorem source_exec (context precision record pending : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial context precision record pending)
 ⟨none,default,finalState context precision record pending⟩ (budget context precision record pending) := by
 let N:=context.length+precision.length+record.length+pending.length
 let B:=1+N
 let S0 : Store:=⟨context.reverse,precision.reverse,record.reverse,pending,[]⟩
 let S1:=moved 0 S0
 let S2:=moved 1 S1
 let tail:=precision++(record++pending)
 let S3 : Store:=⟨context.reverse,[],[],framed context++tail,[]⟩
 let S4:=moved 2 S3
 have h0 : 1+(state S0 (sourceSlot 0)).length+(state S0 (destinationSlot 0)).length≤B := by
  simp +zetaDelta [state,sourceSlot,destinationSlot]
  omega
 have h1 : 1+(state S1 (sourceSlot 1)).length+(state S1 (destinationSlot 1)).length≤B := by
  simp +zetaDelta [moved,state,sourceSlot,destinationSlot]
  omega
 have e0:=(transfer_call 0 S0).mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h0 2))
 have e1:=(transfer_call 1 S1).mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h1 2))
 have hS2 : moved 1 S1=Store.mk context.reverse [] [] tail [] := by
  simp +zetaDelta [moved]
 rw [hS2] at e1
 have e2:=frame_call context tail
 have e3:=transfer_call 2 S3
 simp only [moved,S3,List.append_nil] at e3
 have e4:=drain_call context.reverse (framed context++tail).reverse
 have hf : state ⟨[],[],[],[],(framed context++tail).reverse⟩=finalState context precision record pending := by
  funext j
  cases j with
  | frame k=>cases k <;> simp [state,finalState,outputSlot,outputWord]
  | _=>simp [state,finalState,outputSlot,outputWord,tail]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state ⟨[],[],[],[],(framed context++tail).reverse⟩⟩
  ⟨none,default,state ⟨[],[],[],[],(framed context++tail).reverse⟩⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans ed
 rw [hf] at ee
 apply ee.mono
 have hB : 1≤B := by dsimp [B];omega
 have h23 : B^2≤B^3 := Nat.pow_le_pow_right hB (by decide : 2≤3)
 have hB3 : 1≤B^3 := Nat.one_le_pow 3 _ hB
 have htail : 1+context.length+tail.length=B := by simp only [tail,List.length_append];dsimp [B,N];omega
 have hframe:=framed_length_bound context
 have hword : 1+(framed context++tail).length≤3*B := by
  simp only [tail,List.length_append]
  dsimp [B,N]
  omega
 have hword2:=Nat.pow_le_pow_left hword 2
 have hc : context.length≤B := by dsimp [B,N];omega
 have hc2:=Nat.pow_le_pow_left hc 2
 have hbudget : budget context precision record pending=100000*B^3 := by
  unfold budget sizeBudget
  rw [show 1+context.length+precision.length+record.length+pending.length=B by dsimp [B,N];omega]
 rw [hbudget]
 simp only [state,sourceSlot,show destinationSlot (2 : Fin 3)=.output from rfl,List.length_nil,Nat.add_zero,List.length_reverse]
 change 20*B^2+20*B^2+10000*(1+context.length+tail.length)^3+
  20*(1+(framed context++tail).length)^2+(context.length^2+3*context.length+3)+1≤100000*B^3
 rw [htail]
 nlinarith only [h23,hB3,hword2,hc,hc2,hB]

theorem output (context precision record pending : Bits) :
 finalState context precision record pending outputSlot=(outputWord context precision record pending).reverse := by
 simp [finalState]
theorem initial_state (context precision record pending : Bits) : (initial context precision record pending).stk=
 Function.update (Function.update (Function.update (Function.update (fun _=>[]) contextSlot context.reverse)
  precisionSlot precision.reverse) recordSlot record.reverse) readerSlot pending := by
 funext j
 cases j with
 | frame k=>cases k <;> simp [initial,state,contextSlot,precisionSlot,recordSlot,readerSlot]
 | _=>simp [initial,state,contextSlot,precisionSlot,recordSlot,readerSlot]
theorem output_length_bound (context precision record pending : Bits) :
 (outputWord context precision record pending).length≤3*context.length+1+precision.length+record.length+pending.length := by
 have h:=framed_length_bound context
 simp only [outputWord,List.length_append]
 omega
theorem budget_bound_lengths {context precision record pending : Bits} {C K R P : ℕ}
 (hc : context.length≤C) (hk : precision.length≤K) (hr : record.length≤R) (hp : pending.length≤P) :
 budget context precision record pending≤sizeBudget C K R P := by
 unfold budget sizeBudget
 gcongr
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStatePack
