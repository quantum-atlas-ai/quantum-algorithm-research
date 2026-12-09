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

/-! Real length framing and concatenation of two actual reversed words.
The right word is transferred forward before FrameCopy measures the original
left word and emits its header. The retained left source is physically drained.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
inductive Slot where | left | right | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot) | output
 deriving DecidableEq,Fintype
inductive Label where
 | prepare (l : Fin 1) | frame (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Label) | transfer (l : Fin 1) | drain (l : Fin 1) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.prepare 0⟩
abbrev Local := Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev leftSlot : Slot := .left
abbrev rightSlot : Slot := .right
abbrev outputSlot : Slot := .output
def prepareCode : Fin 2→Slot | 0=>.right | _=>.frame .output
def frameCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot→Slot | .source=>.left | k=>.frame k
def transferCode : Fin 2→Slot | 0=>.frame .output | _=>.output
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .prepare l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt prepareCode Label.prepare (.frame default) id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .frame l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frameCode Label.frame (.transfer 0) id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.drain 0) id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.left) Label.drain .done id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done=>.load (fun _=>default) .halt

def state (left right forward output : Bits) : Slot→Bits
 | .left=>left | .right=>right | .frame .output=>forward | .output=>output | _=>[]
def initial (left right : Bits) : Config := ⟨some default,default,state left.reverse right.reverse [] []⟩
def finalState (left right : Bits) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (framed left++right).reverse
def budget (left right : Bits) := 100000*(1+left.length+right.length)^3
def sizeBudget (L R : ℕ) := 100000*(1+L+R)^3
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

private theorem prepareCode_inj : Function.Injective prepareCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [prepareCode]
private theorem transferCode_inj : Function.Injective transferCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem frameCode_inj : Function.Injective frameCode := by
 intro a b h; cases a <;> cases b <;> simp_all [frameCode]

theorem prepare_call (left right : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial left right)
 ⟨some (.frame default),default,state left.reverse [] right []⟩ (20*(1+right.length)^2) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run right.reverse [] (default : Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock right.reverse [] (default : Symbol)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift prepareCode prepareCode_inj Label.prepare (.frame default) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  (state left.reverse right.reverse [] []) (state left.reverse [] right []) _ _ _ _
  ⟨right.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro k hk; cases k with
   | right=>exact (hk 0 rfl).elim
   | frame k=>cases k <;> first | rfl | exact (hk 1 rfl).elim
   | _=>rfl

theorem frame_call (left right : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.frame default),default,state left.reverse [] right []⟩
 ⟨some (.transfer 0),default,state left.reverse [] (framed left++right) []⟩
 (10000*(1+left.length+right.length)^3) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.complete left right default
 refine lift frameCode frameCode_inj Label.frame (.transfer 0) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program (fun _=>rfl)
  _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
 · intro k; cases k <;> rfl
 · intro k; cases k <;> rfl
 · intro k hk; cases k with
   | left=>exact (hk .source rfl).elim
   | frame k=>cases k <;> first | rfl | exact (hk Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot.output rfl).elim
   | _=>rfl

theorem transfer_call (left word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),default,state left [] word []⟩
 ⟨some (.drain 0),default,state left [] [] word.reverse⟩ (20*(1+word.length)^2) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] (default : Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] (default : Symbol)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift transferCode transferCode_inj Label.transfer (.drain 0) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  _ _ _ _ _ _ ⟨word.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro k hk; cases k with
   | frame k=>cases k <;> first | rfl | exact (hk 0 rfl).elim
   | output=>exact (hk 1 rfl).elim
   | _=>rfl

theorem drain_call (left out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0),default,state left [] [] out⟩
 ⟨some .done,default,state [] [] [] out⟩ (left.length^2+3*left.length+3) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run left (default : Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock left (default : Symbol)
 refine lift (fun _ : Fin 1=>.left) (fun _ _ _=>Subsingleton.elim _ _) Label.drain .done
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) _ _ _ _ _ _ ⟨left.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k; fin_cases k; rfl
 · intro k; fin_cases k; rfl
 · intro k hk; cases k with
   | left=>exact (hk 0 rfl).elim
   | frame k=>cases k <;> rfl
   | _=>rfl

theorem framed_length_bound (left : Bits) : (framed left).length≤3*left.length+1 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le left.length
 simp only [framed,List.length_append,natBits_length]
 omega

theorem source_exec (left right : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial left right)
 ⟨none,default,finalState left right⟩ (budget left right) := by
 have e0:=prepare_call left right
 have e1:=frame_call left right
 have e2:=transfer_call left.reverse (framed left++right)
 have e3:=drain_call left.reverse (framed left++right).reverse
 have hf : state [] [] [] (framed left++right).reverse=finalState left right := by
  funext j
  cases j with
  | frame k=>cases k <;> simp [state,finalState,outputSlot]
  | _=>simp [state,finalState,outputSlot]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state [] [] [] (framed left++right).reverse⟩
  ⟨none,default,state [] [] [] (framed left++right).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=(((e0.trans e1).trans e2).trans e3).trans ed
 rw [hf] at ee
 apply ee.mono
 let B:=1+left.length+right.length
 have hB : 1≤B := by dsimp [B]; omega
 have h23 : B^2≤B^3 := Nat.pow_le_pow_right hB (by decide : 2≤3)
 have h1 : 1≤B^3 := Nat.one_le_pow 3 _ hB
 have hr := Nat.pow_le_pow_left (show 1+right.length≤B by dsimp [B]; omega) 2
 have hf := framed_length_bound left
 have hframe : 1+(framed left++right).length≤3*B := by simp only [List.length_append]; dsimp [B]; omega
 have hframe2 := Nat.pow_le_pow_left hframe 2
 have hl : left.length≤B := by dsimp [B]; omega
 have hl2 := Nat.pow_le_pow_left hl 2
 simp only [List.length_reverse]
 change 20*(1+right.length)^2+10000*B^3+20*(1+(framed left++right).length)^2+
  (left.length^2+3*left.length+3)+1≤100000*B^3
 nlinarith only [hr,hframe2,hl,hl2,h23,h1,hB]

theorem output (left right : Bits) : finalState left right outputSlot=(framed left++right).reverse := by
 simp [finalState]
theorem initial_state (left right : Bits) : (initial left right).stk=
 Function.update (Function.update (fun _=>[]) leftSlot left.reverse) rightSlot right.reverse := by
 funext j
 cases j with
 | frame k=>cases k <;> simp [initial,state,leftSlot,rightSlot]
 | _=>simp [initial,state,leftSlot,rightSlot]
theorem budget_bound_lengths {left right : Bits} {L R : ℕ}
 (hl : left.length≤L) (hr : right.length≤R) : budget left right≤sizeBudget L R := by
 unfold budget sizeBudget
 gcongr
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
