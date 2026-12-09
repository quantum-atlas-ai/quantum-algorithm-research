import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Read the original precision field, compute evenness from its physical
least significant bit, and retain the entire original arbitrary suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
set_option backward.isDefEq.respectTransparency false in
inductive Slot where
 | raw | reader | markers | payload | value | temporary | precision | parity | tail
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1) | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | pop | drain (l : Fin 1)
 | transfer (l : Fin 1) | emit
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Bool
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev precisionSlot : Slot := .precision
abbrev paritySlot : Slot := .parity
abbrev tailSlot : Slot := .tail
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getIO (v : Local) := v.1.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := ((v.1.1,w),v.2)
def startCode : Fin 2→Slot | 0=>.raw | _=>.reader
def transferCode : Fin 2→Slot | 0=>.reader | _=>.tail
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot→Slot
 | .reader=>.reader | .markers=>.markers | .payload=>.payload
 | .value=>.value | .temporary=>.temporary | .output=>.precision
def popped (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,!(w.getD false))
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read .pop getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .pop=>.pop .value popped (.goto (fun _=>.drain 0))
 | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>Slot.value) Label.drain (.transfer 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .emit getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .emit=>.push .parity (fun v=>v.2) (.load (fun _=>default) .halt)
def state (raw reader value precision parity tail : Bits) : Slot→Bits
 | .raw=>raw | .reader=>reader | .value=>value | .precision=>precision | .parity=>parity | .tail=>tail | _=>[]
def input (k : ℕ) (tail : Bits) := natBits k++tail
def initial (k : ℕ) (tail : Bits) : Config := TM2.init rawSlot (input k tail).reverse
def finalState (k : ℕ) (tail : Bits) : Slot→Bits := state [] [] [] (natBits k).reverse [decide (Even k)] tail.reverse
def readLast (k : ℕ) : Local := (((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField k.bits none),none),false)
def drainFee (bits : Bits) := bits.length^2+3*bits.length+3
def budget (k : ℕ) (tail : Bits) := 520*(1+(input k tail).length)^2+drainFee k.bits.tail+20*(1+k.bits.length)^2+20*(1+tail.length)^2+20

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj; rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

private theorem start_call (n : ℕ) (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial n tail)
      ⟨some (.read (.read .unary)),default,state [] (input n tail) [] [] [] []⟩
      (20*(1+(input n tail).length)^2) := by
  have hi : initial n tail=⟨some (.start 0),default,state (input n tail).reverse [] [] [] [] []⟩ := by
    unfold initial TM2.init
    congr 1
    funext j;cases j <;> simp [state,rawSlot]
  rw [hi]
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (input n tail).reverse [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (input n tail).reverse [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
  refine lift startCode (by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [startCode])
    Label.start (.read (.read .unary)) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl) default _ _ _ _ _ _ _
    ⟨(input n tail).length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro j;fin_cases j <;> rfl
  · intro j;fin_cases j <;> rfl
  · intro j hj;cases j <;> first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | rfl
private theorem read_call (n : ℕ) (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read (.read .unary)),default,state [] (input n tail) [] [] [] []⟩
      ⟨some .pop,readLast n,state [] tail n.bits (natBits n).reverse [] []⟩
      (500*(1+(input n tail).length)^2) := by
  obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  refine lift readCode (by intro a b h;cases a <;> cases b <;> simp_all [readCode])
    Label.read .pop getRead putRead (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl) default _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
  · intro j;cases j <;> rfl
  · intro j;cases j <;> rfl
  · intro j hj;cases j <;> first
    | exact (hj .reader rfl).elim
    | exact (hj .value rfl).elim
    | exact (hj .output rfl).elim
    | rfl

/-- Empty binary words represent zero, whose missing first bit is false. -/
theorem parity_spec (k : ℕ) : (!(k.bits.head?.getD false)) = decide (Even k) := by
 have hh:k.bits.head?.getD false=k.bodd := by
  rw [Nat.bodd_eq_bits_head]
  cases k.bits <;> rfl
 rw [hh]
 have hm:=Nat.mod_two_of_bodd k
 have he:Even k ↔ k.bodd=false := by
  rw [Nat.even_iff,hm]
  cases k.bodd <;> simp
 simp only [he]
 cases k.bodd <;> rfl

private theorem pop_call (k : ℕ) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .pop,readLast k,state [] tail k.bits (natBits k).reverse [] []⟩
  ⟨some (.drain 0),((readLast k).1,decide (Even k)),
   state [] tail k.bits.tail (natBits k).reverse [] []⟩ (20*(1+k.bits.length)^2) := by
 have hp:=parity_spec k
 refine ⟨1,?_,?_⟩
 · cases hb:k.bits with
   | nil=>
     have he:Even k:=by simpa [hb] using hp
     simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,popped,readLast,hb,he]
   | cons bit rest=>
     have he:(!bit)=decide (Even k):=by simpa only [hb,List.head?_cons,Option.getD_some] using hp
     simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,popped,readLast,hb,← he]
     funext j;cases j <;> simp [state]

 · cases hb:k.bits <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state]; nlinarith

private theorem drain_call (reader value precision : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0),v,state [] reader value precision [] []⟩
  ⟨some (.transfer 0),putIO v none,state [] reader [] precision [] []⟩ (drainFee value) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run value (getIO v)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock value (getIO v)
 refine lift (fun _ : Fin 1=>Slot.value) (fun _ _ _=>Subsingleton.elim _ _)
  Label.drain (.transfer 0) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) v _ _ _ _ _ _ _ ⟨value.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro j;fin_cases j;rfl
 · intro j;fin_cases j;rfl
 · intro j hj;cases j <;> first | exact (hj 0 rfl).elim | rfl

private theorem transfer_call (tail precision : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),v,state [] tail [] precision [] []⟩
  ⟨some .emit,putIO v none,state [] [] [] precision [] tail.reverse⟩
  (20*(1+tail.length)^2) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run tail [] (getIO v)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock tail [] (getIO v)
 simp only [List.length_nil,Nat.add_zero,List.append_nil] at hr hc
 refine lift transferCode (by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [transferCode])
  Label.transfer .emit getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl) v _ _ _ _ _ _ _
  ⟨tail.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro j;fin_cases j <;> rfl
 · intro j;fin_cases j <;> rfl
 · intro j hj;cases j <;> first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | rfl

private theorem emit_call (precision tail : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .emit,v,state [] [] [] precision [] tail⟩
  ⟨none,default,state [] [] [] precision [v.2] tail⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state]
   funext j;cases j <;> simp [state]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state]

theorem source_exec (k : ℕ) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial k tail) ⟨none,default,finalState k tail⟩ (budget k tail) := by
 have e0:=start_call k tail
 have e1:=read_call k tail
 have e2:=pop_call k tail
 have e3:=drain_call tail k.bits.tail (natBits k).reverse ((readLast k).1,decide (Even k))
 have e4:=transfer_call tail (natBits k).reverse (putIO ((readLast k).1,decide (Even k)) none)
 have e5:=emit_call (natBits k).reverse tail.reverse
  (putIO (putIO ((readLast k).1,decide (Even k)) none) none)
 have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans e5
 apply ee.mono
 unfold budget
 omega

theorem precision_output (k : ℕ) (tail : Bits) : finalState k tail precisionSlot=(natBits k).reverse:=rfl
theorem parity_output (k : ℕ) (tail : Bits) : finalState k tail paritySlot=[decide (Even k)]:=rfl
theorem tail_output (k : ℕ) (tail : Bits) : finalState k tail tailSlot=tail.reverse:=rfl
theorem outside (k : ℕ) (tail : Bits) (j : Slot)
 (hp:j≠precisionSlot) (he:j≠paritySlot) (ht:j≠tailSlot) : finalState k tail j=[] := by
 cases j <;> simp_all [finalState,state,precisionSlot,paritySlot,tailSlot]
theorem budget_bound (k : ℕ) (tail : Bits) : budget k tail≤1000*(1+(input k tail).length)^2 := by
 let N:=(input k tail).length
 have hn:k.bits.tail.length≤N:=by
  have hh:k.bits.tail.length≤k.bits.length:=by simp only [List.length_tail];omega
  simp only [N,input,List.length_append,natBits_length]
  omega
 have hk:k.bits.length≤N:=by simp only [N,input,List.length_append,natBits_length];omega
 have hk2:=Nat.pow_le_pow_left hk 2
 have ht:tail.length≤N:=by simp only [N,input,List.length_append];omega
 have hn2:=Nat.pow_le_pow_left hn 2
 have ht2:=Nat.pow_le_pow_left ht 2
 unfold budget drainFee
 change 520*(1+N)^2+(k.bits.tail.length^2+3*k.bits.tail.length+3)+20*(1+k.bits.length)^2+20*(1+tail.length)^2+20≤1000*(1+N)^2
 nlinarith only [hn,ht,hk,hn2,ht2,hk2,Nat.zero_le N]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
