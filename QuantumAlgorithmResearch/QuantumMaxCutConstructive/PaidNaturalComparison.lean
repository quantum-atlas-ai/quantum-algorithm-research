import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Natural comparison from two actual canonical natural fields. Two reads
produce little-endian value words; the consuming binary comparator reads those
physical words. A finite Tag match emits the result and the codec copy is drained. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalComparison

inductive Slot where | raw | reader | markers | payload | temporary | bank (side : Bool) | junk | output
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1) | read (side : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | compare (l : Fin 1) | drain (l : Fin 1) | emit
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Local × Symbol
instance : Inhabited Local := ⟨(default,(.eq,none,none),none)⟩
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getCompare (v : Local) := v.2.1
def putCompare (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def tagLe : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Tag→Bool | .gt=>false | _=>true
def startCode : Fin 2→Slot | 0=>.raw | _=>.reader
def readCode (side : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot→Slot
 | .reader=>.reader | .markers=>.markers | .payload=>.payload
 | .temporary=>.temporary | .value=>.bank side | .output=>.junk
def compareCode : Fin 2→Slot | 0=>.bank false | _=>.bank true
def afterRead : Bool→Label | false=>.read true (.read .unary) | true=>.compare 0
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read false (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read side l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode side) (Label.read side) (afterRead side) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .compare l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt compareCode Label.compare (.drain 0) getCompare putCompare (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.program l)
 | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.junk) Label.drain .emit getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .emit=>.push .output (fun v=>tagLe (getCompare v).1) (.load (fun _=>default) .halt)
def words (a b : Bits) : Bool→Bits | false=>a | true=>b
def state (raw reader junk out : Bits) (args : Bool→Bits) : Slot→Bits
 | .raw=>raw | .reader=>reader | .junk=>junk | .output=>out | .bank side=>args side | _=>[]
def input (a b : ℕ) : Bits := natBits a++natBits b
def initial (a b : ℕ) : Config := TM2.init rawSlot (input a b).reverse
def finalState (a b : ℕ) : Slot→Bits := Function.update (fun _=>[]) outputSlot [decide (a≤b)]
def budget (a b : ℕ) : ℕ := 10000*(1+(input a b).length)^2
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

theorem words_update_false (a b v : Bits) : Function.update (words a b) false v=words v b := by
 funext side;cases side <;> simp [words]
theorem words_update_true (a b v : Bits) : Function.update (words a b) true v=words a v := by
 funext side;cases side <;> simp [words]
theorem tag_spec (a b : ℕ) : tagLe (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.compareAux .eq a.bits b.bits)=decide (a≤b) := by
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.numeric_aux]
 simp only [binaryValue_bits]
 split_ifs <;> simp_all [tagLe]
 all_goals omega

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
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_injective (side : Bool) : Function.Injective (readCode side) := by
 intro a b h;cases a <;> cases b <;> simp_all [readCode]
private theorem compareCode_injective : Function.Injective compareCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [compareCode]

theorem start_call (bits : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
 ⟨some (.read false (.read .unary)),default,state [] bits [] [] (words [] [])⟩ (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse : Config)=
  ⟨some (.start 0),default,state bits.reverse [] [] [] (words [] [])⟩ := by
  change (⟨some (.start 0),default,Function.update (fun _=>[]) rawSlot bits.reverse⟩ : Config)=_
  congr 1;funext j;cases j with
  | bank side=>cases side <;> simp [state,words,rawSlot]
  | _=>simp [state,rawSlot]
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_injective Label.start (.read false (.read .unary)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases k <;> rfl
 · intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (side : Bool) (n : ℕ) (tail junk : Bits) (args : Bool→Bits) (v : Local) (W : ℕ)
 (he : args side=[]) (hl : (natBits n++tail).length+junk.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read side (.read .unary)),v,state [] (natBits n++tail) junk [] args⟩
  ⟨some (afterRead side),putRead v (readLast n),
   state [] tail ((natBits n).reverse++junk) [] (Function.update args side n.bits)⟩ (500*(1+W)^2) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail junk (getRead v)
 have hh : 1+(natBits n++tail).length+junk.length ≤1+W := by omega
 have hb:=Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hh 2)
 refine lift (readCode side) (readCode_injective side) (Label.read side) (afterRead side)
  getRead putRead (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
  v _ _ _ _ _ _ _ ⟨ticks,hr,hc.trans hb⟩ ?_ ?_ ?_
 · intro k;cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store,he]
 · intro k;cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store]
 · intro j hj;cases j with
   | reader=>exact (hj .reader rfl).elim
   | bank b=>
     have hbs : b≠side:=fun h=>hj .value (by subst b;rfl)
     simp [state,hbs]
   | junk=>exact (hj .output rfl).elim
   | _=>rfl

theorem compare_call (a b : ℕ) (junk : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.compare 0),v,state [] [] junk [] (words a.bits b.bits)⟩
  ⟨some (.drain 0),putCompare v (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.compareAux (getCompare v).1 a.bits b.bits,none,none),
   state [] [] junk [] (words [] [])⟩ (20*(1+a.bits.length+b.bits.length)^2) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.complete a.bits b.bits (getCompare v)
 exact lift compareCode compareCode_injective Label.compare (.drain 0) getCompare putCompare
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.program (fun _=>rfl)
  v _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j with
   | bank side=>cases side <;> first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim
   | _=>rfl)

theorem drain_call (junk : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0),v,state [] [] junk [] (words [] [])⟩
  ⟨some .emit,putIO v none,state [] [] [] [] (words [] [])⟩ (junk.length^2+3*junk.length+3) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run junk (getIO v)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock junk (getIO v)
 exact lift (fun _ : Fin 1=>.junk) (fun _ _ _=>Subsingleton.elim _ _) Label.drain .emit getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
  v _ _ _ _ _ _ _ ⟨junk.length+1,hr,hc.le⟩
  (by intro k;fin_cases k;rfl) (by intro k;fin_cases k;rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim)

theorem emit_call (a b : ℕ) (v : Local)
 (h : (getCompare v).1=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.compareAux .eq a.bits b.bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .emit,v,state [] [] [] [] (words [] [])⟩
  ⟨none,default,finalState a b⟩ 4 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,h,tag_spec,finalState,outputSlot]
   funext j;cases j with
   | bank side=>cases side <;> simp [state,words]
   | _=>simp [state]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,TM2.stepAux,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state]

theorem source_exec (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b) ⟨none,default,finalState a b⟩ (budget a b) := by
 let W:=(input a b).length
 let v1:=putRead default (readLast a)
 let v2:=putRead v1 (readLast b)
 let tag:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.compareAux .eq a.bits b.bits
 let v3:=putCompare v2 (tag,none,none)
 have e0:=start_call (input a b)
 have e1:=read_call false a (natBits b) [] (words [] []) default W rfl (by
  simp only [List.length_nil,Nat.add_zero];exact le_rfl)
 rw [words_update_false,List.append_nil] at e1
 have e2:=read_call true b [] (natBits a).reverse (words a.bits []) v1 W rfl (by
  simp only [List.length_append,List.length_nil,List.length_reverse]
  dsimp [W,input]
  simp only [List.length_append]
  omega)
 rw [words_update_true] at e2
 simp only [List.append_nil] at e2
 have hJ : (input a b).reverse=(natBits b).reverse++(natBits a).reverse := by rw [input,List.reverse_append]
 rw [←hJ] at e2
 have e3:=compare_call a b (input a b).reverse v2
 have e4:=drain_call (input a b).reverse v3
 have e5:=emit_call a b (putIO v3 none) rfl
 apply (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).mono
 have hbits : 1+a.bits.length+b.bits.length ≤1+W := by
  dsimp [W,input]
  simp only [List.length_append,natBits_length]
  omega
 have hcmp:=Nat.pow_le_pow_left hbits 2
 change 20*(1+W)^2+500*(1+W)^2+500*(1+W)^2+
  20*(1+a.bits.length+b.bits.length)^2+
  ((input a b).reverse.length^2+3*(input a b).reverse.length+3)+4 ≤10000*(1+W)^2
 simp only [List.length_reverse]
 change 20*(1+W)^2+500*(1+W)^2+500*(1+W)^2+
  20*(1+a.bits.length+b.bits.length)^2+(W^2+3*W+3)+4 ≤10000*(1+W)^2
 nlinarith only [hcmp,Nat.zero_le W,Nat.zero_le (W^2)]

theorem output (a b : ℕ) : finalState a b outputSlot=[decide (a≤b)] := by
 simp [finalState,outputSlot]

/-- One fixed raw machine compares the two original natural fields. -/
theorem raw_le :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ a b : ℕ, Runs M (natBits a++natBits b) [decide (a≤b)]
  (coef*(1+(natBits a++natBits b).length)^2) (coef*(1+(natBits a++natBits b).length)^2) := by
 obtain ⟨q,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨q,20000*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro a b
 obtain ⟨ticks,hr,hclock⟩:=source_exec a b
 have h:=hM (input a b) [decide (a≤b)] ticks default hr
 have hp : 1 ≤(1+(input a b).length)^2 := Nat.one_le_pow 2 _ (by omega)
 have hfee : (1+(input a b).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input a b).reverse)+
  (1+[decide (a≤b)].length)^2 ≤20000*(1+(input a b).length)^2 := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input a b).reverse)
   ≤10000*(1+(input a b).length)^2 at hclock
  simp only [List.length_singleton]
  omega
 have hm:=Nat.mul_le_mul_left C hfee
 have he : C*(20000*(1+(input a b).length)^2)=(20000*C)*(1+(input a b).length)^2 := by ring
 rw [he] at hm
 exact runs_mono h hm hm

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalComparison
