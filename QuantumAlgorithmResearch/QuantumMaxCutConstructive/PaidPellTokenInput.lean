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

/-! Read an original four-natural Pell enumeration token. The fourth field is
read in full, then its retained binary value is physically popped to produce
one runtime sign bit. Only the first three codecs, sign and exact tail survive. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenInput

set_option backward.isDefEq.respectTransparency false in
inductive Slot where
 | raw | reader | markers | payload | value | temporary | rst | signCodec | sign
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1)
 | read (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (i : Fin 3) (l : Fin 1) | reset (i : Fin 3)
 | readSign (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | takeSign | drainSign (l : Fin 1) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev readerSlot : Slot := .reader
abbrev rstSlot : Slot := .rst
abbrev outputSlot : Slot := rstSlot
abbrev signSlot : Slot := .sign
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def startCode : Fin 2→Slot | 0=>.raw | _=>.reader
def readCode (last : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot→Slot
 | .reader=>.reader | .markers=>.markers | .payload=>.payload | .value=>.value
 | .temporary=>.temporary | .output=>if last then .signCodec else .rst
def afterField (i : Fin 3) : Label :=
 if h:i.val+1<3 then .read ⟨i.val+1,h⟩ (.read .unary) else .readSign (.read .unary)
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary))
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode false) (Label.read i) (.drain i 0)
    getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.value) (Label.drain i) (.reset i)
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .reset i=>.load (fun _=>default) (.goto (fun _=>afterField i))
 | .readSign l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode true) Label.readSign .takeSign
    getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .takeSign=>.pop .value putIO (.push .sign (fun v=>(getIO v).getD false)
    (.load (fun _=>default) (.goto (fun _=>.drainSign 0))))
 | .drainSign l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.signCodec) Label.drainSign .done
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done=>.load (fun _=>default) .halt
def state (raw reader value rst signCodec sign : Bits) : Slot→Bits
 | .raw=>raw | .reader=>reader | .value=>value | .rst=>rst
 | .signCodec=>signCodec | .sign=>sign | _=>[]
def signNatural (b : Bool) : ℕ := if b then 1 else 0
def rstWord (r s t : ℕ) : Bits := natBits r++natBits s++natBits t
def input (r s t : ℕ) (b : Bool) (tail : Bits) : Bits :=
 rstWord r s t++natBits (signNatural b)++tail
def initial (r s t : ℕ) (b : Bool) (tail : Bits) : Config :=
 TM2.init rawSlot (input r s t b tail).reverse
def finalState (r s t : ℕ) (b : Bool) (tail : Bits) : Slot→Bits :=
 state [] tail [] (rstWord r s t).reverse [] [b]
def budgetCoefficient : ℕ := 50000
def budget (r s t : ℕ) (b : Bool) (tail : Bits) : ℕ :=
 budgetCoefficient*(1+(input r s t b tail).length)^2
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj
   rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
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
private theorem readCode_injective (b : Bool) : Function.Injective (readCode b) := by
 intro a c h;cases a <;> cases c <;> cases b <;> simp_all [readCode]

theorem start_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
  ⟨some (.read 0 (.read .unary)),default,state [] bits [] [] [] []⟩
  (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse : Config)=
  ⟨some (.start 0),default,state bits.reverse [] [] [] [] []⟩ := by
  change (⟨some (.start 0),default,Function.update (fun _=>[]) rawSlot bits.reverse⟩ : Config)=_
  congr 1;funext k;cases k <;> simp [state,rawSlot]
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_injective Label.start (.read 0 (.read .unary)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases k <;> rfl
 · intro k hk;cases k <;> first | rfl | exact (hk 0 rfl).elim | exact (hk 1 rfl).elim

theorem field_call (i : Fin 3) (n : ℕ) (tail rst : Bits) (W : ℕ)
 (hl : (natBits n++tail).length+rst.length ≤ W) (hn : n.bits.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.read i (.read .unary)),default,state [] (natBits n++tail) [] rst [] []⟩
  ⟨some (afterField i),default,state [] tail [] ((natBits n).reverse++rst) [] []⟩
  (600*(1+W)^2) := by
 let rst':=(natBits n).reverse++rst
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail rst (getRead default)
 have e0:=lift (readCode false) (readCode_injective false) (Label.read i) (.drain i 0)
  getRead putRead (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
  default (state [] (natBits n++tail) [] rst [] []) (state [] tail n.bits rst' [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
  (by intro k;cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store,rst'])
  (by intro k hk;cases k with
   | reader=>exact (hk .reader rfl).elim
   | value=>exact (hk .value rfl).elim
   | rst=>exact (hk .output rfl).elim
   | _=>rfl)
 have ed:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO (putRead default (readLast n)))
 have ec:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO (putRead default (readLast n)))
 have e1:=lift (fun _ : Fin 1=>.value) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain i) (.reset i) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) (putRead default (readLast n))
  (state [] tail n.bits rst' [] []) (state [] tail [] rst' [] [])
  _ _ _ _ _ ⟨n.bits.length+1,ed,ec.le⟩
  (by intro k;fin_cases k;rfl) (by intro k;fin_cases k;rfl)
  (by intro k hk;cases k <;> first | rfl | exact (hk 0 rfl).elim)
 have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.reset i),putRead default (readLast n),state [] tail [] rst' [] []⟩
  ⟨some (afterField i),default,state [] tail [] rst' [] []⟩ 1 := ⟨1,rfl,le_rfl⟩
 apply ((e0.trans e1).trans er).mono
 have h2:=Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have hn2:=Nat.pow_le_pow_left hn 2
 change 500*(1+(natBits n++tail).length+rst.length)^2+
  (n.bits.length^2+3*n.bits.length+3)+1 ≤ _
 nlinarith only [h2,hn,hn2,Nat.zero_le W]

theorem takeSign_call (b : Bool) (tail rst : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some .takeSign,putRead default (readLast (signNatural b)),
   state [] tail (signNatural b).bits rst (natBits (signNatural b)).reverse []⟩
  ⟨some (.drainSign 0),default,
   state [] tail [] rst (natBits (signNatural b)).reverse [b]⟩ 10 := by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,
     signNatural,getIO,putIO]
   all_goals funext k;cases k <;> rfl
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,TM2.stepAux,program,
     Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,signNatural,getIO,putIO]

theorem sign_call (b : Bool) (tail rst : Bits) (W : ℕ)
 (hl : (natBits (signNatural b)++tail).length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.readSign (.read .unary)),default,state [] (natBits (signNatural b)++tail) [] rst [] []⟩
  ⟨none,default,state [] tail [] rst [] [b]⟩ (600*(1+W)^2) := by
 let n:=signNatural b
 change (natBits n++tail).length ≤ W at hl
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (getRead default)
 have e0:=lift (readCode true) (readCode_injective true) Label.readSign .takeSign
  getRead putRead (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
  default (state [] (natBits n++tail) [] rst [] [])
  (state [] tail n.bits rst (natBits n).reverse []) _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
  (by intro k;cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
  (by intro k hk;cases k with
   | reader=>exact (hk .reader rfl).elim
   | value=>exact (hk .value rfl).elim
   | signCodec=>exact (hk .output rfl).elim
   | _=>rfl)
 have e1:=takeSign_call b tail rst
 have ed:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (natBits n).reverse (getIO default)
 have ec:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (natBits n).reverse (getIO default)
 have e2:=lift (fun _ : Fin 1=>.signCodec) (fun _ _ _=>Subsingleton.elim _ _)
  Label.drainSign .done getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) default
  (state [] tail [] rst (natBits n).reverse [b]) (state [] tail [] rst [] [b])
  _ _ _ _ _ ⟨(natBits n).reverse.length+1,ed,ec.le⟩
  (by intro k;fin_cases k;rfl) (by intro k;fin_cases k;rfl)
  (by intro k hk;cases k <;> first | rfl | exact (hk 0 rfl).elim)
 have edone : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state [] tail [] rst [] [b]⟩
  ⟨none,default,state [] tail [] rst [] [b]⟩ 1 := ⟨1,rfl,le_rfl⟩
 apply (((e0.trans e1).trans e2).trans edone).mono
 have hread:=Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have hlen : (natBits n).reverse.length ≤ W := by
  simp only [List.length_reverse]
  simp only [List.length_append] at hl
  omega
 have hlen2:=Nat.pow_le_pow_left hlen 2
 have hpos : 1 ≤ (1+W)^2 := Nat.one_le_pow 2 _ (by omega)
 change 500*(1+(natBits n++tail).length+[].length)^2+10+
  ((natBits n).reverse.length^2+3*(natBits n).reverse.length+3)+1 ≤ _
 simp only [List.length_nil,Nat.add_zero]
 nlinarith only [hread,hlen,hlen2,hpos]

theorem source_exec (r s t : ℕ) (b : Bool) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial r s t b tail)
  ⟨none,default,finalState r s t b tail⟩ (budget r s t b tail) := by
 let W:=(input r s t b tail).length
 let T3:=natBits (signNatural b)++tail
 let T2:=natBits t++T3
 let T1:=natBits s++T2
 let R1:=(natBits r).reverse
 let R2:=(natBits s).reverse++R1
 let R3:=(natBits t).reverse++R2
 have hlen : W=(natBits r).length+(natBits s).length+(natBits t).length+
  (natBits (signNatural b)).length+tail.length := by
  simp only [W,input,rstWord,List.length_append]
 have hbitsr : r.bits.length ≤ W := by rw [natBits_length] at hlen;omega
 have hbitss : s.bits.length ≤ W := by rw [natBits_length (n:=s)] at hlen;omega
 have hbitst : t.bits.length ≤ W := by rw [natBits_length (n:=t)] at hlen;omega
 have e0:=start_call (input r s t b tail)
 have e1:=field_call 0 r T1 [] W
  (by simp only [T1,T2,T3,List.length_append,List.length_nil];omega) hbitsr
 have e2:=field_call 1 s T2 R1 W
  (by simp only [T2,T3,R1,List.length_append,List.length_reverse];omega) hbitss
 have e3:=field_call 2 t T3 R2 W
  (by simp only [T3,R2,R1,List.length_append,List.length_reverse];omega) hbitst
 have e4:=sign_call b tail R3 W
  (by simp only [List.length_append];omega)
 simp only [List.append_nil] at e1
 have hh : input r s t b tail=natBits r++T1 := by
  simp only [input,rstWord,T1,T2,T3,List.append_assoc]
 have hrst : R3=(rstWord r s t).reverse := by simp only [R3,R2,R1,rstWord,List.reverse_append]
 rw [hh] at e0
 have ee:=(((e0.trans e1).trans e2).trans e3).trans e4
 rw [←hh] at ee
 rw [hrst] at ee
 apply ee.mono
 change 20*(1+W)^2+600*(1+W)^2+600*(1+W)^2+600*(1+W)^2+600*(1+W)^2 ≤
  50000*(1+W)^2
 omega

theorem initial_state (r s t : ℕ) (b : Bool) (tail : Bits) :
 (initial r s t b tail).stk=Function.update (fun _=>[]) rawSlot (input r s t b tail).reverse := rfl
theorem rst_output (r s t : ℕ) (b : Bool) (tail : Bits) :
 finalState r s t b tail rstSlot=(rstWord r s t).reverse := rfl
theorem sign_output (r s t : ℕ) (b : Bool) (tail : Bits) :
 finalState r s t b tail signSlot=[b] := rfl
theorem tail_output (r s t : ℕ) (b : Bool) (tail : Bits) :
 finalState r s t b tail readerSlot=tail := rfl
theorem outside (r s t : ℕ) (b : Bool) (tail : Bits) (k : Slot)
 (hr:k≠rstSlot) (hs:k≠signSlot) (ht:k≠readerSlot) : finalState r s t b tail k=[] := by
 cases k with
 | rst=>exact (hr rfl).elim
 | sign=>exact (hs rfl).elim
 | reader=>exact (ht rfl).elim
 | _=>rfl
theorem budget_bound (r s t : ℕ) (b : Bool) (tail : Bits) :
 budget r s t b tail ≤50000*(1+(input r s t b tail).length)^2 := le_rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenInput
