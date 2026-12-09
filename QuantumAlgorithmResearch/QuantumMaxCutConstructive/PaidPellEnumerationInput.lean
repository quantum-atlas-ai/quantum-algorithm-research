import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIndexEnumeration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Build the exact fixed Pell emitter input from its sole canonical natural
field. The binary value is parsed, physically framed, and retained scratch is
drained. Only the fixed Plan and fixed natural constants enter the program. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellEnumerationInput
inductive Slot where | raw | read (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot) | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot) | output
 deriving DecidableEq,Fintype
inductive Label where
 | transfer (stage : Fin 3) (l : Fin 1) | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (source : Bool) (l : Fin 1) | reset | seed | frame (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Label) | prefix | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.transfer 0 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def prefixWord : Bits := planBits PaidPellIndexEnumeration.plan ++ natBits 1
def transferCode (stage : Fin 3) : Fin 2→Slot
 | 0=>if stage=0 then .raw else if stage=1 then .read .value else .frame .output
 | _=>if stage=0 then .read .reader else if stage=1 then .frame .source else .output
def afterTransfer (stage : Fin 3) : Label :=
 if stage=0 then .read (.read .unary) else if stage=1 then .seed else .done
def drainCode (source : Bool) (_ : Fin 1) : Slot := if source then .frame .source else .read .output
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .transfer s l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode s) (Label.transfer s) (afterTransfer s)
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.read Label.read (.drain false 0) id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain s l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode s) (Label.drain s) (if s then .prefix else .reset)
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .reset=>.load (fun _=>default) (.goto (fun _=>.transfer 1 0))
 | .seed=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.frame .output) (natBits 0).reverse (.goto (fun _=>.frame default))
 | .frame l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.frame Label.frame (.drain true 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program l)
 | .prefix=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.frame .output) prefixWord.reverse (.goto (fun _=>.transfer 2 0))
 | .done=>.load (fun _=>default) .halt

def state (raw reader value codec source forward output : Bits) : Slot→Bits
 | .raw=>raw | .read .reader=>reader | .read .value=>value | .read .output=>codec
 | .frame .source=>source | .frame .output=>forward | .output=>output | _=>[]
def input (q : ℕ) : Bits := natBits q
def output (q : ℕ) : Bits := PaidPellIndexEnumeration.input q
def initial (q : ℕ) : Config := TM2.init rawSlot (input q).reverse
def finalState (q : ℕ) : Slot→Bits := Function.update (fun _=>[]) outputSlot (output q).reverse
def budget (q : ℕ) : ℕ := 1000000*(1+prefixWord.length+(natBits q).length)^3

def readLast (n : ℕ) : Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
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
private theorem transferCode_inj (s : Fin 3) : Function.Injective (transferCode s) := by
 intro a b h;fin_cases s <;> fin_cases a <;> fin_cases b <;> simp_all [transferCode]

theorem transfer_call (s : Fin 3) (S T : Slot→Bits) (word : Bits) (v : Local)
 (hs : S (transferCode s 0)=word) (he : S (transferCode s 1)=[])
 (hT : ∀ j,T j=Function.update (Function.update S (transferCode s 0) []) (transferCode s 1) word.reverse j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer s 0),v,S⟩
 ⟨some (afterTransfer s),putIO v none,T⟩ (20*(1+word.length)^2) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] (getIO v)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] (getIO v)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift (transferCode s) (transferCode_inj s) (Label.transfer s) (afterTransfer s)
  getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  v S T (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair word []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] word.reverse) 0 none _
  ⟨word.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro j;fin_cases j <;> simp [hs,he]
 · intro j;rw [hT];fin_cases s <;> fin_cases j <;> simp [transferCode]
 · intro j hj;rw [hT];simp only [Function.update_of_ne (hj 1).symm,Function.update_of_ne (hj 0).symm]

theorem drain_call (s : Bool) (S T : Slot→Bits) (word : Bits) (v : Local)
 (hs:S (drainCode s 0)=word) (hT:∀j,T j=Function.update S (drainCode s 0) [] j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain s 0),v,S⟩
 ⟨some (if s then .prefix else .reset),putIO v none,T⟩ (word.length^2+3*word.length+3) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run word (getIO v)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock word (getIO v)
 refine lift (drainCode s) (fun _ _ _=>Subsingleton.elim _ _) (Label.drain s) (if s then .prefix else .reset)
  getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
  v S T (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack word) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []) 0 none _
  ⟨word.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro j;fin_cases j;exact hs
 · intro j;fin_cases j;rw [hT];simp
 · intro j hj;rw [hT];simp only [Function.update_of_ne (hj 0).symm]

theorem read_call (q : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (.read (.read .unary)),default,state [] (natBits q) [] [] [] [] []⟩
 ⟨some (.drain false 0),readLast q,state [] [] q.bits (natBits q).reverse [] [] []⟩
 (500*(1+(natBits q).length)^2) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete q [] [] (default : Local)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 exact lift Slot.read (fun _ _ h=>Slot.read.inj h) Label.read (.drain false 0)
  id (fun _ w=>w) (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with | read j=>exact (hj j rfl).elim | frame j=>cases j <;> rfl | _=>rfl)

theorem frame_call (bits : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (.frame default),default,state [] [] [] [] bits.reverse (natBits 0) []⟩
 ⟨some (.drain true 0),default,state [] [] [] [] bits.reverse (framed bits++natBits 0) []⟩
 (10000*(1+bits.length+(natBits 0).length)^3) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.complete bits (natBits 0) none
 exact lift Slot.frame (fun _ _ h=>Slot.frame.inj h) Label.frame (.drain true 0)
  getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with | frame j=>exact (hj j rfl).elim | read j=>cases j <;> rfl | _=>rfl)

theorem output_layout (q : ℕ) : output q=prefixWord++(framed q.bits++natBits 0) := by
 simp [output,PaidPellIndexEnumeration.input,emitterInput,prefixWord,List.append_assoc]

theorem source_exec (q : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q)
 ⟨none,default,finalState q⟩ (budget q) := by
 let A:=state (natBits q).reverse [] [] [] [] [] []
 let B:=state [] (natBits q) [] [] [] [] []
 let C:=state [] [] q.bits (natBits q).reverse [] [] []
 let D:=state [] [] q.bits [] [] [] []
 let E:=state [] [] [] [] q.bits.reverse [] []
 let F:=state [] [] [] [] q.bits.reverse (natBits 0) []
 let G:=state [] [] [] [] q.bits.reverse (framed q.bits++natBits 0) []
 let H:=state [] [] [] [] [] (framed q.bits++natBits 0) []
 let I:=state [] [] [] [] [] (output q) []
 let J:=state [] [] [] [] [] [] (output q).reverse
 have e0:=transfer_call 0 A B (natBits q).reverse default rfl rfl
  (by intro j;cases j with | read j=>cases j <;> simp [A,B,state,transferCode] | frame j=>cases j <;> simp [A,B,state,transferCode] | _=>simp [A,B,state,transferCode])
 have e1:=read_call q
 have e2:=drain_call false C D (natBits q).reverse (readLast q) rfl
  (by intro j;cases j with | read j=>cases j <;> simp [C,D,state,drainCode] | frame j=>cases j <;> simp [C,D,state,drainCode] | _=>simp [C,D,state,drainCode])
 have e3:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset,readLast q,D⟩ ⟨some (.transfer 1 0),default,D⟩ 1:=⟨1,rfl,le_rfl⟩
 have e4:=transfer_call 1 D E q.bits default rfl rfl
  (by intro j;cases j with | read j=>cases j <;> simp [D,E,state,transferCode] | frame j=>cases j <;> simp [D,E,state,transferCode] | _=>simp [D,E,state,transferCode])
 have e5:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .seed,default,E⟩ ⟨some (.frame default),default,F⟩
  (1+(natBits 0).length*((natBits 0).length+2)) := by
  refine ⟨1,?_,?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux,List.reverse_reverse]
    congr 2
    funext j
    cases j with
    | frame j=>cases j <;> simp [E,F,state]
    | read j=>cases j <;> simp [E,F,state]
    | _=>simp [E,F,state]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,E,state]
 have e6:=frame_call q.bits
 have e7:=drain_call true G H q.bits.reverse default rfl
  (by intro j;cases j with | read j=>cases j <;> simp [G,H,state,drainCode] | frame j=>cases j <;> simp [G,H,state,drainCode] | _=>simp [G,H,state,drainCode])
 have e8:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .prefix,default,H⟩ ⟨some (.transfer 2 0),default,I⟩
  (1+prefixWord.length*(2*(framed q.bits++natBits 0).length+prefixWord.length+2)) := by
  refine ⟨1,?_,?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux,List.reverse_reverse]
    congr 2
    funext j
    cases j with
    | frame j=>cases j <;> simp [H,I,state,output_layout]
    | read j=>cases j <;> simp [H,I,state]
    | _=>simp [H,I,state]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,H,state]
 have e9:=transfer_call 2 I J (output q) default rfl rfl
  (by intro j;cases j with | read j=>cases j <;> simp [I,J,state,transferCode] | frame j=>cases j <;> simp [I,J,state,transferCode] | _=>simp [I,J,state,transferCode])
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,J⟩ ⟨none,default,J⟩ 1:=⟨1,rfl,le_rfl⟩
 have hi:initial q=⟨some (.transfer 0 0),default,A⟩:=by
  unfold initial TM2.init
  congr 1
  funext j
  cases j with | read j=>cases j <;> simp [A,state,rawSlot,input] | frame j=>cases j <;> simp [A,state,rawSlot,input] | _=>simp [A,state,rawSlot,input]
 have hf:J=finalState q:=by
  funext j
  cases j with | read j=>cases j <;> simp [J,state,finalState,outputSlot] | frame j=>cases j <;> simp [J,state,finalState,outputSlot] | _=>simp [J,state,finalState,outputSlot]
 have ee:=((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans ed)
 rw [hf] at ee
 rw [hi]
 apply ee.mono
 simp only [List.length_reverse]
 let n:=(natBits q).length
 let p:=prefixWord.length
 let Z:=1+p+n
 have hn:q.bits.length≤n:=by dsimp [n];rw [natBits_length];omega
 have hz:1≤Z:=by dsimp [Z];omega
 have hnz:n≤Z:=by dsimp [Z];omega
 have hpz:p≤Z:=by dsimp [Z];omega
 have hbits:q.bits.length≤Z:=hn.trans hnz
 have hframe:(framed q.bits++natBits 0).length≤3*Z:=by
  have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le q.bits.length
  have hzero : (Nat.bits 0).length=0:=rfl
  simp only [framed,List.length_append,natBits_length,hzero] at *
  dsimp [n,Z,p] at *
  omega
 have hout:(output q).length≤4*Z:=by rw [output_layout,List.length_append];omega
 have hraw2:=Nat.pow_le_pow_left (show 1+n≤2*Z by omega) 2
 have hbits2:=Nat.pow_le_pow_left hbits 2
 have hbinary2:=Nat.pow_le_pow_left (show 1+q.bits.length≤2*Z by omega) 2
 have hframe3:=Nat.pow_le_pow_left (show 1+q.bits.length+(natBits 0).length≤3*Z by simp [natBits];omega) 3
 have hout2:=Nat.pow_le_pow_left (show 1+(output q).length≤5*Z by omega) 2
 have hprod:=Nat.mul_le_mul hpz (show 2*(framed q.bits++natBits 0).length+p+2≤9*Z by omega)
 have h23:Z^2≤Z^3:=Nat.pow_le_pow_right hz (by decide)
 have h13:1≤Z^3:=Nat.one_le_pow 3 _ hz
 change 20*(1+n)^2+500*(1+n)^2+(n^2+3*n+3)+1+20*(1+q.bits.length)^2+
  (1+(natBits 0).length*((natBits 0).length+2))+10000*(1+q.bits.length+(natBits 0).length)^3+
  (q.bits.length^2+3*q.bits.length+3)+(1+p*(2*(framed q.bits++natBits 0).length+p+2))+
  20*(1+(output q).length)^2+1≤1000000*Z^3
 have hn2:=Nat.pow_le_pow_left hnz 2
 norm_num [natBits] at *
 nlinarith only [hraw2,hbits2,hbinary2,hframe3,hout2,hprod,h23,h13,hn2,hnz,hbits,hz]


theorem budget_bound (q : ℕ) : budget q ≤
 (1000000*(1+prefixWord.length)^3)*(1+(natBits q).length)^3 := by
 have h : 1+prefixWord.length+(natBits q).length ≤
  (1+prefixWord.length)*(1+(natBits q).length) := by
  nlinarith only [Nat.zero_le (prefixWord.length*(natBits q).length)]
 have hp:=Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left h 3)
 simpa only [budget,Nat.mul_pow,Nat.mul_assoc] using hp

theorem output_length (q : ℕ) : (output q).length ≤prefixWord.length+3*q.bits.length+2 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le q.bits.length
 have hz:(Nat.bits 0).length=0:=rfl
 rw [output_layout]
 simp only [framed,List.length_append,natBits_length,hz]
 omega

/-- The same fixed physical machine reads the sole original natural field;
its coefficient absorbs only the fixed Plan, never the runtime denominator. -/
theorem raw_input :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ q : ℕ, Runs M (natBits q) (PaidPellIndexEnumeration.input q)
  (coef*(1+(natBits q).length)^3) (coef*(1+(natBits q).length)^3) := by
 obtain ⟨states,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 let A:=1000000*(1+prefixWord.length)^3
 let B:=(prefixWord.length+4)^2
 let coef:=C*(1+A+B)
 refine ⟨states,coef,M,Nat.mul_pos hC (by omega),?_⟩
 intro q
 let P:=1+(natBits q).length
 have hP:1≤P:=by dsimp [P];omega
 have h23:P^2≤P^3:=Nat.pow_le_pow_right hP (by decide)
 obtain ⟨ticks,hr,hc⟩:=source_exec q
 have hh:=hM (natBits q) (output q) ticks default hr
 have hb:=budget_bound q
 have ho:=output_length q
 have hn:q.bits.length≤(natBits q).length:=by rw [natBits_length];omega
 have hout:1+(output q).length≤(prefixWord.length+4)*P:=by
  dsimp [P]
  nlinarith only [ho,hn,Nat.zero_le (prefixWord.length*(natBits q).length)]
 have ho2 : (1+(output q).length)^2≤B*P^2 := by
  simpa only [Nat.mul_pow,B] using Nat.pow_le_pow_left hout 2
 have ho3:B*P^2≤B*P^3:=Nat.mul_le_mul_left B h23
 have hf:(1+(natBits q).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (natBits q).reverse)+
  (1+(output q).length)^2≤(1+A+B)*P^3 := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (natBits q).reverse)≤budget q at hc
  change budget q≤A*P^3 at hb
  simp only [Nat.add_mul,Nat.one_mul]
  change P^2+_+_≤P^3+A*P^3+B*P^3
  omega
 exact runs_mono hh (by simpa only [coef,Nat.mul_assoc] using Nat.mul_le_mul_left C hf)
  (by simpa only [coef,Nat.mul_assoc] using Nat.mul_le_mul_left C hf)

/-- This remains a polynomial in the numerical denominator q; it is not a
polynomial-time claim in the logarithmic denominator encoding length. -/
def enumerationSize (q : ℕ) : ℕ :=
 (2*q+2)^3+(PaidPellIndexEnumeration.budgetBase q)^12+1

/-- Both actual machines and their positive coefficient precede every runtime
q. No binary denominator, emitter header or enumeration run is supplied. -/
theorem raw_enumeration :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ q : ℕ, Runs M (natBits q) (PaidPellIndexEnumeration.naturalOutput q)
  (coef*enumerationSize q) (coef*enumerationSize q) := by
 obtain ⟨sI,CI,I,hCI,hI⟩:=raw_input
 obtain ⟨sE,E,CE,hCE,hE⟩:=PaidPellIndexEnumeration.raw_enumeration
 let M:=@composeMachine sI sE I E
 let coef:=CI+CE+1
 refine ⟨(sI+1)+sE,coef,M,by dsimp [coef];omega,?_⟩
 intro q
 have hn:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le q
 have hlen:1+(natBits q).length≤2*q+2:=by rw [natBits_length];omega
 have hf:=Nat.mul_le_mul_left CI (Nat.pow_le_pow_left hlen 3)
 have hi:=runs_mono (hI q) hf hf
 have hr:=compose_runs I E (natBits q) (PaidPellIndexEnumeration.input q)
  (PaidPellIndexEnumeration.naturalOutput q) _ _ _ _
  (CI*(2*q+2)^3+CE*(PaidPellIndexEnumeration.budgetBase q)^12+1)
  (CI*(2*q+2)^3+CE*(PaidPellIndexEnumeration.budgetBase q)^12+1)
  hi (hE q) (by omega) (by omega) (by omega)
 have ha:CI*(2*q+2)^3≤CI*enumerationSize q:=by
  apply Nat.mul_le_mul_left;unfold enumerationSize;omega
 have hb:CE*(PaidPellIndexEnumeration.budgetBase q)^12≤CE*enumerationSize q:=by
  apply Nat.mul_le_mul_left;unfold enumerationSize;omega
 have hz:1≤enumerationSize q:=by unfold enumerationSize;omega
 have hfee:CI*(2*q+2)^3+CE*(PaidPellIndexEnumeration.budgetBase q)^12+1≤coef*enumerationSize q:=by
  dsimp [coef]
  simp only [Nat.add_mul,Nat.one_mul]
  omega
 exact runs_mono hr hfee hfee

theorem pell_enumeration :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ k : ℕ, Runs M (natBits (PellGateParameters.denominator k))
  ((PellRationalSelection.indices k).flatMap PaidPellIndexEnumeration.encodeIndex)
  (coef*enumerationSize (PellGateParameters.denominator k))
  (coef*enumerationSize (PellGateParameters.denominator k)) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=raw_enumeration
 refine ⟨states,coef,M,hcoef,?_⟩
 intro k
 rw [PaidPellIndexEnumeration.indices_output]
 exact hM (PellGateParameters.denominator k)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellEnumerationInput
