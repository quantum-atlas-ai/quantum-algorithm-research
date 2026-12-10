import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physical parsing of a framed arbitrary payload and four original score fields.
The frame header is consumed by FramedTake; the actual remaining reader is
then parsed into one fraction bank. Only payload, score and the forward tail
survive, and every finite register is reset. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordInput

inductive Slot where
  | raw | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot) | value | score
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | extract (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Label) | extractReset
  | read (i : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | drain (i : Fin 4) (l : Fin 1) | reset (i : Fin 4) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev payloadSlot : Slot := .frame .output
abbrev readerSlot : Slot := .frame .reader
abbrev scoreSlot : Slot := .score
def getExtract (v : Local) := v.1
def putExtract (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) : Local := (w,v.2)
def getRead (v : Local) := v.2.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,v.2.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .frame .reader
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .frame .reader | .markers => .frame .markers
  | .payload => .frame .payload | .temporary => .frame .temporary
  | .value => .value | .output => .score
def afterField (i : Fin 4) : Label :=
  if h : i.val+1<4 then .read ⟨i.val+1,h⟩ (.read .unary) else .done
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.extract default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .extract l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.frame Label.extract .extractReset getExtract putExtract (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program l)
  | .extractReset => .load (fun _ => default) (.goto (fun _ => .read 0 (.read .unary)))
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode (Label.read i) (.drain i 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain i) (.reset i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .reset i => .load (fun _ => default) (.goto (fun _ => afterField i))
  | .done => .load (fun _ => default) .halt

def state (raw reader payload value score : Bits) : Slot → Bits
  | .raw => raw | .frame k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store reader [] [] payload k
  | .value => value | .score => score
def input (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) : Bits :=
  framed word ++ (RedundantGridTable.encode x ++ tail)
def initial (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) : Config :=
  TM2.init rawSlot (input word x tail).reverse
def finalState (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) : Slot → Bits :=
  state [] tail word.reverse [] (RedundantGridTable.encode x).reverse
def budget (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) : ℕ :=
  100000*(1+(input word x tail).length)^3
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k,T (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j) → T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
  classical
  funext j
  by_cases hj : ∃ k,code k=j
  · obtain ⟨k,rfl⟩:=hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ B)
    (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
    (ho : ∀ j,(∀ k,code k≠j) → T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),v,S⟩ ⟨some ret,put v last,T⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf:=frame_eq code hinj S T t hT ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
      Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem startCode_injective : Function.Injective startCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_injective : Function.Injective readCode := by
  intro a b h; cases a <;> cases b <;> simp_all [readCode]

theorem start_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
      ⟨some (.extract default),default,state [] bits [] [] []⟩ (20*(1+bits.length)^2) := by
  have hi : (TM2.init rawSlot bits.reverse : Config)=
      ⟨some (.start 0),default,state bits.reverse [] [] [] []⟩ := by
    change (⟨some (.start 0),default,Function.update (fun _=>[]) rawSlot bits.reverse⟩ : Config)=_
    congr 1
    funext k
    cases k with
    | frame k => cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,rawSlot]
    | _ => simp [state,rawSlot]
  rw [hi]
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
  refine lift startCode startCode_injective Label.start (.extract default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    default _ _ _ _ 0 none _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | raw => exact (hj 0 rfl).elim
    | frame k => cases k <;> first | exact (hj 1 rfl).elim | rfl
    | _ => rfl

theorem extract_call (word tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.extract default),default,state [] (framed word++tail) [] [] []⟩
      ⟨some (.read 0 (.read .unary)),default,state [] tail word.reverse [] []⟩
      (5000*(word.length+1)*(1+(framed word++tail).length)^2+1) := by
  obtain ⟨ticks,last,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.complete word tail [] default
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  let S:=state [] (framed word++tail) [] [] []
  let T:=state [] tail word.reverse [] []
  have e:=lift Slot.frame (fun _ _ h=>Slot.frame.inj h) Label.extract .extractReset getExtract putExtract
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program (fun _=>rfl)
    default S T (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (framed word++tail) [] [] [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] word.reverse) default last _ ⟨ticks,hr,hc⟩
    (by intro k;rfl) (by intro k;rfl)
    (by intro j hj;cases j with
      | frame k=>exact (hj k rfl).elim
      | _=>rfl)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .extractReset,putExtract default last,T⟩
      ⟨some (.read 0 (.read .unary)),default,T⟩ 1 := ⟨1,rfl,le_rfl⟩
  exact e.trans er

theorem field_call (i : Fin 4) (n : ℕ) (tail payload out : Bits) (W : ℕ)
    (hl : (natBits n++tail).length+out.length≤W) (hn : n.bits.length≤W) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)),default,state [] (natBits n++tail) payload [] out⟩
      ⟨some (afterField i),default,state [] tail payload [] ((natBits n).reverse++out)⟩
      (600*(1+W)^2) := by
  let out':=(natBits n).reverse++out
  obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail out (getRead default)
  have e0:=lift readCode readCode_injective (Label.read i) (.drain i 0) getRead putRead
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
    default (state [] (natBits n++tail) payload [] out) (state [] tail payload n.bits out')
    _ _ _ _ _ ⟨ticks,hr,hc⟩
    (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl)
    (by intro j hj;cases j with
      | frame k=>cases k <;> first
        | exact (hj .reader rfl).elim
        | exact (hj .markers rfl).elim
        | exact (hj .payload rfl).elim
        | exact (hj .temporary rfl).elim
        | rfl
      | value=>exact (hj .value rfl).elim
      | score=>exact (hj .output rfl).elim
      | raw=>rfl)
  have hd:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO (putRead default (readLast n)))
  have hdc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO (putRead default (readLast n)))
  have e1:=lift (fun _ : Fin 1=>.value) (fun _ _ _=>Subsingleton.elim _ _)
    (Label.drain i) (.reset i) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) (putRead default (readLast n))
    (state [] tail payload n.bits out') (state [] tail payload [] out') _ _ _ _ _
    ⟨n.bits.length+1,hd,hdc.le⟩
    (by intro k;fin_cases k;rfl) (by intro k;fin_cases k;rfl)
    (by intro j hj;cases j with
      | value=>exact (hj 0 rfl).elim
      | _=>rfl)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.reset i),putRead default (readLast n),state [] tail payload [] out'⟩
      ⟨some (afterField i),default,state [] tail payload [] out'⟩ 1 := ⟨1,rfl,le_rfl⟩
  apply ((e0.trans e1).trans er).mono
  have h2:=Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
  have hn2:=Nat.pow_le_pow_left hn 2
  change 500*(1+(natBits n++tail).length+out.length)^2+(n.bits.length^2+3*n.bits.length+3)+1≤_
  nlinarith only [h2,hn,hn2,Nat.zero_le W]

theorem score_call (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail payload : Bits) (W : ℕ)
    (hl : (RedundantGridTable.encode x++tail).length≤W) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read 0 (.read .unary)),default,state [] (RedundantGridTable.encode x++tail) payload [] []⟩
      ⟨some .done,default,state [] tail payload [] (RedundantGridTable.encode x).reverse⟩
      (2400*(1+W)^2) := by
  let T3:=natBits x.den.2++tail
  let T2:=natBits x.den.1++T3
  let T1:=natBits x.num.2++T2
  let O1:=(natBits x.num.1).reverse
  let O2:=(natBits x.num.2).reverse++O1
  let O3:=(natBits x.den.1).reverse++O2
  have hlen:=hl
  simp only [RedundantGridTable.encode,List.length_append,natBits_length] at hlen
  have e0:=field_call 0 x.num.1 T1 payload [] W
    (by simpa [T1,T2,T3,RedundantGridTable.encode,List.append_assoc] using hl) (by omega)
  have e1:=field_call 1 x.num.2 T2 payload O1 W
    (by
      simp only [T2,T3,O1,List.length_append,List.length_reverse]
      simp only [RedundantGridTable.encode,List.length_append] at hl
      omega) (by omega)
  have e2:=field_call 2 x.den.1 T3 payload O2 W
    (by
      simp only [T3,O2,O1,List.length_append,List.length_reverse]
      simp only [RedundantGridTable.encode,List.length_append] at hl
      omega) (by omega)
  have e3:=field_call 3 x.den.2 tail payload O3 W
    (by
      simp only [O3,O2,O1,List.length_append,List.length_reverse]
      simp only [RedundantGridTable.encode,List.length_append] at hl
      omega) (by omega)
  simp only [List.append_nil] at e0
  have ee:=((e0.trans e1).trans e2).trans e3
  have hf : 600*(1+W)^2+600*(1+W)^2+600*(1+W)^2+600*(1+W)^2=2400*(1+W)^2 := by omega
  rw [hf] at ee
  simpa [afterField,RedundantGridTable.encode,T1,T2,T3,O1,O2,O3,
    List.reverse_append,List.reverse_reverse,List.append_assoc,List.append_nil,List.nil_append] using ee

theorem source_exec (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial word x tail) ⟨none,default,finalState word x tail⟩
      (budget word x tail) := by
  let N:=(input word x tail).length
  have e0:=start_call (input word x tail)
  have e1:=extract_call word (RedundantGridTable.encode x++tail)
  have e2:=score_call x tail word.reverse N (by simp only [N,input,List.length_append];omega)
  have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done,default,state [] tail word.reverse [] (RedundantGridTable.encode x).reverse⟩
      ⟨none,default,state [] tail word.reverse [] (RedundantGridTable.encode x).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
  have ee:=((e0.trans e1).trans e2).trans ed
  apply ee.mono
  have hw : word.length≤N := by simp only [N,input,framed,List.length_append];omega
  have hu : 1≤1+N := by omega
  have h23 : (1+N)^2≤(1+N)^3:=Nat.pow_le_pow_right hu (by decide : 2≤3)
  have h1 : 1≤(1+N)^3:=Nat.one_le_pow 3 _ hu
  have he : 5000*(word.length+1)*(1+N)^2≤5000*(1+N)^3 := by
    calc
      _≤5000*(1+N)*(1+N)^2:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _=5000*(1+N)^3:=by ring
  change 20*(1+N)^2+(5000*(word.length+1)*(1+N)^2+1)+2400*(1+N)^2+1≤100000*(1+N)^3
  nlinarith only [h23,h1,he]

theorem payload_output (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) :
    finalState word x tail payloadSlot=word.reverse := rfl
theorem score_output (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) :
    finalState word x tail scoreSlot=(RedundantGridTable.encode x).reverse := rfl
theorem tail_output (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) :
    finalState word x tail readerSlot=tail := rfl
theorem initial_state (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) :
    (initial word x tail).stk=Function.update (fun _=>[]) rawSlot (input word x tail).reverse := rfl
theorem outside (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) (k : Slot)
    (hp : k≠payloadSlot) (hs : k≠scoreSlot) (hr : k≠readerSlot) : finalState word x tail k=[] := by
  cases k with
  | raw | value => rfl
  | score => exact (hs rfl).elim
  | frame k => cases k with
    | reader => exact (hr rfl).elim
    | output => exact (hp rfl).elim
    | _ => rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordInput
