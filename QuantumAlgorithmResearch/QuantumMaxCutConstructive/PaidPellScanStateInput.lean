import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordInput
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

/-! A physical frontend for a context, precision and cached incumbent record.
Both frames are read from the sole original word. The original precision is
re-emitted, its binary byproduct is drained, and the actual remaining reader
feeds the incumbent-record parser. Semantic relationships are not assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStateInput

inductive Slot where
  | raw | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot) | precision | value
  | record (k : PaidScoredRecordInput.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | extract (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Label) | extractReset
  | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | drain (l : Fin 1) | reset
  | bridge (l : Fin 1) | record (l : PaidScoredRecordInput.Label) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × PaidScoredRecordInput.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev contextSlot : Slot := .frame .output
abbrev precisionSlot : Slot := .precision
abbrev incPayloadSlot : Slot := .record PaidScoredRecordInput.payloadSlot
abbrev incScoreSlot : Slot := .record PaidScoredRecordInput.scoreSlot
abbrev readerSlot : Slot := .record PaidScoredRecordInput.readerSlot

def getExtract (v : Local) := v.1
def putExtract (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) : Local := (w,v.2)
def getRead (v : Local) := v.2.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (v.1,w,v.2.2)
def getRecord (v : Local) := v.2.2.1
def putRecord (v : Local) (w : PaidScoredRecordInput.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getIO (v : Local) := v.2.2.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,v.2.1,v.2.2.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .frame .reader
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .frame .reader | .markers => .frame .markers
  | .payload => .frame .payload | .temporary => .frame .temporary
  | .value => .value | .output => .precision
def bridgeCode : Fin 2 → Slot
  | 0 => .frame .reader | _ => .record PaidScoredRecordInput.rawSlot
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.extract default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .extract l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.frame Label.extract .extractReset getExtract putExtract (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program l)
  | .extractReset => .load (fun _ => default) (.goto (fun _ => .read (.read .unary)))
  | .read l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read (.drain 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) Label.drain .reset getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .reset => .load (fun _ => default) (.goto (fun _ => .bridge 0))
  | .bridge l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bridgeCode Label.bridge (.record default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .record l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.record Label.record .done getRecord putRecord (PaidScoredRecordInput.program l)
  | .done => .load (fun _ => default) .halt

def state (raw reader context value precision : Bits) (record : PaidScoredRecordInput.Slot → Bits) : Slot → Bits
  | .raw => raw
  | .frame k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store reader [] [] context k
  | .precision => precision
  | .value => value
  | .record k => record k
def input (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) : Bits :=
  framed Aword ++ (natBits k ++ PaidScoredRecordInput.input u x pending)
def initial (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) : Config :=
  TM2.init rawSlot (input Aword k u x pending).reverse
def finalState (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) : Slot → Bits :=
  state [] [] Aword.reverse [] (natBits k).reverse (PaidScoredRecordInput.finalState u x pending)
def budget (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) : ℕ :=
  200000*(1+(input Aword k u x pending).length)^3
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k,T (code k)=data k) (ho : ∀ j,(∀ k,code k≠j) → T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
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
  intro a b h;fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_injective : Function.Injective readCode := by
  intro a b h;cases a <;> cases b <;> simp_all [readCode]
private theorem bridgeCode_injective : Function.Injective bridgeCode := by
  intro a b h;fin_cases a <;> fin_cases b <;> simp_all [bridgeCode]

theorem start_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
      ⟨some (.extract default),default,state [] bits [] [] [] (fun _=>[])⟩
      (20*(1+bits.length)^2) := by
  have hi : (TM2.init rawSlot bits.reverse : Config)=
      ⟨some (.start 0),default,state bits.reverse [] [] [] [] (fun _=>[])⟩ := by
    change (⟨some (.start 0),default,Function.update (fun _=>[]) rawSlot bits.reverse⟩ : Config)=_
    congr 1
    funext j
    cases j with
    | frame k=>cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,rawSlot]
    | _=>simp [state,rawSlot]
  rw [hi]
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
  refine lift startCode startCode_injective Label.start (.extract default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    default _ _ _ _ 0 none _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> rfl
  · intro j hj
    cases j with
    | raw=>exact (hj 0 rfl).elim
    | frame k=>cases k <;> first | exact (hj 1 rfl).elim | rfl
    | _=>rfl

theorem extract_call (word tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.extract default),default,state [] (framed word++tail) [] [] [] (fun _=>[])⟩
      ⟨some (.read (.read .unary)),default,state [] tail word.reverse [] [] (fun _=>[])⟩
      (5000*(word.length+1)*(1+(framed word++tail).length)^2+1) := by
  obtain ⟨ticks,last,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.complete word tail [] default
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  let S:=state [] (framed word++tail) [] [] [] (fun _=>[])
  let T:=state [] tail word.reverse [] [] (fun _=>[])
  have e:=lift Slot.frame (fun _ _ h=>Slot.frame.inj h) Label.extract .extractReset getExtract putExtract
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program (fun _=>rfl)
    default S T (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (framed word++tail) [] [] [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] word.reverse) default last _ ⟨ticks,hr,hc⟩
    (by intro k;rfl) (by intro k;rfl)
    (by intro j hj;cases j with
      | frame k=>exact (hj k rfl).elim
      | _=>rfl)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .extractReset,putExtract default last,T⟩
      ⟨some (.read (.read .unary)),default,T⟩ 1:=⟨1,rfl,le_rfl⟩
  exact e.trans er

theorem precision_call (k : ℕ) (tail context : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read (.read .unary)),default,state [] (natBits k++tail) context [] [] (fun _=>[])⟩
      ⟨some (.bridge 0),default,state [] tail context [] (natBits k).reverse (fun _=>[])⟩
      (600*(1+(natBits k++tail).length)^2) := by
  obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete k tail [] (getRead default)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  have e0:=lift readCode readCode_injective Label.read (.drain 0) getRead putRead
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
    default (state [] (natBits k++tail) context [] [] (fun _=>[]))
    (state [] tail context k.bits (natBits k).reverse (fun _=>[])) _ _ _ _ _ ⟨ticks,hr,hc⟩
    (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
    (by intro j hj;cases j with
      | frame j=>cases j <;> first
        | exact (hj .reader rfl).elim
        | exact (hj .markers rfl).elim
        | exact (hj .payload rfl).elim
        | exact (hj .temporary rfl).elim
        | rfl
      | precision=>exact (hj .output rfl).elim
      | value=>exact (hj .value rfl).elim
      | _=>rfl)
  have hd:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run k.bits (getIO (putRead default (readLast k)))
  have hdc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock k.bits (getIO (putRead default (readLast k)))
  have e1:=lift (fun _ : Fin 1=>.value) (fun _ _ _=>Subsingleton.elim _ _)
    Label.drain .reset getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) (putRead default (readLast k))
    (state [] tail context k.bits (natBits k).reverse (fun _=>[]))
    (state [] tail context [] (natBits k).reverse (fun _=>[])) _ _ _ _ _ ⟨k.bits.length+1,hd,hdc.le⟩
    (by intro i;fin_cases i;rfl) (by intro i;fin_cases i;rfl)
    (by intro j hj;cases j with
      | value=>exact (hj 0 rfl).elim
      | _=>rfl)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .reset,putRead default (readLast k),state [] tail context [] (natBits k).reverse (fun _=>[])⟩
      ⟨some (.bridge 0),default,state [] tail context [] (natBits k).reverse (fun _=>[])⟩ 1:=⟨1,rfl,le_rfl⟩
  apply ((e0.trans e1).trans er).mono
  have hk : k.bits.length≤(natBits k++tail).length := by simp only [List.length_append,natBits_length];omega
  have hk2:=Nat.pow_le_pow_left hk 2
  change 500*(1+(natBits k++tail).length)^2+(k.bits.length^2+3*k.bits.length+3)+1≤_
  nlinarith only [hk,hk2,Nat.zero_le (natBits k++tail).length]

theorem bridge_call (tail context precision : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.bridge 0),default,state [] tail context [] precision (fun _=>[])⟩
      ⟨some (.record default),default,state [] [] context [] precision
        (TM2.init PaidScoredRecordInput.rawSlot tail.reverse : PaidScoredRecordInput.Config).stk⟩
      (20*(1+tail.length)^2) := by
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run tail [] (getIO default)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock tail [] (getIO default)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  refine lift bridgeCode bridgeCode_injective Label.bridge (.record default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    default _ _ _ _ 0 none _ ⟨tail.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> simp [state,bridgeCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,TM2.init,PaidScoredRecordInput.rawSlot]
  · intro j hj
    cases j with
    | frame k=>cases k <;> first | exact (hj 0 rfl).elim | rfl
    | record k=>
      have hk : k≠PaidScoredRecordInput.rawSlot:=fun hk=>hj 1 (by subst k;rfl)
      simp [state,TM2.init,hk]
    | _=>rfl

theorem record_call (context precision u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.record default),default,state [] [] context [] precision (PaidScoredRecordInput.initial u x pending).stk⟩
      ⟨some .done,default,state [] [] context [] precision (PaidScoredRecordInput.finalState u x pending)⟩
      (PaidScoredRecordInput.budget u x pending) := by
  have e:=lift Slot.record (fun _ _ h=>Slot.record.inj h) Label.record .done getRecord putRecord
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidScoredRecordInput.program (fun _=>rfl)
    default (state [] [] context [] precision (PaidScoredRecordInput.initial u x pending).stk)
    (state [] [] context [] precision (PaidScoredRecordInput.finalState u x pending))
    (PaidScoredRecordInput.initial u x pending).stk (PaidScoredRecordInput.finalState u x pending)
    default default _ (PaidScoredRecordInput.source_exec u x pending)
    (by intro k;rfl) (by intro k;rfl)
    (by intro j hj;cases j with
      | record k=>exact (hj k rfl).elim
      | _=>rfl)
  have hdefault : putRecord (default : Local) default = default := rfl
  simpa only [hdefault] using e

theorem source_exec (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial Aword k u x pending)
      ⟨none,default,finalState Aword k u x pending⟩ (budget Aword k u x pending) := by
  let tail:=PaidScoredRecordInput.input u x pending
  let N:=(input Aword k u x pending).length
  have e0:=start_call (input Aword k u x pending)
  have e1:=extract_call Aword (natBits k++tail)
  have e2:=precision_call k tail Aword.reverse
  have e3:=bridge_call tail Aword.reverse (natBits k).reverse
  have e4:=record_call Aword.reverse (natBits k).reverse u x pending
  have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done,default,finalState Aword k u x pending⟩
      ⟨none,default,finalState Aword k u x pending⟩ 1:=⟨1,rfl,le_rfl⟩
  have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans ed
  apply ee.mono
  have hw : Aword.length≤N := by simp only [N,input,framed,List.length_append];omega
  have hk : (natBits k++tail).length≤N := by simp only [N,input,tail,List.length_append];omega
  have ht : tail.length≤N := by simp only [N,input,tail,List.length_append];omega
  have hu : 1≤1+N := by omega
  have h23 : (1+N)^2≤(1+N)^3:=Nat.pow_le_pow_right hu (by decide : 2≤3)
  have h1 : 1≤(1+N)^3:=Nat.one_le_pow 3 _ hu
  have he : 5000*(Aword.length+1)*(1+N)^2≤5000*(1+N)^3 := by
    calc
      _≤5000*(1+N)*(1+N)^2:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _=5000*(1+N)^3:=by ring
  have hkp:=Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) 2
  have htp2:=Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2
  have htp3:=Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 3
  change 20*(1+N)^2+(5000*(Aword.length+1)*(1+N)^2+1)+
    600*(1+(natBits k++tail).length)^2+20*(1+tail.length)^2+100000*(1+tail.length)^3+1≤200000*(1+N)^3
  nlinarith only [h23,h1,he,hkp,htp2,htp3]

theorem context_output (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    finalState Aword k u x pending contextSlot=Aword.reverse := rfl
theorem precision_output (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    finalState Aword k u x pending precisionSlot=(natBits k).reverse := rfl
theorem incPayload_output (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    finalState Aword k u x pending incPayloadSlot=u.reverse := rfl
theorem incScore_output (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    finalState Aword k u x pending incScoreSlot=(RedundantGridTable.encode x).reverse := rfl
theorem tail_output (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    finalState Aword k u x pending readerSlot=pending := rfl
theorem initial_state (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    (initial Aword k u x pending).stk=Function.update (fun _=>[]) rawSlot (input Aword k u x pending).reverse := rfl
theorem outside (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) (j : Slot)
    (hc : j≠contextSlot) (hk : j≠precisionSlot) (hu : j≠incPayloadSlot)
    (hx : j≠incScoreSlot) (hr : j≠readerSlot) : finalState Aword k u x pending j=[] := by
  cases j with
  | raw | value=>rfl
  | precision=>exact (hk rfl).elim
  | frame j=>cases j with
    | output=>exact (hc rfl).elim
    | _=>rfl
  | record j=>
    exact PaidScoredRecordInput.outside u x pending j
      (fun h=>hu (congrArg Slot.record h)) (fun h=>hx (congrArg Slot.record h))
      (fun h=>hr (congrArg Slot.record h))

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStateInput
