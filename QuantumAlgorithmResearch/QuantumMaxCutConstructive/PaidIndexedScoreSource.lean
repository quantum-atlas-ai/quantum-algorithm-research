import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPrefixInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixScoreBankRouting
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A score producer from an original target matrix followed by an actual
candidate-machine input. Both matrix prefixes are physically parsed; the
candidate machine receives the real suffix, never a host-created slice.
The source retains all returned arithmetic residue for paid raw cleanup.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreSource
abbrev P := PaidMatrixPrefixInput.Slot
abbrev Matrix := MatrixCodec.Matrix
inductive Slot where
  | prefix (side : Bool) (k : P)
  | call (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
  | score (k : PaidSquaredScore.Slot)
  deriving DecidableEq, Fintype
inductive Label (q : ℕ) where
  | prefix (side : Bool) (l : PaidMatrixPrefixInput.Label)
  | transfer (l : Fin 1)
  | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q)
  | score (l : PaidSquaredScore.Label)
  | done
  deriving DecidableEq, Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.prefix false default⟩
abbrev Local := PaidMatrixPrefixInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidSquaredScore.Local × Symbol
instance : Fintype Local := by
  letI : Fintype PaidMatrixPrefixInput.Local := inferInstance
  letI : Fintype Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local := inferInstance
  letI : Fintype PaidSquaredScore.Local := inferInstance
  exact inferInstanceAs (Fintype (PaidMatrixPrefixInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local ×
    PaidSquaredScore.Local × Symbol))
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label q) Local
abbrev rawSlot : Slot := .prefix false PaidMatrixPrefixInput.rawSlot

def prefixCode (side : Bool) (k : P) : Slot :=
  if side then match k with
    | .raw => .call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot
    | _ => .prefix true k
  else .prefix false k

theorem prefixCode_injective (side : Bool) : Function.Injective (prefixCode side) := by
  intro a b h
  cases side
  · exact Slot.prefix.inj h |>.2
  · cases a <;> cases b <;> simp_all [prefixCode]

def transferCode : Fin 2 → Slot
  | 0 => .prefix false PaidMatrixPrefixInput.readerSlot
  | _ => .call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot

theorem transferCode_injective : Function.Injective transferCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [transferCode]

def scoreCode (k : PaidSquaredScore.Slot) : Slot :=
  match MatrixScoreBankRouting.decode k with
  | some bank => .prefix bank.1 (.bank (bank.2.1,bank.2.2.1,bank.2.2.2))
  | none => .score k

theorem scoreCode_injective : Function.Injective scoreCode := by
  intro a b h
  cases ha : MatrixScoreBankRouting.decode a with
  | none =>
    cases hb : MatrixScoreBankRouting.decode b with
    | none => simpa only [scoreCode,ha,hb,Slot.score.injEq] using h
    | some bank => simp [scoreCode,ha,hb] at h
  | some ba =>
    cases hb : MatrixScoreBankRouting.decode b with
    | none => simp [scoreCode,ha,hb] at h
    | some bb =>
      have he : ba=bb := by
        rcases ba with ⟨s,r,c,i⟩
        rcases bb with ⟨t,u,v,j⟩
        simpa only [scoreCode,ha,hb,Slot.prefix.injEq,PaidMatrixPrefixInput.Slot.bank.injEq,
          Prod.mk.injEq] using h
      rw [←MatrixScoreBankRouting.decode_some ha,←MatrixScoreBankRouting.decode_some hb,he]

abbrev outputSlot : Slot := scoreCode PaidSquaredScore.outputSlot

def getP (v : Local) := v.1
def putP (v : Local) (w : PaidMatrixPrefixInput.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2.1
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w,v.2.2)
def getScore (v : Local) := v.2.2.1
def putScore (v : Local) (w : PaidSquaredScore.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getIO (v : Local) := v.2.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,v.2.2.1,w)
def afterPrefix {q : ℕ} (side : Bool) : Label q :=
  if side then .score default else .transfer 0

def program {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) :
    Label q → TM2.Stmt (fun _ : Slot => Bool) (Label q) Local
  | .prefix side l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (prefixCode side) (Label.prefix side) (afterPrefix side)
      getP putP (PaidMatrixPrefixInput.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.call default)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .call l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.call Label.call (.prefix true default)
      getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
  | .score l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt scoreCode Label.score .done
      getScore putScore (PaidSquaredScore.program l)
  | .done => .load (fun _ => default) .halt

def input (A : Matrix) (tail : Bits) : Bits := MatrixCodec.encode A++tail
def initial {q : ℕ} (A : Matrix) (tail : Bits) : Config q := TM2.init rawSlot (input A tail).reverse

noncomputable def afterA (A : Matrix) (tail : Bits) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (prefixCode false) (initial (q:=0) A tail).stk (PaidMatrixPrefixInput.finalState A tail)
noncomputable def afterTail (A : Matrix) (tail : Bits) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame transferCode (afterA A tail) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] tail.reverse)
noncomputable def afterCall (A B : Matrix) (tail : Bits) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.call (afterTail A tail)
    (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (MatrixCodec.encode B).reverse)
noncomputable def afterB (A B : Matrix) (tail : Bits) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (prefixCode true) (afterCall A B tail) (PaidMatrixPrefixInput.finalState B [])
noncomputable def finalState (A B : Matrix) (tail : Bits) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame scoreCode (afterB A B tail) (PaidSquaredScore.finalState A B)

def budget (A B : Matrix) (tail : Bits) (time : ℕ) : ℕ :=
  PaidMatrixPrefixInput.budget A tail + 20*(1+tail.length)^2 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget tail.length time + PaidMatrixPrefixInput.budget B [] +
    PaidSquaredScore.budget A B + 1

private theorem lift {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Label q) (ret : Label q) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (P0 : Λ → TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program M (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P0 l))
    (v : Local) (S : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P0 ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
    (hS : ∀ k,S (code k)=s k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (labels l),v,S⟩
      ⟨some ret,put v last,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S t⟩ allowance := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp P0 (program M) hcode v ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
      Option.getD_none,hs,hi] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

theorem afterA_prefix (A : Matrix) (tail : Bits) (k : P) :
    afterA A tail (.prefix false k)=PaidMatrixPrefixInput.finalState A tail k := by
  exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at (prefixCode false) _ _ (prefixCode_injective false) k

theorem afterA_other (A : Matrix) (tail : Bits) (j : Slot)
    (h : ∀ k,prefixCode false k≠j) : afterA A tail j=[] := by
  rw [afterA,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (prefixCode false) _ _ j h]
  have hj : j≠rawSlot := fun hj=>h PaidMatrixPrefixInput.rawSlot (by subst j;rfl)
  simp [initial,TM2.init,hj]

theorem afterTail_call (A : Matrix) (tail : Bits) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) :
    afterTail A tail (.call k)=(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=0) tail).stk k := by
  cases k with
  | raw => exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at transferCode _ _ transferCode_injective 1
  | reader | temp | left | right | output =>
    rw [afterTail,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside transferCode _ _ _ (by
      intro i;fin_cases i <;> simp [transferCode,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot])]
    rw [afterA_other A tail _ (by intro j;simp [prefixCode])]
    rfl

theorem afterCall_future (A B : Matrix) (tail : Bits) (k : P) :
    afterCall A B tail (.prefix true k)=[] := by
  rw [afterCall,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside Slot.call _ _ _ (by intro j h;cases h)]
  rw [afterTail,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside transferCode _ _ _ (by
    intro i;fin_cases i <;> simp [transferCode])]
  exact afterA_other A tail _ (by intro j;simp [prefixCode])

theorem afterB_bank (A B : Matrix) (tail : Bits) (side row col imag : Bool) :
    afterB A B tail (.prefix side (PaidMatrixPrefixInput.bankSlot row col imag)) =
      (RedundantGridTable.encode (MatrixCodec.coordinate (if side then B else A) row col imag)).reverse := by
  cases side with
  | true =>
    exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at (prefixCode true) _ _ (prefixCode_injective true)
      (PaidMatrixPrefixInput.bankSlot row col imag)
  | false =>
    rw [afterB,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (prefixCode true) _ _ _ (by
      intro k;cases k <;> simp [prefixCode,PaidMatrixPrefixInput.bankSlot])]
    rw [afterCall,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside Slot.call _ _ _ (by intro k h;cases h)]
    rw [afterTail,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside transferCode _ _ _ (by
      intro i;fin_cases i <;> simp [transferCode,PaidMatrixPrefixInput.bankSlot,PaidMatrixPrefixInput.readerSlot])]
    rw [afterA_prefix]
    rfl

theorem afterB_score (A B : Matrix) (tail : Bits) (k : PaidSquaredScore.Slot) :
    afterB A B tail (.score k)=[] := by
  rw [afterB,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (prefixCode true) _ _ _ (by
    intro j;cases j <;> simp [prefixCode])]
  rw [afterCall,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside Slot.call _ _ _ (by intro j h;cases h)]
  rw [afterTail,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside transferCode _ _ _ (by
    intro i;fin_cases i <;> simp [transferCode])]
  exact afterA_other A tail _ (by intro j;simp [prefixCode])

theorem score_input (A B : Matrix) (tail : Bits) (k : PaidSquaredScore.Slot) :
    afterB A B tail (scoreCode k)=(PaidSquaredScore.initial A B).stk k := by
  cases hd : MatrixScoreBankRouting.decode k with
  | some bank =>
    have hk:=MatrixScoreBankRouting.decode_some hd
    subst k
    rw [scoreCode,hd]
    rcases bank with ⟨side,row,col,imag⟩
    rw [afterB_bank,MatrixScoreBankRouting.initial_bank]
    rfl
  | none =>
    rw [scoreCode,hd,afterB_score,MatrixScoreBankRouting.initial_outside A B k hd]

theorem source_exec {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (A B : Matrix) (tail : Bits) (time space : ℕ)
    (h : Runs M tail (MatrixCodec.encode B) time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial A tail)
      ⟨none,default,finalState A B tail⟩ (budget A B tail time) := by
  have e0:=lift M (prefixCode false) (prefixCode_injective false) (Label.prefix false)
    (.transfer 0) getP putP (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    PaidMatrixPrefixInput.program (fun _=>rfl) default (initial (q:=q) A tail).stk
    (PaidMatrixPrefixInput.initial A tail).stk (PaidMatrixPrefixInput.finalState A tail)
    default default _ (PaidMatrixPrefixInput.source_exec A tail) (by
      intro k;cases k <;> simp [initial,input,PaidMatrixPrefixInput.initial,
        PaidMatrixPrefixInput.input,TM2.init,rawSlot,prefixCode,PaidMatrixPrefixInput.rawSlot])
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run tail [] none
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock tail [] none
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  have e1:=lift M transferCode transferCode_injective Label.transfer (.call default)
    getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl) default (afterA A tail)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair tail []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] tail.reverse) 0 none (20*(1+tail.length)^2)
    ⟨tail.length+1,hr,hc.le.trans (by nlinarith)⟩ (by
      intro i;fin_cases i
      · change afterA A tail (.prefix false PaidMatrixPrefixInput.readerSlot)=tail
        rw [afterA_prefix]
        rfl
      · change afterA A tail (.call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot)=[]
        exact afterA_other A tail _ (by intro k;simp [prefixCode]))
  have e2:=lift M Slot.call (fun _ _ h=>Slot.call.inj h) Label.call (.prefix true default)
    getCall putCall (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _=>rfl) default (afterTail A tail)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=q) tail).stk
    (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (MatrixCodec.encode B).reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M _ _ _ _ h) (afterTail_call A tail)
  have e3:=lift M (prefixCode true) (prefixCode_injective true) (Label.prefix true)
    (.score default) getP putP (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    PaidMatrixPrefixInput.program (fun _=>rfl) default (afterCall A B tail)
    (PaidMatrixPrefixInput.initial B []).stk (PaidMatrixPrefixInput.finalState B [])
    default default _ (PaidMatrixPrefixInput.source_exec B []) (by
      intro k
      by_cases hk : k=PaidMatrixPrefixInput.rawSlot
      · subst k
        rw [show prefixCode true PaidMatrixPrefixInput.rawSlot=.call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot from rfl,
          afterCall,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at Slot.call _ _
          (fun _ _ h=>Slot.call.inj h) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
        simp [PaidMatrixPrefixInput.initial,PaidMatrixPrefixInput.input,TM2.init,PaidMatrixPrefixInput.rawSlot]
      · rw [show prefixCode true k=.prefix true k by cases k <;> simp_all [prefixCode,PaidMatrixPrefixInput.rawSlot],
          afterCall_future]
        simp [PaidMatrixPrefixInput.initial,TM2.init,hk])
  have e4:=lift M scoreCode scoreCode_injective Label.score .done getScore putScore
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    PaidSquaredScore.program (fun _=>rfl) default (afterB A B tail)
    (PaidSquaredScore.initial A B).stk (PaidSquaredScore.finalState A B)
    default default _ (PaidSquaredScore.source_exec A B) (score_input A B tail)
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,finalState A B tail⟩
      ⟨none,default,finalState A B tail⟩ 1 := ⟨1,rfl,le_rfl⟩
  have hlabel : (default : Label q) = .prefix false default := rfl
  simpa only [initial,afterA,afterTail,afterCall,afterB,finalState,afterPrefix,
    putP,putIO,putCall,putScore,budget,TM2.init,hlabel] using ((((e0.trans e1).trans e2).trans e3).trans e4).trans done

theorem output (A B : Matrix) (tail : Bits) : finalState A B tail outputSlot =
    (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse := by
  rw [finalState,outputSlot,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at scoreCode _ _ scoreCode_injective PaidSquaredScore.outputSlot]
  exact PaidSquaredScore.output A B

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreSource
