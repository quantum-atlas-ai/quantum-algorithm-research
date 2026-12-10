import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! One finite-control parent splits two actual inputs, executes two fixed raw
machines, and frames and packs their two actual output words. The contract is
for well-formed framed inputs and makes no malformed-input rejection claim. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairProducer

inductive Slot where
 | raw | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot) | first (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | second (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | pack (k : PaidFramedPairPack.Slot)
 deriving DecidableEq, Fintype
inductive Label (q₁ q₂ : ℕ) where
 | start (l : Fin 1) | extract (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Label) | extractReset
 | tail (l : Fin 1) | first (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q₁)
 | second (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q₂) | pack (l : PaidFramedPairPack.Label) | done
 deriving DecidableEq, Fintype
instance (q₁ q₂ : ℕ) : Inhabited (Label q₁ q₂) := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local ×
  PaidFramedPairPack.Local × Symbol
abbrev Config (q₁ q₂ : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label q₁ q₂) Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .pack PaidFramedPairPack.outputSlot

def getExtract (v : Local) := v.1
def putExtract (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) : Local := (x,v.2)
def getFirst (v : Local) := v.2.1
def putFirst (v : Local) (x : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,x,v.2.2)
def getSecond (v : Local) := v.2.2.1
def putSecond (v : Local) (x : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,x,v.2.2.2)
def getPack (v : Local) := v.2.2.2.1
def putPack (v : Local) (x : PaidFramedPairPack.Local) : Local := (v.1,v.2.1,v.2.2.1,x,v.2.2.2.2)
def getIO (v : Local) := v.2.2.2.2
def putIO (v : Local) (x : Symbol) : Local := (v.1,v.2.1,v.2.2.1,v.2.2.2.1,x)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .frame .reader
def tailCode : Fin 2 → Slot | 0 => .frame .reader | _ => .second .raw
def firstCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot → Slot
 | .raw => .frame .output | k => .first k
def packCode : PaidFramedPairPack.Slot → Slot
 | .left => .first .output | .right => .second .output | k => .pack k

def program {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
    (M₂ : TM0.Machine Symbol (Fin (q₂+1))) :
    Label q₁ q₂ → TM2.Stmt (fun _ : Slot => Bool) (Label q₁ q₂) Local
 | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.extract default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .extract l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.frame Label.extract .extractReset getExtract putExtract (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program l)
 | .extractReset => .load (fun _ => default) (.goto (fun _ => .tail 0))
 | .tail l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt tailCode Label.tail (.first default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .first l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt firstCode Label.first (.second default) getFirst putFirst (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M₁ l)
 | .second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.second Label.second (.pack default) getSecond putSecond (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M₂ l)
 | .pack l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getPack putPack (PaidFramedPairPack.program l)
 | .done => .load (fun _ => default) .halt

def state (raw reader block secondRaw firstOut secondOut out : Bits) : Slot → Bits
 | .raw => raw | .frame k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store reader [] [] block k
 | .first .output => firstOut | .second .raw => secondRaw | .second .output => secondOut
 | .pack .output => out | _ => []
def input (a b : Bits) := framed a ++ b
def output (a b : Bits) := framed a ++ b
def initial {q₁ q₂ : ℕ} (a b : Bits) : Config q₁ q₂ := TM2.init rawSlot (input a b).reverse
def finalState (a b : Bits) : Slot → Bits := Function.update (fun _ => []) outputSlot (output a b).reverse
def budget (a b A B : Bits) (t₁ t₂ : ℕ) :=
  20*(1+(input a b).length)^2 + 5000*(a.length+1)*(1+(input a b).length)^2 + 1 +
  20*(1+b.length)^2 + Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget a.length t₁ +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget b.length t₂ + PaidFramedPairPack.budget A B + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k,T (code k)=data k) (ho : ∀ j,(∀ k,code k≠j) → T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
  classical
  funext j
  by_cases hj : ∃ k,code k=j
  · obtain ⟨k,rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {q₁ q₂ : ℕ} {K Λ σ : Type} [DecidableEq K]
    (M₁ : TM0.Machine Symbol (Fin (q₁+1))) (M₂ : TM0.Machine Symbol (Fin (q₂+1)))
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label q₁ q₂)
    (ret : Label q₁ q₂) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l,program M₁ M₂ (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l,get v,s⟩ ⟨none,last,t⟩ B)
    (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
    (ho : ∀ j,(∀ k,code k≠j) → T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) ⟨some (labels l),v,S⟩ ⟨some ret,put v last,T⟩ B := by
  obtain ⟨ticks,hr,hc⟩ := e
  obtain ⟨hR,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp P (program M₁ M₂) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
      Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem startCode_inj : Function.Injective startCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem tailCode_inj : Function.Injective tailCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [tailCode]
private theorem firstCode_inj : Function.Injective firstCode := by
  intro a b h; cases a <;> cases b <;> simp_all [firstCode]
private theorem packCode_inj : Function.Injective packCode := by
  intro a b h; cases a <;> cases b <;> simp_all [packCode]

theorem start_call {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
    (M₂ : TM0.Machine Symbol (Fin (q₂+1))) (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) (TM2.init rawSlot bits.reverse)
      ⟨some (.extract default),default,state [] bits [] [] [] [] []⟩ (20*(1+bits.length)^2) := by
  have hi : (TM2.init rawSlot bits.reverse : Config q₁ q₂) =
      ⟨some (.start 0),default,state bits.reverse [] [] [] [] [] []⟩ := by
    change (⟨some (.start 0),default,Function.update (fun _=>[]) rawSlot bits.reverse⟩ : Config q₁ q₂)=_
    congr 1
    funext k
    cases k with
    | frame k => cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,rawSlot]
    | first k => cases k <;> simp [state,rawSlot]
    | second k => cases k <;> simp [state,rawSlot]
    | pack k => cases k with
      | frame k => cases k <;> simp [state,rawSlot]
      | _ => simp [state,rawSlot]
    | _ => simp [state,rawSlot]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
  refine lift M₁ M₂ startCode startCode_inj Label.start (.extract default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    default _ _ _ _ 0 none _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | raw => exact (hj 0 rfl).elim
    | frame k => cases k <;> first | exact (hj 1 rfl).elim | rfl
    | first k => cases k <;> rfl
    | second k => cases k <;> rfl
    | pack k => cases k with | frame k => cases k <;> rfl | _ => rfl

theorem extract_call {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
    (M₂ : TM0.Machine Symbol (Fin (q₂+1))) (a b : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂)
      ⟨some (.extract default),default,state [] (framed a++b) [] [] [] [] []⟩
      ⟨some (.tail 0),default,state [] b a.reverse [] [] [] []⟩
      (5000*(a.length+1)*(1+(framed a++b).length)^2+1) := by
  obtain ⟨ticks,last,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.complete a b [] default
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  let S := state [] (framed a++b) [] [] [] [] []
  let T := state [] b a.reverse [] [] [] []
  have e := lift M₁ M₂ Slot.frame (fun _ _ h=>Slot.frame.inj h) Label.extract .extractReset getExtract putExtract
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program (fun _=>rfl)
    default S T (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (framed a++b) [] [] [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store b [] [] a.reverse) default last _ ⟨ticks,hr,hc⟩
    (by intro k;rfl) (by intro k;rfl)
    (by intro j hj; cases j with
      | frame k => exact (hj k rfl).elim
      | raw => rfl
      | first k => cases k <;> rfl
      | second k => cases k <;> rfl
      | pack k => cases k with | frame k => cases k <;> rfl | _ => rfl)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) ⟨some .extractReset,putExtract default last,T⟩
      ⟨some (.tail 0),default,T⟩ 1 := ⟨1,rfl,le_rfl⟩
  exact e.trans er

theorem tail_call {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
    (M₂ : TM0.Machine Symbol (Fin (q₂+1))) (a b : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) ⟨some (.tail 0),default,state [] b a.reverse [] [] [] []⟩
      ⟨some (.first default),default,state [] [] a.reverse b.reverse [] [] []⟩ (20*(1+b.length)^2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run b [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock b [] (getIO default)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  refine lift M₁ M₂ tailCode tailCode_inj Label.tail (.first default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    default _ _ _ _ 0 none _ ⟨b.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | raw => rfl
    | frame k => cases k <;> first | exact (hj 0 rfl).elim | rfl
    | first k => cases k <;> rfl
    | second k => cases k <;> first | exact (hj 1 rfl).elim | rfl
    | pack k => cases k with | frame k => cases k <;> rfl | _ => rfl

theorem first_call {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
    (M₂ : TM0.Machine Symbol (Fin (q₂+1))) (a b A : Bits) (time space : ℕ)
    (h : Runs M₁ a A time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) ⟨some (.first default),default,state [] [] a.reverse b.reverse [] [] []⟩
      ⟨some (.second default),default,state [] [] [] b.reverse A.reverse [] []⟩
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget a.length time) := by
  refine lift M₁ M₂ firstCode firstCode_inj Label.first (.second default) getFirst putFirst
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M₁) (fun _=>rfl)
    default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M₁ a A time space h) ?_ ?_ ?_
  · intro k; cases k <;> simp [firstCode,state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store]
  · intro k; cases k <;> simp [firstCode,state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store]
  · intro j hj
    cases j with
    | raw => rfl
    | frame k => cases k <;> first | exact (hj .raw rfl).elim | rfl
    | first k => cases k <;> first | exact (hj .output rfl).elim | rfl
    | second k => cases k <;> rfl
    | pack k => cases k with | frame k => cases k <;> rfl | _ => rfl

theorem second_call {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
    (M₂ : TM0.Machine Symbol (Fin (q₂+1))) (b A B : Bits) (time space : ℕ)
    (h : Runs M₂ b B time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) ⟨some (.second default),default,state [] [] [] b.reverse A.reverse [] []⟩
      ⟨some (.pack default),default,state [] [] [] [] A.reverse B.reverse []⟩
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget b.length time) := by
  refine lift M₁ M₂ Slot.second (fun _ _ h=>Slot.second.inj h) Label.second (.pack default) getSecond putSecond
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M₂) (fun _=>rfl)
    default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M₂ b B time space h) ?_ ?_ ?_
  · intro k; cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot]
  · intro k; cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
  · intro j hj
    cases j with
    | second k => exact (hj k rfl).elim
    | raw => rfl
    | frame k => cases k <;> rfl
    | first k => cases k <;> rfl
    | pack k => cases k with | frame k => cases k <;> rfl | _ => rfl

theorem pack_call {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
    (M₂ : TM0.Machine Symbol (Fin (q₂+1))) (A B : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) ⟨some (.pack default),default,state [] [] [] [] A.reverse B.reverse []⟩
      ⟨some .done,default,state [] [] [] [] [] [] (framed A++B).reverse⟩
      (PaidFramedPairPack.budget A B) := by
  refine lift M₁ M₂ packCode packCode_inj Label.pack .done getPack putPack
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFramedPairPack.program (fun _=>rfl)
    default _ _ _ _ default default _ (PaidFramedPairPack.source_exec A B) ?_ ?_ ?_
  · intro k; cases k with | frame k => cases k <;> rfl | _ => rfl
  · intro k; cases k with
    | frame k => cases k <;> simp [packCode,state,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot]
    | _ => simp [packCode,state,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot]
  · intro j hj
    cases j with
    | raw => rfl
    | frame k => cases k <;> rfl
    | first k => cases k <;> first | exact (hj .left rfl).elim | rfl
    | second k => cases k <;> first | exact (hj .right rfl).elim | rfl
    | pack k => cases k with
      | frame k => cases k <;> rfl
      | _ => first | exact (hj .output rfl).elim | rfl

/-- Both producer calls and the physical output framing belong to this same
finite-control execution; the child time and space witnesses are actual Runs. -/
theorem source_exec {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
    (M₂ : TM0.Machine Symbol (Fin (q₂+1))) (a b A B : Bits)
    (time₁ space₁ time₂ space₂ : ℕ)
    (h₁ : Runs M₁ a A time₁ space₁) (h₂ : Runs M₂ b B time₂ space₂) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) (initial a b)
      ⟨none,default,finalState A B⟩ (budget a b A B time₁ time₂) := by
  have e0 := start_call M₁ M₂ (input a b)
  have e1 := extract_call M₁ M₂ a b
  have e2 := tail_call M₁ M₂ a b
  have e3 := first_call M₁ M₂ a b A time₁ space₁ h₁
  have e4 := second_call M₁ M₂ b A B time₂ space₂ h₂
  have e5 := pack_call M₁ M₂ A B
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M₁ M₂) ⟨some .done,default,state [] [] [] [] [] [] (framed A++B).reverse⟩
      ⟨none,default,state [] [] [] [] [] [] (framed A++B).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
  have hf : state [] [] [] [] [] [] (framed A++B).reverse = finalState A B := by
    funext j
    cases j with
    | raw => simp [state,finalState,outputSlot]
    | frame k => cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,finalState,outputSlot]
    | first k => cases k <;> simp [state,finalState,outputSlot]
    | second k => cases k <;> simp [state,finalState,outputSlot]
    | pack k => cases k with
      | frame k => cases k <;> simp [state,finalState,outputSlot,PaidFramedPairPack.outputSlot]
      | _ => simp [state,finalState,outputSlot,PaidFramedPairPack.outputSlot,output]
  have e := ((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6)
  rw [hf] at e
  simpa [initial,input,budget,Nat.add_assoc] using e

theorem final_output (A B : Bits) : finalState A B outputSlot = (framed A++B).reverse := by
  simp [finalState,outputSlot,output]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairProducer
