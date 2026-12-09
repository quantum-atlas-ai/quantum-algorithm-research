import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRetainedIndexedScore
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScoredRecordSelectionResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! One actual incumbent update. The old record is parsed and rebuilt from
its real payload/score banks. The original current word feeds the actual score
producer; both resulting record tapes feed actual strict record selection. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordUpdate
inductive Slot where
 | record (k : PaidScoredRecordInput.Slot) | retained (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | pack (k : PaidFramedPairPack.Slot) | select (k : PaidBinaryMachineCall.Slot)
 deriving DecidableEq,Fintype
inductive Label (qR qS : ℕ) where
 | record (l : PaidScoredRecordInput.Label) | bridge (l : Fin 1)
 | retained (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qR) | pack (l : PaidFramedPairPack.Label)
 | select (l : PaidBinaryMachineCall.Label qS) | done
 deriving DecidableEq,Fintype
instance (qR qS : ℕ) : Inhabited (Label qR qS) := ⟨.record default⟩
abbrev Local := PaidScoredRecordInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidFramedPairPack.Local × PaidBinaryMachineCall.Local
abbrev Config (qR qS : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qR qS) Local
abbrev rawSlot : Slot := .record PaidScoredRecordInput.rawSlot
abbrev outputSlot : Slot := .select PaidBinaryMachineCall.outputSlot

def getRecord (v : Local) := v.1
def putRecord (v : Local) (w : PaidScoredRecordInput.Local) : Local := (w,v.2)
def getRetained (v : Local) := v.2.1
def putRetained (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w,v.2.2)
def getPack (v : Local) := v.2.2.1
def putPack (v : Local) (w : PaidFramedPairPack.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getSelect (v : Local) := v.2.2.2
def putSelect (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def bridgeCode : Fin 2→Slot | 0=>.record PaidScoredRecordInput.readerSlot | _=>.retained .raw
def packCode : PaidFramedPairPack.Slot→Slot
 | .left=>.record PaidScoredRecordInput.payloadSlot | .right=>.record PaidScoredRecordInput.scoreSlot | k=>.pack k
def selectCode : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.pack PaidFramedPairPack.outputSlot
 | .handoff .second=>.retained Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | k=>.select k

def program {qR qS : ℕ} (R : TM0.Machine Symbol (Fin (qR+1))) (S : TM0.Machine Symbol (Fin (qS+1))) :
 Label qR qS→TM2.Stmt (fun _ : Slot=>Bool) (Label qR qS) Local
 | .record l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.record Label.record (.bridge 0) getRecord putRecord (PaidScoredRecordInput.program l)
 | .bridge l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bridgeCode Label.bridge (.retained default) getPack putPack (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .retained l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.retained Label.retained (.pack default) getRetained putRetained (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program R l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.select default) getPack putPack (PaidFramedPairPack.program l)
 | .select l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt selectCode Label.select .done getSelect putSelect (PaidBinaryMachineCall.program S l)
 | .done=>.load (fun _=>default) .halt

def state (raw reader payload score retRaw current old out : Bits) : Slot→Bits
 | .record k=>PaidScoredRecordInput.state raw reader payload [] score k
 | .retained k=>Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state retRaw [] [] [] [] current k
 | .pack k=>PaidFramedPairPack.state [] [] [] old k
 | .select k=>PaidBinaryMachineCall.state [] [] [] out k
def input (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (current : Bits) := framed u++(RedundantGridTable.encode x++current)
def initial {qR qS : ℕ} (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (current : Bits) : Config qR qS :=
 TM2.init rawSlot (input u x current).reverse
def finalState (out : Bits) : Slot→Bits := Function.update (fun _=>[]) outputSlot out.reverse
def budget (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (current currentRecord : Bits) (retTime selTime : ℕ) :=
 PaidScoredRecordInput.budget u x current+20*(1+current.length)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget current.length retTime+PaidFramedPairPack.budget u (RedundantGridTable.encode x)+
 PaidBinaryMachineCall.budget (framed u++RedundantGridTable.encode x) currentRecord selTime+1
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

private theorem lift {qR qS : ℕ} {K Λ σ : Type} [DecidableEq K]
    (U : TM0.Machine Symbol (Fin (qR+1))) (V : TM0.Machine Symbol (Fin (qS+1)))
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label qR qS) (ret : Label qR qS)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program U V (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U V) ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M (program U V) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc



private theorem bridgeCode_inj : Function.Injective bridgeCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [bridgeCode]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]
private theorem selectCode_inj : Function.Injective selectCode := by
 intro a b h
 cases a with
 | handoff a=>cases b with
   | handoff b=>cases a <;> cases b <;> simp_all [selectCode]
   | call b=>cases a <;> cases b <;> simp_all [selectCode]
 | call a=>cases b with
   | handoff b=>cases a <;> cases b <;> simp_all [selectCode]
   | call b=>cases a <;> cases b <;> simp_all [selectCode]

attribute [local simp] PaidScoredRecordInput.state FramedTake.store Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state PaidFramedPairPack.state PaidBinaryMachineCall.state

theorem source_exec {qR qS : ℕ} (R : TM0.Machine Symbol (Fin (qR+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (current currentRecord out : Bits) (retTime selTime : ℕ)
 (hR : Runs R current currentRecord retTime retTime)
 (hS : Runs S ((framed u++RedundantGridTable.encode x)++currentRecord) out selTime selTime) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R S) (initial u x current) ⟨none,default,finalState out⟩
 (budget u x current currentRecord retTime selTime) := by
 have e0:=lift R S Slot.record (fun _ _ h=>Slot.record.inj h) Label.record (.bridge 0) getRecord putRecord
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidScoredRecordInput.program (fun _=>rfl)
  default (state (input u x current).reverse [] [] [] [] [] [] [])
  (state [] current u.reverse (RedundantGridTable.encode x).reverse [] [] [] []) _ _ _ _ _
  (PaidScoredRecordInput.source_exec u x current)
  (by intro k;cases k with
   | frame k=>cases k <;> simp [state,PaidScoredRecordInput.rawSlot]
   | _=>simp [state,input,PaidScoredRecordInput.input,PaidScoredRecordInput.rawSlot])
  (by intro k;cases k with
   | frame k=>cases k <;> rfl
   | _=>rfl)
  (by intro j hj;cases j with
   | record k=>exact(hj k rfl).elim
   | retained k=>cases k <;> rfl
   | pack k=>cases k <;> rfl
   | select k=>cases k <;> rfl)
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run current [] (getPack default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock current [] (getPack default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e1:=lift R S bridgeCode bridgeCode_inj Label.bridge (.retained default) getPack putPack
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default (state [] current u.reverse (RedundantGridTable.encode x).reverse [] [] [] [])
  (state [] [] u.reverse (RedundantGridTable.encode x).reverse current.reverse [] [] []) _ _ _ _ (20*(1+current.length)^2)
  ⟨current.length+1,hr,hc.le.trans (by nlinarith)⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j with
   | record k=>cases k with
     | frame k=>cases k <;> first | rfl | exact(hj 0 rfl).elim
     | _=>rfl
   | retained k=>cases k <;> first | rfl | exact(hj 1 rfl).elim
   | _=>rfl)
 have e2:=lift R S Slot.retained (fun _ _ h=>Slot.retained.inj h) Label.retained (.pack default) getRetained putRetained
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program R) (fun _=>rfl)
  default (state [] [] u.reverse (RedundantGridTable.encode x).reverse current.reverse [] [] [])
  (state [] [] u.reverse (RedundantGridTable.encode x).reverse [] currentRecord.reverse [] []) _ _ _ _ _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec R current currentRecord retTime retTime hR)
  (by intro k;cases k <;> simp [state]) (by intro k;cases k <;> simp [state])
  (by intro j hj;cases j with
   | retained k=>exact(hj k rfl).elim
   | record k=>cases k <;> rfl
   | _=>rfl)
 have e3:=lift R S packCode packCode_inj Label.pack (.select default) getPack putPack
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFramedPairPack.program (fun _=>rfl)
  default (state [] [] u.reverse (RedundantGridTable.encode x).reverse [] currentRecord.reverse [] [])
  (state [] [] [] [] [] currentRecord.reverse (framed u++RedundantGridTable.encode x).reverse []) _ _ _ _ _
  (PaidFramedPairPack.source_exec u (RedundantGridTable.encode x))
  (by intro k;cases k with
   | frame k=>cases k <;> rfl
   | _=>rfl)
  (by intro k;cases k with
   | frame k=>cases k <;> simp [state,packCode,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot]
   | _=>simp [state,packCode,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot])
  (by intro j hj;cases j with
   | record k=>cases k with
     | frame k=>cases k <;> first | rfl | exact(hj .left rfl).elim
     | score=>exact(hj .right rfl).elim
     | _=>rfl
   | pack k=>cases k with
     | frame k=>cases k <;> rfl
     | _=>first | rfl | exact(hj .output rfl).elim
   | _=>rfl)
 have e4:=lift R S selectCode selectCode_inj Label.select .done getSelect putSelect
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program S) (fun _=>rfl)
  default (state [] [] [] [] [] currentRecord.reverse (framed u++RedundantGridTable.encode x).reverse [])
  (state [] [] [] [] [] [] [] out.reverse) _ _ _ _ _
  (PaidBinaryMachineCall.source_exec S (framed u++RedundantGridTable.encode x) currentRecord out selTime selTime hS)
  (by intro k;cases k with
   | handoff k=>cases k <;> rfl
   | call k=>cases k <;> rfl)
  (by intro k;cases k with
   | handoff k=>cases k <;> rfl
   | call k=>cases k <;> rfl)
  (by intro j hj;cases j with
   | retained k=>cases k <;> first | rfl | exact(hj (.handoff .second) rfl).elim
   | pack k=>cases k with
     | frame k=>cases k <;> rfl
     | _=>first | rfl | exact(hj (.handoff .first) rfl).elim
   | select k=>cases k with
     | handoff k=>cases k <;> rfl
     | call k=>cases k <;> first | rfl | exact(hj (.call .output) rfl).elim
   | _=>rfl)
 have hi : (initial (qR:=qR) (qS:=qS) u x current)=⟨some default,default,state (input u x current).reverse [] [] [] [] [] [] []⟩ := by
  unfold initial TM2.init
  congr 1
  funext j
  cases j with
  | record k=>cases k with
    | frame k=>cases k <;> simp [state,rawSlot,PaidScoredRecordInput.rawSlot]
    | _=>simp [state,rawSlot,PaidScoredRecordInput.rawSlot]
  | retained k=>cases k <;> simp [state,rawSlot]
  | pack k=>cases k with
    | frame k=>cases k <;> simp [state,rawSlot]
    | _=>simp [state,rawSlot]
  | select k=>cases k with
    | handoff k=>cases k <;> simp [state,rawSlot]
    | call k=>cases k <;> simp [state,rawSlot]
 have hf : state [] [] [] [] [] [] [] out.reverse=finalState out := by
  funext j
  cases j with
  | record k=>cases k with
    | frame k=>cases k <;> simp [state,finalState,outputSlot,PaidBinaryMachineCall.outputSlot]
    | _=>simp [state,finalState,outputSlot,PaidBinaryMachineCall.outputSlot]
  | retained k=>cases k <;> simp [state,finalState,outputSlot,PaidBinaryMachineCall.outputSlot]
  | pack k=>cases k with
    | frame k=>cases k <;> simp [state,finalState,outputSlot,PaidBinaryMachineCall.outputSlot]
    | _=>simp [state,finalState,outputSlot,PaidBinaryMachineCall.outputSlot]
  | select k=>cases k with
    | handoff k=>cases k <;> simp [state,finalState,outputSlot,PaidBinaryMachineCall.outputSlot]
    | call k=>cases k <;> simp [state,finalState,outputSlot,PaidBinaryMachineCall.outputSlot]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R S) ⟨some .done,default,state [] [] [] [] [] [] [] out.reverse⟩
  ⟨none,default,state [] [] [] [] [] [] [] out.reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans ed
 rw [hi]
 rw [hf] at ee
 exact ee

private def rawFee (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (word cur out : Bits) (rt st : ℕ) :=
 (1+(input u x word).length)^2+budget u x word cur rt st+(1+out.length)^2

private theorem raw_machine {qR qS : ℕ} (R : TM0.Machine Symbol (Fin (qR+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) :
 ∃ (states : ℕ) (M : TM0.Machine Symbol (Fin (states+1))) (coef : ℕ),0<coef ∧
 ∀ (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (word cur out : Bits) (rt st : ℕ),
 Runs R word cur rt rt→Runs S ((framed u++RedundantGridTable.encode x)++cur) out st st→
 Runs M (input u x word) out (coef*rawFee u x word cur out rt st) (coef*rawFee u x word cur out rt st) := by
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program R S) rawSlot outputSlot
 refine ⟨states,M,coef,hcoef,?_⟩
 intro u x word cur out rt st hR hS
 obtain ⟨ticks,hr,hcost⟩:=source_exec R S u x word cur out rt st hR hS
 have h:=hM (input u x word) out ticks default hr
 have hf : (1+(input u x word).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program R S) ticks (TM2.init rawSlot (input u x word).reverse)+(1+out.length)^2≤rawFee u x word cur out rt st := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program R S) ticks (TM2.init rawSlot (input u x word).reverse)≤budget u x word cur rt st at hcost
  unfold rawFee
  omega
 exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

structure Constants where
 indexed : PaidRetainedIndexedScore.Constants
 CIS : ℕ
 ScoreCoef : ℕ
 RetCoef : ℕ
 SelectCoef : ℕ

def currentInput (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix) :=
 IndexedScoreResources.input A b k i.1 i.2.1 i.2.2

def outputWord (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ) (i : PellRationalSelection.Triple k)
 (b : Bool) (A : MatrixCodec.Matrix) :=
 PaidScoredRecordSelection.selected
  (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (RedundantPellSelection.scores k A (i,b))<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x))
  u (currentInput k i b A) x (RedundantPellSelection.scores k A (i,b))

def currentWidth (n q : ℕ) := PaidRetainedIndexedScore.outputWidth n q
def comboWidth (n q : ℕ) := n+currentWidth n q
def retTime (P : Constants) (n q : ℕ) := P.RetCoef*PaidRetainedIndexedScore.sizeBudget P.indexed P.CIS P.ScoreCoef n q
def selTime (P : Constants) (n q : ℕ) := P.SelectCoef*(1+comboWidth n q)^24
def sourceSize (P : Constants) (n q : ℕ) :=
 200000*(1+n)^3+20*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (retTime P n q)+
 100*(1+comboWidth n q)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (comboWidth n q) (selTime P n q)+2
def sizeBudget (P : Constants) (n q : ℕ) := (1+n)^2+sourceSize P n q+(1+comboWidth n q)^2

theorem retained_budget_mono (P : PaidRetainedIndexedScore.Constants) (CIS ScoreCoef q : ℕ)
 {m n : ℕ} (hmn : m≤n) :
 PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef m q≤PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef n q := by
 unfold PaidRetainedIndexedScore.sizeBudget PaidRetainedIndexedScore.sourceSize
  PaidRetainedIndexedScore.outputWidth PaidFramedPairPack.sizeBudget IndexedScoreResources.outputWidth
  IndexedScoreResources.sizeBudget IndexedScoreResources.sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  PaidSquaredScoreResources.inputBudget PaidSquaredScoreResources.entryBound PaidSquaredScoreResources.partialBound
  PaidEntryFromCoordinates.inputBudget PaidFractionSubtraction.inputBudget PaidEntryFromDifferences.inputBudget
  PaidFractionAdditionFromCodecs.inputBudget
 gcongr
 unfold IndexedScoreResources.outputWidth
 omega

theorem input_lengths (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (current : Bits) :
 let n:=(input u x current).length
 current.length≤n ∧ u.length+(RedundantGridTable.encode x).length≤n ∧
 (framed u++RedundantGridTable.encode x).length≤n := by
 simp only [input,framed,List.length_append]
 omega

theorem budget_bound (P : Constants) (q : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (current currentRecord : Bits)
 (hc : currentRecord.length≤currentWidth (input u x current).length q) :
 budget u x current currentRecord (retTime P (input u x current).length q) (selTime P (input u x current).length q)≤
 sourceSize P (input u x current).length q := by
 let n:=(input u x current).length
 change currentRecord.length≤currentWidth n q at hc
 obtain ⟨hcur,hux,hold⟩:=input_lengths u x current
 have hcombo : (framed u++RedundantGridTable.encode x).length+currentRecord.length≤comboWidth n q := by
  unfold comboWidth
  omega
 have hprefix : PaidScoredRecordInput.budget u x current=100000*(1+n)^3 := rfl
 have hbridge:=Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left hcur 1) 2)
 change 20*(1+current.length)^2≤20*(1+n)^2 at hbridge
 have hret : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget current.length (retTime P n q)≤Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (retTime P n q) := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have hpack : PaidFramedPairPack.budget u (RedundantGridTable.encode x)≤100000*(1+n)^3 := by
  unfold PaidFramedPairPack.budget
  exact Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left (show 1+u.length+(RedundantGridTable.encode x).length≤1+n by omega) 3)
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (framed u++RedundantGridTable.encode x).reverse currentRecord.reverse
  (L:=comboWidth n q) (by simp only [List.length_reverse];omega)
  (by simp only [List.length_reverse];omega)
 have hsel : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget ((framed u++RedundantGridTable.encode x).length+currentRecord.length)
  (selTime P n q)≤Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (comboWidth n q) (selTime P n q) := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 unfold budget PaidBinaryMachineCall.budget sourceSize
 change PaidScoredRecordInput.budget u x current+20*(1+current.length)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget current.length (retTime P n q)+PaidFramedPairPack.budget u (RedundantGridTable.encode x)+
  (PaidFractionMultiplicationAdditionHandoff.handoffBudget (framed u++RedundantGridTable.encode x).reverse currentRecord.reverse+
   Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget ((framed u++RedundantGridTable.encode x).length+currentRecord.length) (selTime P n q)+1)+1≤
  200000*(1+n)^3+20*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (retTime P n q)+
  100*(1+comboWidth n q)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (comboWidth n q) (selTime P n q)+2
 omega

theorem current_record_length (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix)
 {n : ℕ} (hn : (currentInput k i b A).length≤n) :
 (PaidRetainedIndexedScore.outputWord k i b A).length≤currentWidth n (PellGateParameters.denominator k) := by
 have h:=PaidRetainedIndexedScore.output_length_bound (currentInput k i b A)
  (PaidRetainedIndexedScore.score k i b A) (PellGateParameters.denominator k)
  (PaidRetainedIndexedScore.score_length A k i b)
 have hm : currentWidth (currentInput k i b A).length (PellGateParameters.denominator k)≤
  currentWidth n (PellGateParameters.denominator k) := by
  unfold currentWidth PaidRetainedIndexedScore.outputWidth IndexedScoreResources.outputWidth
  omega
 exact h.trans hm

theorem output_length (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ) (i : PellRationalSelection.Triple k)
 (b : Bool) (A : MatrixCodec.Matrix) :
 (outputWord u x k i b A).length≤comboWidth (input u x (currentInput k i b A)).length (PellGateParameters.denominator k) := by
 obtain ⟨hcur,_,hold⟩:=input_lengths u x (currentInput k i b A)
 have hc:=current_record_length k i b A hcur
 have hs:=ScoredRecordSelectionResources.selected_length u (currentInput k i b A) x
  (RedundantPellSelection.scores k A (i,b))
  (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (RedundantPellSelection.scores k A (i,b))<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x))
 have hRecord : framed (currentInput k i b A)++RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b))=
  PaidRetainedIndexedScore.outputWord k i b A := rfl
 have hInput : PaidScoredRecordSelection.input u (currentInput k i b A) x (RedundantPellSelection.scores k A (i,b))=
  (framed u++RedundantGridTable.encode x)++PaidRetainedIndexedScore.outputWord k i b A := by
  change (framed u++RedundantGridTable.encode x)++(framed (currentInput k i b A)++
   RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b)))=_
  rw [hRecord]
 have hOut : outputWord u x k i b A=PaidScoredRecordSelection.selected
  (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (RedundantPellSelection.scores k A (i,b))<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x))
  u (currentInput k i b A) x (RedundantPellSelection.scores k A (i,b)) := rfl
 rw [hOut]
 rw [hInput,List.length_append] at hs
 exact hs.trans (Nat.add_le_add hold hc)

private theorem bounded_select {qS : ℕ} (S : TM0.Machine Symbol (Fin (qS+1))) (C : ℕ)
 (hS : ∀ (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
  Runs S ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y))
  (PaidScoredRecordSelection.selected (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)) u v x y)
  (C*(1+((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).length)^24)
  (C*(1+((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).length)^24))
 (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (W : ℕ)
 (hW : ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).length≤W) :
 Runs S ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y))
  (PaidScoredRecordSelection.selected (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)) u v x y)
  (C*(1+W)^24) (C*(1+W)^24) := by
 have hfee:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_left hW 1) 24)
 exact runs_mono (hS u v x y) hfee hfee

/-- No current score, copied word, header or subroutine execution is provided.
The old record and original current input drive the same fixed actual machine. -/
theorem raw_update :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix)
 (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (input u x (currentInput k i b A)) (outputWord u x k i b A)
 (coef*sizeBudget P (input u x (currentInput k i b A)).length (PellGateParameters.denominator k))
 (coef*sizeBudget P (input u x (currentInput k i b A)).length (PellGateParameters.denominator k)) := by
 obtain ⟨qR,P0,CIS,ScoreCoef,RetCoef,R,hCIS,hScore,hRet,hR⟩:=PaidRetainedIndexedScore.raw_scored_input
 obtain ⟨qS,SelectCoef,S,hSelect,hS⟩:=ScoredRecordSelectionResources.raw_select
 obtain ⟨states,M,coef,hcoef,hM⟩:=raw_machine R S
 let P : Constants:=⟨P0,CIS,ScoreCoef,RetCoef,SelectCoef⟩
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k i b A u x
 let word:=currentInput k i b A
 let n:=(input u x word).length
 let q:=PellGateParameters.denominator k
 let cur:=PaidRetainedIndexedScore.outputWord k i b A
 let out:=outputWord u x k i b A
 obtain ⟨hcur,_,hold⟩:=input_lengths u x word
 have hc : cur.length≤currentWidth n q:=current_record_length k i b A hcur
 have hr0:=hR k i b A
 have hrt : RetCoef*PaidRetainedIndexedScore.sizeBudget P0 CIS ScoreCoef word.length q≤retTime P n q :=
  Nat.mul_le_mul_left RetCoef (retained_budget_mono P0 CIS ScoreCoef q hcur)
 have hr : Runs R word cur (retTime P n q) (retTime P n q):=runs_mono hr0 hrt hrt
 have hcombo : ((framed u++RedundantGridTable.encode x)++cur).length≤comboWidth n q := by
  simp only [List.length_append] at hold ⊢
  unfold comboWidth
  omega
 have hs : Runs S ((framed u++RedundantGridTable.encode x)++cur) out (selTime P n q) (selTime P n q) :=
  bounded_select S SelectCoef hS u word x (RedundantPellSelection.scores k A (i,b)) (comboWidth n q) hcombo
 have hh:=hM u x word cur out (retTime P n q) (selTime P n q) hr hs
 have hb:=budget_bound P q u x word cur hc
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length u x k i b A) 1) 2
 have hfee : rawFee u x word cur out (retTime P n q) (selTime P n q)≤ sizeBudget P n q := by
  change budget u x word cur (retTime P n q) (selTime P n q)≤ sourceSize P n q at hb
  change (1+out.length)^2≤(1+comboWidth n q)^2 at ho
  unfold rawFee sizeBudget
  change (1+n)^2+_+(1+out.length)^2≤(1+n)^2+sourceSize P n q+(1+comboWidth n q)^2
  omega
 have final := runs_mono hh (Nat.mul_le_mul_left coef hfee) (Nat.mul_le_mul_left coef hfee)
 simpa only [word,n,q,out] using final

def indexedInput (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k) :=
 currentInput k i.1 i.2 A

theorem output_scanStep (k : ℕ) (A : MatrixCodec.Matrix) (inc cur : PellRationalSelection.Index k) :
 outputWord (indexedInput k A inc) (RedundantPellSelection.scores k A inc) k cur.1 cur.2 A=
 PaidScoredRecordSelection.record (indexedInput k A (RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc cur))
  (RedundantPellSelection.scores k A (RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc cur)) := by
 rcases inc with ⟨it,ib⟩
 rcases cur with ⟨ct,cb⟩
 exact ScoredRecordSelectionResources.selected_record (indexedInput k A) (RedundantPellSelection.scores k A) (it,ib) (ct,cb)

/-- The same actual machine implements the original scanStep on original
indices. The incumbent score is its cached record field; the current score is
computed inside this update. Equal rational scores preserve the incumbent. -/
theorem raw_scanStep :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (inc cur : PellRationalSelection.Index k),
 Runs M ((framed (indexedInput k A inc)++RedundantGridTable.encode (RedundantPellSelection.scores k A inc))++
  indexedInput k A cur)
 (let chosen:=RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc cur
  framed (indexedInput k A chosen)++RedundantGridTable.encode (RedundantPellSelection.scores k A chosen))
 (coef*sizeBudget P (((framed (indexedInput k A inc)++RedundantGridTable.encode (RedundantPellSelection.scores k A inc))++
  indexedInput k A cur).length) (PellGateParameters.denominator k))
 (coef*sizeBudget P (((framed (indexedInput k A inc)++RedundantGridTable.encode (RedundantPellSelection.scores k A inc))++
  indexedInput k A cur).length) (PellGateParameters.denominator k)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_update
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k A inc cur
 rcases inc with ⟨it,ib⟩
 rcases cur with ⟨ct,cb⟩
 have h:=hM k ct cb A (indexedInput k A (it,ib)) (RedundantPellSelection.scores k A (it,ib))
 rw [output_scanStep k A (it,ib) (ct,cb)] at h
 simpa only [input,PaidScoredRecordSelection.record,List.append_assoc,indexedInput] using h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordUpdate
