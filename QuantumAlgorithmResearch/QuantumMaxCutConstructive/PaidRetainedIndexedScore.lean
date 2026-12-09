import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndexedScoreResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Preserve the actual original indexed-score word alongside its real score.
A paid word copy feeds the actual score machine; its result and the retained
original word feed actual length framing. No copy, score or header is supplied.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRetainedIndexedScore
inductive Slot where
 | copy (k : PaidWordCopy.Slot) | call (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | pack (k : PaidFramedPairPack.Slot)
 deriving DecidableEq,Fintype
inductive Label (q : ℕ) where
 | copy (l : PaidWordCopy.Label) | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q)
 | pack (l : PaidFramedPairPack.Label) | done
 deriving DecidableEq,Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.copy default⟩
abbrev Local := PaidWordCopy.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidFramedPairPack.Local
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q) Local
abbrev rawSlot : Slot := .copy PaidWordCopy.sourceSlot
abbrev outputSlot : Slot := .pack PaidFramedPairPack.outputSlot
abbrev Constants := IndexedScoreResources.Constants
def getCopy (v : Local) := v.1
def putCopy (v : Local) (w : PaidWordCopy.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2.1
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w,v.2.2)
def getPack (v : Local) := v.2.2
def putPack (v : Local) (w : PaidFramedPairPack.Local) : Local := (v.1,v.2.1,w)
def callCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.copy PaidWordCopy.outputSlot | k=>.call k
def packCode : PaidFramedPairPack.Slot→Slot
 | .left=>.copy PaidWordCopy.sourceSlot | .right=>.call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | k=>.pack k

def program {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) : Label q→TM2.Stmt (fun _ : Slot=>Bool) (Label q) Local
 | .copy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.copy Label.copy (.call default) getCopy putCopy (PaidWordCopy.program l)
 | .call l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt callCode Label.call (.pack default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getPack putPack (PaidFramedPairPack.program l)
 | .done=>.load (fun _=>default) .halt

def state (source copy score out : Bits) : Slot→Bits
 | .copy .source=>source | .copy .output=>copy | .call .output=>score | .pack .output=>out | _=>[]
def initial {q : ℕ} (word : Bits) : Config q := TM2.init rawSlot word.reverse
def finalState (word score : Bits) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (framed word++score).reverse
def budget (word score : Bits) (time : ℕ) :=
 PaidWordCopy.budget word+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time+PaidFramedPairPack.budget word score+1

def input := IndexedScoreResources.input
def score (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix) :=
 RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b))
def outputWord (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix) :=
 framed (input A b k i.1 i.2.1 i.2.2)++score k i b A

def sourceSize (P : Constants) (CIS ScoreCoef L q : ℕ) :=
 100*(1+L)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L (ScoreCoef*IndexedScoreResources.sizeBudget P CIS L q)+
 PaidFramedPairPack.sizeBudget L (IndexedScoreResources.outputWidth L q)+1
def outputWidth (L q : ℕ) := 3*L+1+IndexedScoreResources.outputWidth L q
def sizeBudget (P : Constants) (CIS ScoreCoef L q : ℕ) :=
 (1+L)^2+sourceSize P CIS ScoreCoef L q+(1+outputWidth L q)^2
abbrev qBudget := sizeBudget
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

private theorem lift {q : ℕ} {K Λ σ : Type} [DecidableEq K]
    (R : TM0.Machine Symbol (Fin (q+1)))
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label q) (ret : Label q)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program R (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R) ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M (program R) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc



private theorem callCode_inj : Function.Injective callCode := by
 intro a b h; cases a <;> cases b <;> simp_all [callCode]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h; cases a <;> cases b <;> simp_all [packCode]

theorem source_exec {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (word result : Bits) (time space : ℕ) (h : Runs M word result time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial word) ⟨none,default,finalState word result⟩ (budget word result time) := by
 have e0:=lift M Slot.copy (fun _ _ h=>Slot.copy.inj h) Label.copy (.call default) getCopy putCopy
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default (state word.reverse [] [] []) (state word.reverse word.reverse [] []) _ _ _ _ _
  (PaidWordCopy.source_exec word)
  (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl)
  (by intro j hj; cases j with
   | copy k=>exact (hj k rfl).elim
   | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl)
 have e1:=lift M callCode callCode_inj Label.call (.pack default) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _=>rfl)
  default (state word.reverse word.reverse [] []) (state word.reverse [] result.reverse []) _ _ _ _ _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M word result time space h)
  (by intro k; cases k <;> simp [callCode,state])
  (by intro k; cases k <;> simp [callCode,state])
  (by intro j hj; cases j with
   | copy k=>cases k <;> first | rfl | exact (hj .raw rfl).elim
   | call k=>cases k <;> first | rfl | exact (hj .output rfl).elim
   | pack k=>cases k <;> rfl)
 have e2:=lift M packCode packCode_inj Label.pack .done getPack putPack
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFramedPairPack.program (fun _=>rfl)
  default (state word.reverse [] result.reverse []) (state [] [] [] (framed word++result).reverse) _ _ _ _ _
  (PaidFramedPairPack.source_exec word result)
  (by intro k; cases k with
   | frame k=>cases k <;> rfl
   | _=>rfl)
  (by intro k; cases k with
   | frame k=>cases k <;> simp [packCode,state,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot]
   | _=>simp [packCode,state,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot])
  (by intro j hj; cases j with
   | copy k=>cases k <;> first | rfl | exact (hj .left rfl).elim
   | call k=>cases k <;> first | rfl | exact (hj .right rfl).elim
   | pack k=>cases k with
     | frame k=>cases k <;> rfl
     | _=>first | rfl | exact (hj .output rfl).elim)
 have hi : initial (q:=q) word=⟨some (.copy default),default,state word.reverse [] [] []⟩ := by
  unfold initial TM2.init
  congr 1
  funext j
  cases j with
  | copy k=>cases k <;> simp [state,rawSlot,PaidWordCopy.sourceSlot]
  | call k=>cases k <;> simp [state,rawSlot]
  | pack k=>cases k with
    | frame k=>cases k <;> simp [state,rawSlot]
    | _=>simp [state,rawSlot]
 have hf : state [] [] [] (framed word++result).reverse=finalState word result := by
  funext j
  cases j with
  | copy k=>cases k <;> simp [state,finalState,outputSlot,PaidFramedPairPack.outputSlot]
  | call k=>cases k <;> simp [state,finalState,outputSlot,PaidFramedPairPack.outputSlot]
  | pack k=>cases k with
    | frame k=>cases k <;> simp [state,finalState,outputSlot,PaidFramedPairPack.outputSlot]
    | _=>simp [state,finalState,outputSlot,PaidFramedPairPack.outputSlot]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state [] [] [] (framed word++result).reverse⟩
  ⟨none,default,state [] [] [] (framed word++result).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=((e0.trans e1).trans e2).trans ed
 rw [hi]
 rw [hf] at ee
 exact ee

theorem output (word result : Bits) : finalState word result outputSlot=(framed word++result).reverse := by
 simp [finalState]

theorem score_length (A : MatrixCodec.Matrix) (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) :
 (score k i b A).length≤IndexedScoreResources.outputWidth (input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k) := by
 have ho:=PaidSquaredScoreResources.output_length_bound
  (IndexedScoreResources.target_bound A (PaidIndexedSignedMatrix.input b k i.1 i.2.1 i.2.2))
  (IndexedScoreResources.candidate_bound k i b)
 rw [PaidSquaredScore.output,List.length_reverse] at ho
 exact ho

theorem budget_bound (P : Constants) (CIS ScoreCoef q : ℕ) (word result : Bits)
 (hr : result.length≤IndexedScoreResources.outputWidth word.length q) :
 budget word result (ScoreCoef*IndexedScoreResources.sizeBudget P CIS word.length q)≤
 sourceSize P CIS ScoreCoef word.length q := by
 have hc:=PaidWordCopy.budget_bound word
 have hp:=PaidFramedPairPack.budget_bound_lengths (left:=word) (right:=result) le_rfl hr
 unfold budget sourceSize
 omega

theorem output_length_bound (word result : Bits) (q : ℕ)
 (hr : result.length≤IndexedScoreResources.outputWidth word.length q) :
 (framed word++result).length≤outputWidth word.length q := by
 have hf:=PaidFramedPairPack.framed_length_bound word
 simp only [List.length_append,outputWidth]
 omega

private theorem raw_bound (P : Constants) (CIS ScoreCoef q : ℕ) (word result : Bits)
 (hr : result.length≤IndexedScoreResources.outputWidth word.length q) :
 (1+word.length)^2+budget word result (ScoreCoef*IndexedScoreResources.sizeBudget P CIS word.length q)+
 (1+(framed word++result).length)^2≤ sizeBudget P CIS ScoreCoef word.length q := by
 have hb:=budget_bound P CIS ScoreCoef q word result hr
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length_bound word result q hr) 1) 2
 unfold sizeBudget
 omega

/-- Retain the sole actual original input together with its computed original
score. The runtime machine supplies neither a copy nor a framing header. -/
theorem raw_scored_input :
 ∃ (states : ℕ) (P : Constants) (CIS ScoreCoef coef : ℕ)
  (M : TM0.Machine Symbol (Fin (states+1))),0<CIS ∧ 0<ScoreCoef ∧ 0<coef ∧
 ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix),
 Runs M (input A b k i.1 i.2.1 i.2.2) (outputWord k i b A)
 (coef*sizeBudget P CIS ScoreCoef (input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k))
 (coef*sizeBudget P CIS ScoreCoef (input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k)) := by
 obtain ⟨qS,P,CIS,ScoreCoef,S,hCIS,hScoreCoef,hS⟩:=IndexedScoreResources.raw_indexed_score
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program S) rawSlot outputSlot
 refine ⟨states,P,CIS,ScoreCoef,coef,M,hCIS,hScoreCoef,hcoef,?_⟩
 intro k i b A
 let word:=input A b k i.1 i.2.1 i.2.2
 let result:=score k i b A
 let q:=PellGateParameters.denominator k
 let time:=ScoreCoef*IndexedScoreResources.sizeBudget P CIS word.length q
 have he:=source_exec S word result time time (hS k i b A)
 obtain ⟨ticks,hr,hcost⟩:=he
 have hh:=hM word (framed word++result) ticks default hr
 have hl : result.length≤IndexedScoreResources.outputWidth word.length q := score_length A k i b
 have hb:=raw_bound P CIS ScoreCoef q word result hl
 change (1+word.length)^2+budget word result time+(1+(framed word++result).length)^2≤
  sizeBudget P CIS ScoreCoef word.length q at hb
 have hc : (1+word.length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program S) ticks (initial word)+
  (1+(framed word++result).length)^2≤ sizeBudget P CIS ScoreCoef word.length q := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program S) ticks (initial word)≤budget word result time at hcost
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hc) (Nat.mul_le_mul_left coef hc)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRetainedIndexedScore
