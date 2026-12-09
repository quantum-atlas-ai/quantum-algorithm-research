import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Produce the counted mesh-loop input from three original natural fields.
The literal zero is physically pushed. Actual word assembly, dynamic framing
and count prepending consume all three parsed banks and leave only the result.
This producer does not derive q or c from a Pell index. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshLoopInput
inductive Slot where
 | front (k : PaidNaturalTripleInput.Slot) | seed
 | inner (k : PaidIndexedScoreInputPack.Slot) | frame (k : PaidFramedPairPack.Slot)
 | outer (k : PaidIndexedScoreInputPack.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | front (l : PaidNaturalTripleInput.Label) | seed
 | inner (l : PaidIndexedScoreInputPack.Label) | frame (l : PaidFramedPairPack.Label)
 | outer (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidNaturalTripleInput.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .front PaidNaturalTripleInput.rawSlot
abbrev outputSlot : Slot := .outer PaidIndexedScoreInputPack.outputSlot
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidNaturalTripleInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def innerCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.front (.field 1) | .precision=>.front (.field 2) | .coordinates=>.seed | k=>.inner k
def frameCode : PaidFramedPairPack.Slot→Slot | .left=>.inner .output | k=>.frame k
def outerCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.front (.field 0) | .precision=>.frame .output | k=>.outer k
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front .seed getFront putFront (PaidNaturalTripleInput.program l)
 | .seed=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .seed (natBits 0) (.goto (fun _=>.inner default))
 | .inner l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt innerCode Label.inner (.frame default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .frame l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frameCode Label.frame (.outer default) getIO putIO (PaidFramedPairPack.program l)
 | .outer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt outerCode Label.outer .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
def state (raw : Bits) (fields : Fin 3→Bits) (seed inner packed out : Bits) : Slot→Bits
 | .front k=>PaidNaturalTripleInput.state raw [] [] fields k
 | .seed=>seed | .inner .output=>inner | .frame .output=>packed | .outer .output=>out | _=>[]
def remainingWord (count : Bits) : Fin 3→Bits | 0=>count.reverse | _=>[]
abbrev remaining (r : ℕ) := remainingWord (natBits r)
abbrev input := PaidNaturalTripleInput.input
def innerWord (q c : ℕ) : Bits := natBits q++(natBits c++natBits 0)
def output (r q c : ℕ) : Bits := natBits r++framed (innerWord q c)
def initial (r q c : ℕ) : Config := TM2.init rawSlot (input r q c).reverse
def finalState (r q c : ℕ) : Slot→Bits := Function.update (fun _=>[]) outputSlot (output r q c).reverse
def budget (r q c : ℕ) : ℕ := PaidNaturalTripleInput.budget r q c+4+
 PaidIndexedScoreInputPack.budget (natBits q) (natBits c) (natBits 0) []+
 PaidFramedPairPack.budget (innerWord q c) []+
 PaidIndexedScoreInputPack.budget (natBits r) (framed (innerWord q c)) [] []+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K] [Inhabited σ]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label) (ret : Label)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,s⟩ ⟨none,default,t⟩ allowance)
 (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→T j=S j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),default,S⟩ ⟨some ret,put default default,T⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
  hg hp M program hcode default ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
 have hf:=frame_eq code hinj S T t hT hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
    Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc
private theorem innerCode_injective : Function.Injective innerCode := by
 intro a b h;cases a <;> cases b <;> simp_all [innerCode]
private theorem frameCode_injective : Function.Injective frameCode := by
 intro a b h;cases a <;> cases b <;> simp_all [frameCode]
private theorem outerCode_injective : Function.Injective outerCode := by
 intro a b h;cases a <;> cases b <;> simp_all [outerCode]

theorem front_call (r q c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial r q c)
  ⟨some .seed,default,state [] (fun i=>(PaidNaturalTripleInput.words r q c i).reverse) [] [] [] []⟩
  (PaidNaturalTripleInput.budget r q c) := by
 have e:=lift Slot.front (fun _ _ h=>Slot.front.inj h) Label.front .seed getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidNaturalTripleInput.program (fun _=>rfl)
  (state (input r q c).reverse (fun _=>[]) [] [] [] [])
  (state [] (fun i=>(PaidNaturalTripleInput.words r q c i).reverse) [] [] [] [])
  (PaidNaturalTripleInput.initial r q c).stk (PaidNaturalTripleInput.finalState r q c)
  default _ (PaidNaturalTripleInput.source_exec r q c)
  (by intro k;cases k <;> simp [state,PaidNaturalTripleInput.state,PaidNaturalTripleInput.initial,
    TM2.init,PaidNaturalTripleInput.rawSlot])
  (by intro k;cases k <;> rfl)
  (by intro j hj;cases j with
   | front k=>exact (hj k rfl).elim
   | inner k=>cases k <;> rfl
   | frame k=>cases k <;> rfl
   | outer k=>cases k <;> rfl
   | seed=>rfl)
 have hi : initial r q c=⟨some (.front default),default,
  state (input r q c).reverse (fun _=>[]) [] [] [] []⟩ := by
  unfold initial TM2.init
  congr 1;funext j;cases j with
  | front k=>cases k <;> simp [state,PaidNaturalTripleInput.state,rawSlot,PaidNaturalTripleInput.rawSlot]
  | inner k=>cases k <;> simp [state,rawSlot]
  | frame k=>cases k <;> simp [state,rawSlot]
  | outer k=>cases k <;> simp [state,rawSlot]
  | seed=>simp [state,rawSlot]
 rw [hi]
 exact e

theorem seed_call (r q c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some .seed,default,state [] (fun i=>(PaidNaturalTripleInput.words r q c i).reverse) [] [] [] []⟩
  ⟨some (.inner default),default,state [] (fun i=>(PaidNaturalTripleInput.words r q c i).reverse)
   (natBits 0).reverse [] [] []⟩ 4 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,state]
   funext j;cases j with
   | inner k=>cases k <;> rfl
   | frame k=>cases k <;> rfl
   | outer k=>cases k <;> rfl
   | _=>rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,natBits]

theorem inner_call (r q c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.inner default),default,state [] (fun i=>(PaidNaturalTripleInput.words r q c i).reverse)
   (natBits 0).reverse [] [] []⟩
  ⟨some (.frame default),default,state [] (remaining r) [] (innerWord q c).reverse [] []⟩
  (PaidIndexedScoreInputPack.budget (natBits q) (natBits c) (natBits 0) []) := by
 have e:=lift innerCode innerCode_injective Label.inner (.frame default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  (state [] (fun i=>(PaidNaturalTripleInput.words r q c i).reverse) (natBits 0).reverse [] [] [])
  (state [] (remaining r) [] (innerWord q c).reverse [] [])
  (PaidIndexedScoreInputPack.initial (natBits q) (natBits c) (natBits 0) []).stk
  (PaidIndexedScoreInputPack.finalState (natBits q) (natBits c) (natBits 0) []) default _
  (PaidIndexedScoreInputPack.source_exec (natBits q) (natBits c) (natBits 0) [])
  (by intro k;cases k <;> rfl)
  (by intro k;cases k <;> simp [state,innerCode,PaidNaturalTripleInput.state,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,remaining,remainingWord,innerWord,PaidIndexedScoreInputPack.outputWord])
  (by intro j hj;cases j with
   | front k=>cases k with
     | field i=>fin_cases i <;> first | exact (hj .target rfl).elim | exact (hj .precision rfl).elim | rfl
     | _=>rfl
   | seed=>exact (hj .coordinates rfl).elim
   | inner k=>cases k <;> first | exact (hj .sign rfl).elim | exact (hj .buffer rfl).elim | exact (hj .output rfl).elim | rfl
   | frame k=>cases k <;> rfl
   | outer k=>cases k <;> rfl)
 exact e

theorem frame_call (r q c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.frame default),default,state [] (remaining r) [] (innerWord q c).reverse [] []⟩
  ⟨some (.outer default),default,state [] (remaining r) [] [] (framed (innerWord q c)).reverse []⟩
  (PaidFramedPairPack.budget (innerWord q c) []) := by
 have e:=lift frameCode frameCode_injective Label.frame (.outer default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFramedPairPack.program (fun _=>rfl)
  (state [] (remaining r) [] (innerWord q c).reverse [] [])
  (state [] (remaining r) [] [] (framed (innerWord q c)).reverse [])
  (PaidFramedPairPack.initial (innerWord q c) []).stk (PaidFramedPairPack.finalState (innerWord q c) [])
  default _ (PaidFramedPairPack.source_exec (innerWord q c) [])
  (by intro k;cases k with | frame k=>cases k <;> rfl | _=>rfl)
  (by intro k;cases k <;> simp [state,frameCode,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot])
  (by intro j hj;cases j with
   | inner k=>cases k <;> first | exact (hj .left rfl).elim | rfl
   | frame k=>cases k with
     | left=>rfl
     | right=>exact (hj .right rfl).elim
     | frame k=>exact (hj (.frame k) rfl).elim
     | output=>exact (hj .output rfl).elim
   | outer k=>cases k <;> rfl
   | _=>rfl)
 exact e

theorem outer_call (count word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.outer default),default,state [] (remainingWord count) [] [] (framed word).reverse []⟩
  ⟨some .done,default,state [] (fun _=>[]) [] [] [] (count++framed word).reverse⟩
  (PaidIndexedScoreInputPack.budget count (framed word) [] []) := by
 have e:=lift outerCode outerCode_injective Label.outer .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  (state [] (remainingWord count) [] [] (framed word).reverse [])
  (state [] (fun _=>[]) [] [] [] (count++framed word).reverse)
  (PaidIndexedScoreInputPack.initial count (framed word) [] []).stk
  (PaidIndexedScoreInputPack.finalState count (framed word) [] []) default _
  (PaidIndexedScoreInputPack.source_exec count (framed word) [] [])
  (by intro k;cases k <;> rfl)
  (by intro k;cases k <;> simp [state,outerCode,PaidNaturalTripleInput.state,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord])
  (by intro j hj;cases j with
   | front k=>cases k with
     | field i=>fin_cases i <;> first | exact (hj .target rfl).elim | rfl
     | _=>rfl
   | frame k=>cases k <;> first | exact (hj .precision rfl).elim | rfl
   | outer k=>cases k with
     | coordinates=>exact (hj .coordinates rfl).elim
     | sign=>exact (hj .sign rfl).elim
     | buffer=>exact (hj .buffer rfl).elim
     | output=>exact (hj .output rfl).elim
     | _=>rfl
   | inner k=>cases k <;> rfl
   | seed=>rfl)
 exact e

theorem source_exec (r q c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial r q c) ⟨none,default,finalState r q c⟩ (budget r q c) := by
 have e0:=front_call r q c
 have e1:=seed_call r q c
 have e2:=inner_call r q c
 have e3:=frame_call r q c
 have e4:=outer_call (natBits r) (innerWord q c)
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some .done,default,state [] (fun _=>[]) [] [] [] (output r q c).reverse⟩
  ⟨none,default,state [] (fun _=>[]) [] [] [] (output r q c).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
 have hf : state [] (fun _=>[]) [] [] [] (output r q c).reverse=finalState r q c := by
  funext j;cases j with
  | front k=>cases k <;> simp [state,PaidNaturalTripleInput.state,finalState,outputSlot]
  | inner k=>cases k <;> simp [state,finalState,outputSlot]
  | frame k=>cases k <;> simp [state,finalState,outputSlot]
  | outer k=>cases k <;> simp [state,finalState,outputSlot]
  | seed=>simp [state,finalState,outputSlot]
 have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans ed
 rw [hf] at ee
 exact ee

theorem inner_length (r q c : ℕ) : (innerWord q c).length ≤(input r q c).length+1 := by
 simp only [innerWord,input,PaidNaturalTripleInput.input,List.length_append,
  show (natBits 0).length=1 from rfl]
 omega
theorem frame_length (r q c : ℕ) : (framed (innerWord q c)).length ≤4*(1+(input r q c).length) := by
 have hi:=inner_length r q c
 have hf:=PaidFramedPairPack.framed_length_bound (innerWord q c)
 omega
theorem output_length_bound (r q c : ℕ) : (output r q c).length ≤5*(1+(input r q c).length) := by
 have hf:=frame_length r q c
 have hr : (natBits r).length ≤(input r q c).length := by
  simp only [input,PaidNaturalTripleInput.input,List.length_append]
  omega
 simp only [output,List.length_append]
 omega

theorem budget_bound (r q c : ℕ) : budget r q c ≤1000000*(1+(input r q c).length)^3 := by
 let n:=(input r q c).length
 have hfront:=PaidNaturalTripleInput.budget_bound r q c
 change PaidNaturalTripleInput.budget r q c ≤2000*(1+n)^2 at hfront
 have hinner:=inner_length r q c
 have hframe:=frame_length r q c
 have hsum : (natBits q).length+(natBits c).length ≤n := by
  dsimp [n,input,PaidNaturalTripleInput.input]
  simp only [List.length_append]
  omega
 have hr : (natBits r).length ≤n := by
  dsimp [n,input,PaidNaturalTripleInput.input]
  simp only [List.length_append]
  omega
 have hi : PaidIndexedScoreInputPack.budget (natBits q) (natBits c) (natBits 0) [] ≤800*(1+n)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  rw [show (natBits 0).length=1 from rfl,List.length_nil,Nat.add_zero]
  calc
   _ ≤200*(2*(1+n))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
   _ =800*(1+n)^2 := by ring
 have hf : PaidFramedPairPack.budget (innerWord q c) [] ≤800000*(1+n)^3 := by
  unfold PaidFramedPairPack.budget
  simp only [List.length_nil,Nat.add_zero]
  calc
   _ ≤100000*(2*(1+n))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
   _ =800000*(1+n)^3 := by ring
 have ho : PaidIndexedScoreInputPack.budget (natBits r) (framed (innerWord q c)) [] [] ≤5000*(1+n)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  calc
   _ ≤200*(5*(1+n))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
   _ =5000*(1+n)^2 := by ring
 have h23 : (1+n)^2 ≤(1+n)^3 := Nat.pow_le_pow_right (by omega) (by decide)
 have hpos : 1 ≤(1+n)^3 := Nat.one_le_pow 3 _ (by omega)
 unfold budget
 change _ ≤1000000*(1+n)^3
 omega

/-- One fixed machine physically supplies the zero seed and dynamic frame. -/
theorem raw_prepare :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ r q c : ℕ,
 Runs M (natBits r++(natBits q++natBits c))
  (natBits r++framed (natBits q++(natBits c++natBits 0)))
  (coef*(1+(natBits r++(natBits q++natBits c)).length)^3)
  (coef*(1+(natBits r++(natBits q++natBits c)).length)^3) := by
 obtain ⟨states,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨states,2000000*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro r q c
 obtain ⟨ticks,hr,hclock⟩:=source_exec r q c
 have h:=hM (input r q c) (output r q c) ticks default hr
 have hb:=budget_bound r q c
 have ho:=output_length_bound r q c
 have ho2:=Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
 have h23 : (1+(input r q c).length)^2 ≤(1+(input r q c).length)^3 := Nat.pow_le_pow_right (by omega) (by decide)
 have hfee : (1+(input r q c).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input r q c).reverse)+
  (1+(output r q c).length)^2 ≤2000000*(1+(input r q c).length)^3 := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input r q c).reverse) ≤budget r q c at hclock
  nlinarith only [hclock,hb,ho2,h23,Nat.zero_le (input r q c).length]
 have hm:=Nat.mul_le_mul_left C hfee
 have he : C*(2000000*(1+(input r q c).length)^3)=(2000000*C)*(1+(input r q c).length)^3 := by ring
 rw [he] at hm
 exact runs_mono h hm hm

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshLoopInput
