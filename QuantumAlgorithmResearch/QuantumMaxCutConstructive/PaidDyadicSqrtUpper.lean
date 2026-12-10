import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffine
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual upper-endpoint projection from the original six-field state codec.
The original fraction is physically drained, the lower numerator is incremented
by a fixed actual machine, and both literal zero fields are really pushed.
The four output fields remain unreduced, including the total byte case b=0. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtUpper
inductive Slot where
 | front (j : PaidDyadicSqrtInput.Slot) | call (j : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | pack (j : PaidIndexedScoreInputPack.Slot) | numerator | zeroNum | zeroDen | output
 deriving DecidableEq,Fintype
inductive Label (qM : ℕ) where
 | front (l : PaidDyadicSqrtInput.Label) | drain (l : Fin 1) | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM)
 | seed | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qM : ℕ) : Inhabited (Label qM) := ⟨.front default⟩
abbrev Local := PaidDyadicSqrtInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qM : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qM) Local
abbrev rawSlot : Slot := .front PaidDyadicSqrtInput.rawSlot
abbrev outputSlot : Slot := .output
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidDyadicSqrtInput.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def callCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.front PaidDyadicSqrtInput.lowerSlot | .output=>.numerator | j=>.call j
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.numerator | .sign=>.zeroNum | .precision=>.front PaidDyadicSqrtInput.denominatorSlot
 | .coordinates=>.zeroDen | .output=>.output | j=>.pack j

def program {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) :
 Label qM→TM2.Stmt (fun _ : Slot=>Bool) (Label qM) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.drain 0) getFront putFront (PaidDyadicSqrtInput.program l)
 | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.front PaidDyadicSqrtInput.qSlot) Label.drain (.call default)
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .call l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt callCode Label.call .seed getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .seed=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .zeroNum (natBits 0) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .zeroDen (natBits 0) (.goto (fun _=>.pack default)))
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 fraction : Bits
 lower : Bits
 denominator : Bits
 numerator : Bits
 zeroNum : Bits
 zeroDen : Bits
 output : Bits

def empty : Store:=⟨[],[],[],[],[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .front j=>PaidDyadicSqrtInput.state X.raw [] []
    (fun i=>if i=4 then X.lower else if i=5 then X.denominator else []) X.fraction j
 | .numerator=>X.numerator | .zeroNum=>X.zeroNum | .zeroDen=>X.zeroDen | .output=>X.output | _=>[]
abbrev input := PaidDyadicSqrtInput.input
def upperBits (a b : ℕ) := natBits (a+1)++(natBits 0++(natBits b++natBits 0))
def upperFrac (a b : ℕ) (hb:0<b) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(a+1,0),(b,0),Nat.ne_of_gt hb⟩
def initial {qM : ℕ} (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : Config qM:=TM2.init rawSlot (input q a b).reverse
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def drainFee (word : Bits) := word.length^2+3*word.length+3

def budget (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b time : ℕ) := PaidDyadicSqrtInput.budget q a b+
 drainFee (RedundantGridTable.encode q)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits a).length time+8+
 PaidIndexedScoreInputPack.budget (natBits (a+1)) (natBits b) (natBits 0) (natBits 0)+1

def width (n : ℕ) := n+20
def sourceSize (C n : ℕ) := 11000*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (C*(1+n)^3)+200*(1+width n)^2+9
def sizeBudget (C n : ℕ) := (1+n)^2+sourceSize C n+(1+width n)^2

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
  classical
  funext j
  by_cases h:∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {qM : ℕ}
    (Mraw : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label qM) (ret : Label qM) (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program Mraw (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (X Y : Slot→Bits) (a b : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,a⟩ ⟨none,last,b⟩ B)
    (hX : ∀ k,X (code k)=a k) (hY : ∀ k,Y (code k)=b k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program Mraw) ⟨some (labels l),default,X⟩ ⟨some ret,put default last,Y⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bit)
    hg hp M (program Mraw) hcode default ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X a hinj hX
  have hf:=frame_eq code hinj X Y b hY ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc


private theorem callCode_inj : Function.Injective callCode := by
 intro a b h;cases a <;> cases b <;> simp_all [callCode]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]

section Execution
variable {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
def fronted (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : Store:=
 {empty with fraction:=(RedundantGridTable.encode q).reverse,lower:=(natBits a).reverse,denominator:=(natBits b).reverse}

theorem front_call (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial q a b) ⟨some (.drain 0),default,state (fronted q a b)⟩
 (PaidDyadicSqrtInput.budget q a b) := by
 refine lift M Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.drain 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidDyadicSqrtInput.program (fun _=>rfl)
  (initial (qM:=qM) q a b).stk (state (fronted q a b))
  (PaidDyadicSqrtInput.initial q a b).stk (PaidDyadicSqrtInput.finalState q a b)
  default default _ (PaidDyadicSqrtInput.source_exec q a b) ?_ ?_ ?_
 · intro j;by_cases h:j=PaidDyadicSqrtInput.rawSlot
   · subst j;simp [initial,TM2.init,rawSlot,PaidDyadicSqrtInput.initial,input]
   · simp [initial,TM2.init,rawSlot,PaidDyadicSqrtInput.initial,h]
 · intro j;cases j with
   | field i=>fin_cases i <;> rfl
   | pack i=>cases i <;> rfl
   | _=>rfl
 · intro j hj;cases j with
   | front j=>exact (hj j rfl).elim
   | _=>rfl

theorem drain_call (X : Store) (word : Bits) (h:X.fraction=word.reverse) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.drain 0),default,state X⟩
  ⟨some (.call default),default,state {X with fraction:=[]}⟩ (drainFee word) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run word.reverse (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock word.reverse (getIO default)
 simp only [List.length_reverse] at hr hc
 refine lift M (fun _ : Fin 1=>.front PaidDyadicSqrtInput.qSlot) (fun _ _ _=>Subsingleton.elim _ _)
  Label.drain (.call default) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) _ _ _ _ 0 none _ ⟨word.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro j;fin_cases j;exact h
 · intro j;fin_cases j;rfl
 · intro j hj;cases j with
   | front j=>cases j with
     | pack k=>cases k <;> first | rfl | exact (hj 0 rfl).elim
     | _=>rfl
   | _=>rfl

def called (X : Store) (word : Bits) : Store:={X with lower:=[],numerator:=word.reverse}
theorem call_call (X : Store) (a : ℕ) (word : Bits) (time space : ℕ)
 (hi:X.lower=(natBits a).reverse) (he:X.numerator=[]) (h:Runs M (natBits a) word time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call default),default,state X⟩
  ⟨some .seed,default,state (called X word)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits a).length time) := by
 refine lift M callCode callCode_inj Label.call .seed getCall putCall (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _=>rfl) _ _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=qM) (natBits a)).stk
  (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot word.reverse) default default _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M (natBits a) word time space h) ?_ ?_ ?_
 · intro j;cases j with
   | raw=>exact hi
   | output=>exact he
   | _=>rfl
 · intro j;cases j <;> rfl
 · intro j hj;cases j with
   | front j=>cases j with
     | field i=>fin_cases i <;> first | rfl | exact (hj .raw rfl).elim
     | pack k=>cases k <;> rfl
     | _=>rfl
   | numerator=>exact (hj .output rfl).elim
   | _=>rfl

def seeded (X : Store) : Store:={X with zeroNum:=(natBits 0).reverse,zeroDen:=(natBits 0).reverse}
theorem seed_call (X : Store) (hN:X.zeroNum=[]) (hD:X.zeroDen=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .seed,default,state X⟩
  ⟨some (.pack default),default,state (seeded X)⟩ 8 := by
 refine ⟨1,?_,?_⟩
 · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2
   funext j;cases j <;> simp [state,seeded,hN,hD]
 · norm_num [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,hN,hD,Function.update_apply,show Slot.zeroDen ≠ Slot.zeroNum from by decide,show (natBits 0).length=1 from rfl]

def packed (X : Store) (word : Bits) : Store:=
 {X with denominator:=[],numerator:=[],zeroNum:=[],zeroDen:=[],output:=word.reverse}
theorem pack_call (X : Store) (num den : Bits)
 (hN:X.numerator=num.reverse) (hD:X.denominator=den.reverse)
 (hZ:X.zeroNum=(natBits 0).reverse) (hW:X.zeroDen=(natBits 0).reverse) (he:X.output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.pack default),default,state X⟩
  ⟨some .done,default,state (packed X (num++(natBits 0++(den++natBits 0))))⟩
  (PaidIndexedScoreInputPack.budget num den (natBits 0) (natBits 0)) := by
 refine lift M packCode packCode_inj Label.pack .done getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidIndexedScoreInputPack.program (fun _=>rfl) _ _
  (PaidIndexedScoreInputPack.initial num den (natBits 0) (natBits 0)).stk
  (PaidIndexedScoreInputPack.finalState num den (natBits 0) (natBits 0)) default default _
  (PaidIndexedScoreInputPack.source_exec num den (natBits 0) (natBits 0)) ?_ ?_ ?_
 · intro j;cases j with
   | target=>exact hN
   | precision=>exact hD
   | coordinates=>exact hW
   | sign=>exact hZ
   | output=>exact he
   | _=>rfl
 · intro j;cases j with
   | output=>simp [packCode,state,packed,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord]
   | _=>rfl
 · intro j hj;cases j with
   | front j=>cases j with
     | field i=>fin_cases i <;> first | rfl | exact (hj .precision rfl).elim
     | pack k=>cases k <;> rfl
     | _=>rfl
   | numerator=>exact (hj .target rfl).elim
   | zeroNum=>exact (hj .sign rfl).elim
   | zeroDen=>exact (hj .coordinates rfl).elim
   | output=>exact (hj .output rfl).elim
   | _=>rfl
end Execution

private theorem state_output (word : Bits) : state {empty with output:=word.reverse}=finalState word := by
 funext j;cases j with
 | front j=>cases j with
   | field i=>fin_cases i <;> simp [state,empty,finalState,outputSlot,PaidDyadicSqrtInput.state]
   | pack k=>cases k <;> simp [state,empty,finalState,outputSlot,PaidDyadicSqrtInput.state]
   | _=>simp [state,empty,finalState,outputSlot,PaidDyadicSqrtInput.state]
 | _=>simp [state,empty,finalState,outputSlot]

theorem source_exec {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
 (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b time space : ℕ)
 (h:Runs M (natBits a) (natBits (a+1)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial q a b) ⟨none,default,finalState (upperBits a b)⟩ (budget q a b time) := by
 let X0:=fronted q a b
 let X1:Store:={X0 with fraction:=[]}
 let X2:=called X1 (natBits (a+1))
 let X3:=seeded X2
 let X4:=packed X3 (upperBits a b)
 have e0:=front_call M q a b
 have e1:=drain_call M X0 (RedundantGridTable.encode q) rfl
 have e2:=call_call M X1 a (natBits (a+1)) time space rfl rfl h
 have e3:=seed_call M X2 rfl rfl
 have e4:=pack_call M X3 (natBits (a+1)) (natBits b) rfl rfl rfl rfl rfl
 have hx:X4={empty with output:=(upperBits a b).reverse}:=rfl
 have hf:state X4=finalState (upperBits a b):=by rw [hx];exact state_output _
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state X4⟩
  ⟨none,default,state X4⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((e0.trans e1).trans e2).trans e3).trans e4).trans ed)
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial q a b) ⟨none,default,state X4⟩ (budget q a b time) at ee
 rw [hf] at ee
 exact ee

theorem upperBits_eq_encode (a b : ℕ) (hb:0<b) : upperBits a b=RedundantGridTable.encode (upperFrac a b hb) := by
 simp only [upperBits,RedundantGridTable.encode,upperFrac,List.append_assoc]

theorem upper_value (a b : ℕ) (hb:0<b) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (upperFrac a b hb)=((a:ℚ)+1)/(b:ℚ) := by
 simp [upperFrac,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]

theorem components (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (RedundantGridTable.encode q).length+(natBits a).length+(natBits b).length=(input q a b).length := by
 simp only [input,PaidDyadicSqrtInput.input,List.length_append]
 omega

theorem upper_length_bound (a b : ℕ) :
 (upperBits a b).length ≤ (natBits a).length+(natBits b).length+13 := by
 have h:=PaidNaturalAffine.output_length 1 1 a
 have h1:(natBits 1).length=3:=by decide
 have h0:(natBits 0).length=1:=rfl
 simp only [Nat.one_mul,h1] at h
 simp only [upperBits,List.length_append,h0]
 omega

theorem output_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (upperBits a b).length ≤ width (input q a b).length := by
 have hi:=components q a b
 have ho:=upper_length_bound a b
 unfold width
 omega

theorem budget_bound (C : ℕ) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 budget q a b (C*(1+(natBits a).length)^3) ≤ sourceSize C (input q a b).length := by
 let n:=(input q a b).length
 have hi:=components q a b
 have hq:(RedundantGridTable.encode q).length ≤ n:=by dsimp only [n];omega
 have ha:(natBits a).length ≤ n:=by dsimp only [n];omega
 have hq2:=Nat.pow_le_pow_left hq 2
 have hd:drainFee (RedundantGridTable.encode q) ≤ 1000*(1+n)^2 := by
  unfold drainFee
  nlinarith only [hq,hq2,Nat.zero_le n]
 have hr:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits a).length (C*(1+(natBits a).length)^3) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (C*(1+n)^3) := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget;gcongr
 have ho:=output_length q a b
 have hp:PaidIndexedScoreInputPack.budget (natBits (a+1)) (natBits b) (natBits 0) (natBits 0) ≤
  200*(1+width n)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  apply Nat.mul_le_mul_left 200
  apply Nat.pow_le_pow_left _ 2
  have h0:(natBits 0).length=1:=rfl
  simp only [upperBits,List.length_append,h0] at ho ⊢
  dsimp only [n] at *
  omega
 unfold budget sourceSize PaidDyadicSqrtInput.budget PaidDyadicSqrtInput.budgetCoefficient
 change 10000*(1+n)^2+drainFee (RedundantGridTable.encode q)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits a).length (C*(1+(natBits a).length)^3)+8+_+1 ≤ _
 dsimp only [n] at *
 omega

theorem sizeBudget_mono (C : ℕ) {m n : ℕ} (hm:m ≤ n) : sizeBudget C m ≤ sizeBudget C n := by
 unfold sizeBudget sourceSize width Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- One fixed actual machine before every original fraction and natural pair.
No initialized bank, successor, literal zero field or child run is supplied. -/
theorem raw_upper :
 ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ), Runs M (input q a b) (upperBits a b)
  (coef*sizeBudget C (input q a b).length) (coef*sizeBudget C (input q a b).length) := by
 obtain ⟨qM,C,A,hC,hA⟩:=PaidNaturalAffine.raw_affine 1 1
 have hAffine (a : ℕ) : Runs A (natBits a) (natBits (a+1))
  (C*(1+(natBits a).length)^3) (C*(1+(natBits a).length)^3) := by
  simpa only [Nat.one_mul] using hA a
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program A) rawSlot outputSlot
 refine ⟨states,C,coef,M,hC,hcoef,?_⟩
 intro q a b
 obtain ⟨ticks,hr,hclock⟩:=source_exec A q a b _ _ (hAffine a)
 have h:=hM (input q a b) (upperBits a b) ticks default hr
 have hb:=budget_bound C q a b
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length q a b) 1) 2
 have hf:(1+(input q a b).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program A) ticks (initial q a b)+
  (1+(upperBits a b).length)^2 ≤ sizeBudget C (input q a b).length := by
  unfold sizeBudget
  omega
 exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

theorem output_slot (word : Bits) : finalState word outputSlot=word.reverse:=by simp [finalState]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtUpper
