import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorTripleInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The original twelve natural fields produce the squared norm and a positive
radius in a single finite program. Each coordinate is physically copied for its
square, then consumed by the absolute-value machine. Five actual additions and
a literal one produce the fixed redundant representatives. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorNormRadius
open VectorNormRadiusData
inductive Bank where
 | raw | coordinate (i : Fin 3) | duplicate (i : Fin 3) | square (i : Fin 3)
 | absolute (i : Fin 3) | sum (i : Fin 5) | one | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (r : Bank) | front (k : PaidVectorTripleInput.Slot)
 | copy (k : PaidWordCopy.Slot) | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | binary (k : PaidBinaryMachineCall.Slot) | pack (k : PaidIndexedScoreInputPack.Slot)
 deriving DecidableEq,Fintype
inductive Label (qS qA qD : ℕ) where
 | front (l : PaidVectorTripleInput.Label) | copy (i : Fin 3) (l : PaidWordCopy.Label)
 | square (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qS)
 | absolute (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qA)
 | add (i : Fin 5) (l : PaidBinaryMachineCall.Label qD)
 | literal | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qS qA qD : ℕ) : Inhabited (Label qS qA qD) := ⟨.front default⟩
abbrev Local := PaidVectorTripleInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidBinaryMachineCall.Local
abbrev Config (qS qA qD : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qS qA qD) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
def state (S : Store) : Slot→Bits | .bank r=>S r | _=>[]
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidVectorTripleInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2.1
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getBinary (v : Local) := v.2.2.2
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def frontCode : PaidVectorTripleInput.Slot→Slot
 | .raw=>.bank .raw | .coordinate i=>.bank (.coordinate i) | k=>.front k
def copyCode (i : Fin 3) : PaidWordCopy.Slot→Slot
 | .source=>.bank (.coordinate i) | .output=>.bank (.duplicate i) | k=>.copy k
def unaryCode (src dst : Bank) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank src | .output=>.bank dst | k=>.unary k
def addLeft : Fin 5→Bank | 0=>.square 1 | 1=>.square 0 | 2=>.absolute 1 | 3=>.absolute 0 | _=>.one
def addRight : Fin 5→Bank | 0=>.square 2 | 1=>.sum 0 | 2=>.absolute 2 | 3=>.sum 2 | _=>.sum 3
def binaryCode (i : Fin 5) : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.bank (addLeft i) | .handoff .second=>.bank (addRight i)
 | .call .output=>.bank (.sum i) | k=>.binary k
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.bank (.sum 1) | .precision=>.bank (.sum 4)
 | .output=>.bank .output | k=>.pack k
def afterAbs {qS qA qD : ℕ} (i : Fin 3) : Label qS qA qD :=
 if h:i.val+1<3 then .copy ⟨i.val+1,h⟩ default else .add 0 default
def afterAdd {qS qA qD : ℕ} (i : Fin 5) : Label qS qA qD :=
 if i=3 then .literal else if h:i.val+1<5 then .add ⟨i.val+1,h⟩ default else .pack default

def program {qS qA qD : ℕ}
 (S : TM0.Machine Symbol (Fin (qS+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (D : TM0.Machine Symbol (Fin (qD+1))) :
 Label qS qA qD→TM2.Stmt (fun _ : Slot=>Bool) (Label qS qA qD) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.copy 0 default) getFront putFront (PaidVectorTripleInput.program l)
 | .copy i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode i) (Label.copy i) (.square i default) getIO putIO (PaidWordCopy.program l)
 | .square i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode (.duplicate i) (.square i)) (Label.square i) (.absolute i default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S l)
 | .absolute i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode (.coordinate i) (.absolute i)) (Label.absolute i) (afterAbs i) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program A l)
 | .add i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode i) (Label.add i) (afterAdd i) getBinary putBinary (PaidBinaryMachineCall.program D l)
 | .literal=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank .one) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)) (.goto (fun _=>.add 4 default))
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt

def copied (T : Store) (i : Fin 3) : Store := Function.update T (.duplicate i) (T (.coordinate i))
def unaryResult (T : Store) (src dst : Bank) (out : Bits) : Store :=
 Function.update (Function.update T src []) dst out.reverse
def binaryResult (T : Store) (i : Fin 5) (out : Bits) : Store :=
 Function.update (Function.update (Function.update T (addLeft i) []) (addRight i) []) (.sum i) out.reverse

def addInputLeft (x : Vec) : Fin 5→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac
 | 0=>square x 1 | 1=>square x 0 | 2=>absFrac (x 1) | 3=>absFrac (x 0) | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1
def addInputRight (x : Vec) : Fin 5→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac
 | 0=>square x 2 | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (square x 1) (square x 2)
 | 2=>absFrac (x 2) | 3=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (absFrac (x 1)) (absFrac (x 2))
 | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (absFrac (x 0)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (absFrac (x 1)) (absFrac (x 2)))
def addOutput (x : Vec) (i : Fin 5) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (addInputLeft x i) (addInputRight x i)
def initial {qS qA qD : ℕ} (x : Vec) : Config qS qA qD := TM2.init rawSlot (encode x).reverse
def finalState (x : Vec) : Slot→Bits := Function.update (fun _=>[]) outputSlot (output x).reverse

def budget (x : Vec) (tS tA : Fin 3→ℕ) (tD : Fin 5→ℕ) : ℕ :=
 PaidVectorTripleInput.budget x +
 ∑i, (PaidWordCopy.budget (RedundantGridTable.encode (x i))+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x i)).length (tS i)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x i)).length (tA i))+
 ∑i, PaidBinaryMachineCall.budget (RedundantGridTable.encode (addInputLeft x i))
  (RedundantGridTable.encode (addInputRight x i)) (tD i)+
 (2+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length *
   ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length+2))+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (norm x)) (RedundantGridTable.encode (radius x)) [] []+1

private theorem sum_five (f : Fin 5→ℕ) : ∑i,f i=f 0+f 1+f 2+f 3+f 4 := by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
 change f 0+(f 1+(f 2+(f 3+(f 4+0))))=f 0+f 1+f 2+f 3+f 4
 omega
private theorem budget_expanded (x : Vec) (tS tA : Fin 3→ℕ) (tD : Fin 5→ℕ) :
 budget x tS tA tD=PaidVectorTripleInput.budget x+((PaidWordCopy.budget (RedundantGridTable.encode (x 0))+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x 0)).length (tS 0)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x 0)).length (tA 0))+(PaidWordCopy.budget (RedundantGridTable.encode (x 1))+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x 1)).length (tS 1)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x 1)).length (tA 1))+(PaidWordCopy.budget (RedundantGridTable.encode (x 2))+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x 2)).length (tS 2)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x 2)).length (tA 2)))+(PaidBinaryMachineCall.budget (RedundantGridTable.encode (addInputLeft x 0)) (RedundantGridTable.encode (addInputRight x 0)) (tD 0)+PaidBinaryMachineCall.budget (RedundantGridTable.encode (addInputLeft x 1)) (RedundantGridTable.encode (addInputRight x 1)) (tD 1)+PaidBinaryMachineCall.budget (RedundantGridTable.encode (addInputLeft x 2)) (RedundantGridTable.encode (addInputRight x 2)) (tD 2)+PaidBinaryMachineCall.budget (RedundantGridTable.encode (addInputLeft x 3)) (RedundantGridTable.encode (addInputRight x 3)) (tD 3)+PaidBinaryMachineCall.budget (RedundantGridTable.encode (addInputLeft x 4)) (RedundantGridTable.encode (addInputRight x 4)) (tD 4))+(2+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length*((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length+2))+PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (norm x)) (RedundantGridTable.encode (radius x)) [] []+1 := by
 unfold budget
 rw [Fin.sum_univ_three,sum_five]

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qS qA qD : ℕ}
variable (S : TM0.Machine Symbol (Fin (qS+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (D : TM0.Machine Symbol (Fin (qD+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qS qA qD) (ret : Label qS qA qD)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program S A D (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program S A D) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem copyCode_inj (i : Fin 3) : Function.Injective (copyCode i) := by
 intro a b h;cases a <;> cases b <;> simp_all [copyCode]
private theorem unaryCode_inj (src dst : Bank) (h : src≠dst) : Function.Injective (unaryCode src dst) := by
 intro a b he;cases a <;> cases b <;> simp_all [unaryCode]
private theorem binaryCode_inj (i : Fin 5) : Function.Injective (binaryCode i) := by
 fin_cases i <;> intro a b h <;> cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;> simp_all [binaryCode,addLeft,addRight]
private theorem packCode_inj : Function.Injective packCode := by decide

private theorem copy_call (i : Fin 3) (T : Store) (bits : Bits)
 (hs:T (.coordinate i)=bits.reverse) (hd:T (.duplicate i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) ⟨some (.copy i default),default,state T⟩
  ⟨some (.square i default),default,state (copied T i)⟩ (PaidWordCopy.budget bits) := by
 refine lift S A D (copyCode i) (copyCode_inj i) (Label.copy i) (.square i default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidWordCopy.source_exec bits) ?_ ?_ ?_
 · intro k;cases k <;> simp [copyCode,state,PaidWordCopy.state,hs,hd]
 · intro k;cases k <;> simp [copyCode,state,PaidWordCopy.finalState,PaidWordCopy.state,copied,hs]
 · intro k hk;cases k with
   | bank r=>
     have hr:r≠.duplicate i:=by intro hr;apply hk .output;subst r;rfl
     simp [state,copied,hr]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

private theorem unary_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (src dst : Bank) (hne:src≠dst) (labels : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q→Label qS qA qD) (ret : Label qS qA qD)
 (hcode:∀l,program S A D (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode src dst) labels ret getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l))
 (T : Store) (input out : Bits) (time space : ℕ)
 (hs:T src=input.reverse) (hd:T dst=[])
 (h:Runs M input out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) ⟨some (labels default),default,state T⟩
  ⟨some ret,default,state (unaryResult T src dst out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget input.length time) := by
 refine lift S A D (unaryCode src dst) (unaryCode_inj src dst hne) labels ret getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) hcode
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M input out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,unaryCode,hs,hd]
 · intro k;cases k <;> simp [state,unaryCode,unaryResult,hne,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank r=>
     have hr:r≠src:=by intro hr;apply hk .raw;subst r;rfl
     have hd:r≠dst:=by intro hr;apply hk .output;subst r;rfl
     simp [state,unaryResult,hr,hd]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

private theorem binary_call (i : Fin 5) (T : Store) (left right out : Bits) (time space : ℕ)
 (hl:T (addLeft i)=left.reverse) (hr:T (addRight i)=right.reverse) (hd:T (.sum i)=[])
 (h:Runs D (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) ⟨some (.add i default),default,state T⟩
  ⟨some (afterAdd i),default,state (binaryResult T i out)⟩ (PaidBinaryMachineCall.budget left right time) := by
 refine lift S A D (binaryCode i) (binaryCode_inj i) (Label.add i) (afterAdd i) getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program D) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec D left right out time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hl,hr]
   | call k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hd]
 · intro k;fin_cases i <;> cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,binaryResult,addLeft,addRight,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
   | call k=>cases k <;> simp [state,binaryCode,binaryResult,addLeft,addRight,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠addLeft i:=by intro hr;apply hk (.handoff .first);subst r;rfl
     have hr:r≠addRight i:=by intro hr;apply hk (.handoff .second);subst r;rfl
     have hd:r≠.sum i:=by intro hr;apply hk (.call .output);subst r;rfl
     simp [state,binaryResult,hl,hr,hd]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

private theorem literal_call (T : Store) (h:T .one=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) ⟨some .literal,default,state T⟩
  ⟨some (.add 4 default),default,state (Function.update T .one (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).reverse)⟩
  (2+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length *
   ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length+2)) := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
   simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2
   funext k
   cases k <;> simp [state,Function.update_apply,h]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,h]

def packed (T : Store) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T (.sum 1) []) (.sum 4) []) .output word.reverse
private theorem pack_call (T : Store) (left right : Bits)
 (hl:T (.sum 1)=left.reverse) (hr:T (.sum 4)=right.reverse) (ho:T .output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) ⟨some (.pack default),default,state T⟩
  ⟨some .done,default,state (packed T (left++right))⟩
  (PaidIndexedScoreInputPack.budget left right [] []) := by
 refine lift S A D packCode packCode_inj Label.pack .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec left right [] []) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,packCode,PaidIndexedScoreInputPack.state,hl,hr,ho]
 · intro k;cases k <;> simp [state,packCode,packed,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠.sum 1:=by intro hr;apply hk .target;subst r;rfl
     have hr:r≠.sum 4:=by intro hr;apply hk .precision;subst r;rfl
     have hd:r≠.output:=by intro hr;apply hk .output;subst r;rfl
     simp [state,packed,hl,hr,hd]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

private theorem frontCode_inj : Function.Injective frontCode := by
 intro a b h;cases a <;> cases b <;> simp_all [frontCode]
def coordinates (x : Vec) : Store | .coordinate i=>(RedundantGridTable.encode (x i)).reverse | _=>[]
private theorem front_call (x : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) (initial x)
  ⟨some (.copy 0 default),default,state (coordinates x)⟩ (PaidVectorTripleInput.budget x) := by
 have hi:(initial x : Config qS qA qD)=
  ⟨some (.front default),default,state (Function.update (fun _=>[]) .raw (encode x).reverse)⟩ := by
  unfold initial TM2.init
  congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift S A D frontCode frontCode_inj Label.front (.copy 0 default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidVectorTripleInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidVectorTripleInput.source_exec x) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank r=>cases r <;> first | rfl | exact (hk .raw rfl).elim | exact (hk (.coordinate _) rfl).elim
   | front k=>cases k <;> rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

/-- Auxiliary runs describe only fixed child machines on physically produced
words. The resource theorem below selects all three implementations internally. -/
theorem source_exec (x : Vec) (tS sS tA sA : Fin 3→ℕ) (tD sD : Fin 5→ℕ)
 (hS:∀i,Runs S (RedundantGridTable.encode (x i)) (RedundantGridTable.encode (square x i)) (tS i) (sS i))
 (hA:∀i,Runs A (RedundantGridTable.encode (x i)) (RedundantGridTable.encode (absFrac (x i))) (tA i) (sA i))
 (hD:∀i,Runs D (RedundantGridTable.encode (addInputLeft x i)++RedundantGridTable.encode (addInputRight x i))
  (RedundantGridTable.encode (addOutput x i)) (tD i) (sD i)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) (initial x) ⟨none,default,finalState x⟩ (budget x tS tA tD) := by
 let T0:=coordinates x
 let T1:=copied T0 0
 let T2:=unaryResult T1 (.duplicate 0) (.square 0) (RedundantGridTable.encode (square x 0))
 let T3:=unaryResult T2 (.coordinate 0) (.absolute 0) (RedundantGridTable.encode (absFrac (x 0)))
 let T4:=copied T3 1
 let T5:=unaryResult T4 (.duplicate 1) (.square 1) (RedundantGridTable.encode (square x 1))
 let T6:=unaryResult T5 (.coordinate 1) (.absolute 1) (RedundantGridTable.encode (absFrac (x 1)))
 let T7:=copied T6 2
 let T8:=unaryResult T7 (.duplicate 2) (.square 2) (RedundantGridTable.encode (square x 2))
 let T9:=unaryResult T8 (.coordinate 2) (.absolute 2) (RedundantGridTable.encode (absFrac (x 2)))
 let T10:=binaryResult T9 0 (RedundantGridTable.encode (addOutput x 0))
 let T11:=binaryResult T10 1 (RedundantGridTable.encode (addOutput x 1))
 let T12:=binaryResult T11 2 (RedundantGridTable.encode (addOutput x 2))
 let T13:=binaryResult T12 3 (RedundantGridTable.encode (addOutput x 3))
 let T14:=Function.update T13 .one (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).reverse
 let T15:=binaryResult T14 4 (RedundantGridTable.encode (addOutput x 4))
 let T16:=packed T15 (output x)
 have e0:=front_call S A D x
 have e1:=copy_call S A D 0 T0 (RedundantGridTable.encode (x 0)) (by rfl) (by rfl)
 have e2:=unary_call S A D S (.duplicate 0) (.square 0) (by decide) (Label.square 0) (.absolute 0 default) (fun _=>rfl)
  T1 (RedundantGridTable.encode (x 0)) (RedundantGridTable.encode (square x 0)) (tS 0) (sS 0)
  (by rfl) (by rfl) (hS 0)
 have e3:=unary_call S A D A (.coordinate 0) (.absolute 0) (by decide) (Label.absolute 0) (afterAbs 0) (fun _=>rfl)
  T2 (RedundantGridTable.encode (x 0)) (RedundantGridTable.encode (absFrac (x 0))) (tA 0) (sA 0)
  (by rfl) (by rfl) (hA 0)
 have e4:=copy_call S A D 1 T3 (RedundantGridTable.encode (x 1)) (by rfl) (by rfl)
 have e5:=unary_call S A D S (.duplicate 1) (.square 1) (by decide) (Label.square 1) (.absolute 1 default) (fun _=>rfl)
  T4 (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (square x 1)) (tS 1) (sS 1)
  (by rfl) (by rfl) (hS 1)
 have e6:=unary_call S A D A (.coordinate 1) (.absolute 1) (by decide) (Label.absolute 1) (afterAbs 1) (fun _=>rfl)
  T5 (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (absFrac (x 1))) (tA 1) (sA 1)
  (by rfl) (by rfl) (hA 1)
 have e7:=copy_call S A D 2 T6 (RedundantGridTable.encode (x 2)) (by rfl) (by rfl)
 have e8:=unary_call S A D S (.duplicate 2) (.square 2) (by decide) (Label.square 2) (.absolute 2 default) (fun _=>rfl)
  T7 (RedundantGridTable.encode (x 2)) (RedundantGridTable.encode (square x 2)) (tS 2) (sS 2)
  (by rfl) (by rfl) (hS 2)
 have e9:=unary_call S A D A (.coordinate 2) (.absolute 2) (by decide) (Label.absolute 2) (afterAbs 2) (fun _=>rfl)
  T8 (RedundantGridTable.encode (x 2)) (RedundantGridTable.encode (absFrac (x 2))) (tA 2) (sA 2)
  (by rfl) (by rfl) (hA 2)
 have e10:=binary_call S A D 0 T9 (RedundantGridTable.encode (addInputLeft x 0))
  (RedundantGridTable.encode (addInputRight x 0)) (RedundantGridTable.encode (addOutput x 0)) (tD 0) (sD 0)
  (by rfl) (by rfl) (by rfl) (hD 0)
 have e11:=binary_call S A D 1 T10 (RedundantGridTable.encode (addInputLeft x 1))
  (RedundantGridTable.encode (addInputRight x 1)) (RedundantGridTable.encode (addOutput x 1)) (tD 1) (sD 1)
  (by rfl) (by rfl) (by rfl) (hD 1)
 have e12:=binary_call S A D 2 T11 (RedundantGridTable.encode (addInputLeft x 2))
  (RedundantGridTable.encode (addInputRight x 2)) (RedundantGridTable.encode (addOutput x 2)) (tD 2) (sD 2)
  (by rfl) (by rfl) (by rfl) (hD 2)
 have e13:=binary_call S A D 3 T12 (RedundantGridTable.encode (addInputLeft x 3))
  (RedundantGridTable.encode (addInputRight x 3)) (RedundantGridTable.encode (addOutput x 3)) (tD 3) (sD 3)
  (by rfl) (by rfl) (by rfl) (hD 3)
 have e14:=literal_call S A D T13 (by rfl)
 have e15:=binary_call S A D 4 T14 (RedundantGridTable.encode (addInputLeft x 4))
  (RedundantGridTable.encode (addInputRight x 4)) (RedundantGridTable.encode (addOutput x 4)) (tD 4) (sD 4)
  (by rfl) (by rfl) (by rfl) (hD 4)
 have e16:=pack_call S A D T15 (RedundantGridTable.encode (norm x)) (RedundantGridTable.encode (radius x))
  (by rfl) (by rfl) (by rfl)
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S A D) ⟨some .done,default,state T16⟩
  ⟨none,default,state T16⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((((((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12).trans e13).trans e14).trans e15).trans e16)).trans ed
 have hf:state T16=finalState x:=by
  funext k
  cases k with
  | bank r=>
    cases r <;> try (rename_i i;fin_cases i)
    all_goals rfl
  | front k=>rfl
  | copy k=>rfl
  | unary k=>rfl
  | binary k=>rfl
  | pack k=>rfl

 rw [hf] at ee
 apply ee.mono
 rw [budget_expanded]

 omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorNormRadius
