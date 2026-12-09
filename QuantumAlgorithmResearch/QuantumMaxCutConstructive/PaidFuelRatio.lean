import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorTripleInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The actual original ratio 8*(R/rho+1)/delta. The sole twelve-field
input is parsed once. Four actual binary calls consume all arguments;
one and eight are physically written at their respective stages. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFuelRatio
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational FuelRatioData
inductive Bank where
 | raw | coordinate (i : Fin 3) | quotient | one | plus | eight | scaled | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | front (k : PaidVectorTripleInput.Slot) | binary (k : PaidBinaryMachineCall.Slot)
 deriving DecidableEq,Fintype
inductive Label (qD qA qM : ℕ) where
 | front (l : PaidVectorTripleInput.Label) | quotient (l : PaidBinaryMachineCall.Label qD)
 | literal (b : Bool) | addition (l : PaidBinaryMachineCall.Label qA)
 | product (l : PaidBinaryMachineCall.Label qM) | ratio (l : PaidBinaryMachineCall.Label qD) | done
 deriving DecidableEq,Fintype
instance (qD qA qM : ℕ) : Inhabited (Label qD qA qM) := ⟨.front default⟩
abbrev Local := PaidVectorTripleInput.Local × PaidBinaryMachineCall.Local
abbrev Config (qD qA qM : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qD qA qM) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := FuelRatioData.encode
abbrev output := FuelRatioData.output

def state (T : Store) : Slot→Bits | .bank b=>T b | _=>[]
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidVectorTripleInput.Local) : Local := (w,v.2)
def getBinary (v : Local) := v.2
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,w)
def frontCode : PaidVectorTripleInput.Slot→Slot
 | .raw=>.bank .raw | .coordinate i=>.bank (.coordinate i) | k=>.front k
def leftBank : Fin 4→Bank | 0=>.coordinate 1 | 1=>.quotient | 2=>.eight | _=>.scaled
def rightBank : Fin 4→Bank | 0=>.coordinate 0 | 1=>.one | 2=>.plus | _=>.coordinate 2
def resultBank : Fin 4→Bank | 0=>.quotient | 1=>.plus | 2=>.scaled | _=>.output
def binaryCode (i : Fin 4) : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.bank (leftBank i) | .handoff .second=>.bank (rightBank i)
 | .call .output=>.bank (resultBank i) | k=>.binary k
def literalBank (b : Bool) : Bank := if b then .eight else .one
def literalWord (b : Bool) := RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (if b then 8 else 1))
def literalFee (b : Bool) : ℕ := if b then 226 else 82
def literalNext {qD qA qM : ℕ} (b : Bool) : Label qD qA qM := if b then .product default else .addition default

def program {qD qA qM : ℕ}
 (D : TM0.Machine Symbol (Fin (qD+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (M : TM0.Machine Symbol (Fin (qM+1))) :
 Label qD qA qM→TM2.Stmt (fun _ : Slot=>Bool) (Label qD qA qM) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.quotient default) getFront putFront (PaidVectorTripleInput.program l)
 | .quotient l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode 0) Label.quotient (.literal false) getBinary putBinary (PaidBinaryMachineCall.program D l)
 | .literal b=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank (literalBank b)) (literalWord b) (.goto (fun _=>literalNext b))
 | .addition l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode 1) Label.addition (.literal true) getBinary putBinary (PaidBinaryMachineCall.program A l)
 | .product l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode 2) Label.product (.ratio default) getBinary putBinary (PaidBinaryMachineCall.program M l)
 | .ratio l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode 3) Label.ratio .done getBinary putBinary (PaidBinaryMachineCall.program D l)
 | .done=>.load (fun _=>default) .halt

def coordinates (x : Vec) : Store | .coordinate i=>(RedundantGridTable.encode (x i)).reverse | _=>[]
def initial {qD qA qM : ℕ} (x : Vec) : Config qD qA qM := TM2.init rawSlot (input x).reverse
def finalState (x : Vec) : Slot→Bits := Function.update (fun _=>[]) outputSlot (output x).reverse
def updated (T : Store) (i : Fin 4) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T (leftBank i) []) (rightBank i) []) (resultBank i) word.reverse

def budget (x : Vec) (tD tA tM : ℕ) := PaidVectorTripleInput.budget x+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (x 0)) tD+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode (FuelRatioData.quotient x)) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)) tA+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)) (RedundantGridTable.encode (FuelRatioData.plus x)) tM+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode (FuelRatioData.scaled x)) (RedundantGridTable.encode (x 2)) tD+
 82+226+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qD qA qM : ℕ}
variable (D : TM0.Machine Symbol (Fin (qD+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (M : TM0.Machine Symbol (Fin (qM+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qD qA qM) (ret : Label qD qA qM)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (P : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program D A M (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
 (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l,get default,s⟩ ⟨none,get default,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D A M) ⟨some (labels l),default,X⟩ ⟨some ret,default,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp P (program D A M) hcode default ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem frontCode_inj : Function.Injective frontCode := by
 intro a b h;cases a <;> cases b <;> simp_all [frontCode]
private theorem binaryCode_inj (i : Fin 4) : Function.Injective (binaryCode i) := by
 fin_cases i <;> intro a b h <;> cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;>
  simp_all [binaryCode,leftBank,rightBank,resultBank]

private theorem front_call (x : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D A M) (initial x)
 ⟨some (.quotient default),default,state (coordinates x)⟩ (PaidVectorTripleInput.budget x) := by
 have hi:(initial x : Config qD qA qM)=
  ⟨some (.front default),default,state (Function.update (fun _=>[]) .raw (input x).reverse)⟩:=by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift D A M frontCode frontCode_inj Label.front (.quotient default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidVectorTripleInput.program (fun _=>rfl)
  _ _ _ _ default _ (PaidVectorTripleInput.source_exec x) (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl) ?_
 intro k hk;cases k with
 | bank r=>cases r <;> first | rfl | exact (hk .raw rfl).elim | exact (hk (.coordinate _) rfl).elim
 | front k=>cases k <;> rfl
 | binary k=>rfl

private theorem binary_call {q : ℕ} (N : TM0.Machine Symbol (Fin (q+1)))
 (i : Fin 4) (labels : PaidBinaryMachineCall.Label q→Label qD qA qM) (ret : Label qD qA qM)
 (hcode:∀l,program D A M (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode i) labels ret getBinary putBinary (PaidBinaryMachineCall.program N l))
 (T : Store) (left right out : Bits) (time space : ℕ)
 (hl:T (leftBank i)=left.reverse) (hr:T (rightBank i)=right.reverse) (ho:T (resultBank i)=[])
 (h:Runs N (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D A M) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (updated T i out)⟩ (PaidBinaryMachineCall.budget left right time) := by
 refine lift D A M (binaryCode i) (binaryCode_inj i) labels ret getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program N) hcode
  _ _ _ _ default _ (PaidBinaryMachineCall.source_exec N left right out time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hl,hr]
   | call k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,ho]
 · intro k;fin_cases i <;> cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,updated,leftBank,rightBank,resultBank,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
   | call k=>cases k <;> simp [state,binaryCode,updated,leftBank,rightBank,resultBank,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
 · intro k hk;cases k with
   | bank b=>
     have hl:b≠leftBank i:=by intro he;apply hk (.handoff .first);subst b;rfl
     have hr:b≠rightBank i:=by intro he;apply hk (.handoff .second);subst b;rfl
     have ho:b≠resultBank i:=by intro he;apply hk (.call .output);subst b;rfl
     simp [state,updated,hl,hr,ho]
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | _=>rfl

private theorem literal_call (T : Store) (b : Bool) (h:T (literalBank b)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D A M) ⟨some (.literal b),default,state T⟩
 ⟨some (literalNext b),default,state (Function.update T (literalBank b) (literalWord b).reverse)⟩ (literalFee b) := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one];simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2;funext k;cases k <;> simp [state,Function.update_apply,h]
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,h,literalFee,literalWord,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat,RedundantGridTable.encode,natBits_length]
   norm_num [show (8:ℕ).bits.length=4 from rfl]

/-- All four auxiliary runs are on words physically present at the matching
stage. The uniform division machine is invoked twice with its complete fee. -/
theorem source_exec (x : Vec) (tD sD tA sA tM sM : ℕ)
 (hDiv1:Runs D (FuelRatioData.quotientInput x) (RedundantGridTable.encode (FuelRatioData.quotient x)) tD sD)
 (hAdd:Runs A (FuelRatioData.plusInput x) (RedundantGridTable.encode (FuelRatioData.plus x)) tA sA)
 (hMul:Runs M (FuelRatioData.scaledInput x) (RedundantGridTable.encode (FuelRatioData.scaled x)) tM sM)
 (hDiv2:Runs D (FuelRatioData.ratioInput x) (output x) tD sD) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D A M) (initial x) ⟨none,default,finalState x⟩ (budget x tD tA tM) := by
 let T0:=coordinates x
 let T1:=updated T0 0 (RedundantGridTable.encode (FuelRatioData.quotient x))
 let T2:=Function.update T1 (literalBank false) (literalWord false).reverse
 let T3:=updated T2 1 (RedundantGridTable.encode (FuelRatioData.plus x))
 let T4:=Function.update T3 (literalBank true) (literalWord true).reverse
 let T5:=updated T4 2 (RedundantGridTable.encode (FuelRatioData.scaled x))
 let T6:=updated T5 3 (output x)
 have e0:=front_call D A M x
 have e1:=binary_call D A M D 0 Label.quotient (.literal false) (fun _=>rfl) T0
  (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (x 0))
  (RedundantGridTable.encode (FuelRatioData.quotient x)) tD sD rfl rfl rfl hDiv1
 have e2:=literal_call D A M T1 false rfl
 have e3:=binary_call D A M A 1 Label.addition (.literal true) (fun _=>rfl) T2
  (RedundantGridTable.encode (FuelRatioData.quotient x)) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))
  (RedundantGridTable.encode (FuelRatioData.plus x)) tA sA rfl rfl rfl hAdd
 have e4:=literal_call D A M T3 true rfl
 have e5:=binary_call D A M M 2 Label.product (.ratio default) (fun _=>rfl) T4
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)) (RedundantGridTable.encode (FuelRatioData.plus x))
  (RedundantGridTable.encode (FuelRatioData.scaled x)) tM sM rfl rfl rfl hMul
 have e6:=binary_call D A M D 3 Label.ratio .done (fun _=>rfl) T5
  (RedundantGridTable.encode (FuelRatioData.scaled x)) (RedundantGridTable.encode (x 2)) (output x) tD sD rfl rfl rfl hDiv2
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D A M) ⟨some .done,default,state T6⟩ ⟨none,default,state T6⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans ed
 have hf:state T6=finalState x:=by
  funext k;cases k with
  | bank b=>cases b <;> try (rename_i i;fin_cases i)
            all_goals rfl
  | _=>rfl
 rw [hf] at ee
 apply ee.mono
 unfold budget

 rw [show literalFee false=82 from rfl,show literalFee true=226 from rfl]
 omega

theorem output_only (x : Vec) : finalState x outputSlot=(output x).reverse := by simp [finalState]
theorem outside (x : Vec) (k : Slot) (h:k≠outputSlot) : finalState x k=[] := by simp [finalState,h]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFuelRatio
