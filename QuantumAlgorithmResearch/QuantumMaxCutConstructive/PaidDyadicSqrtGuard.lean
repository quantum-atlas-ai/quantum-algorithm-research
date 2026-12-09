import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSquare
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionStrictComparison
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtGuardData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The original six natural fields feed two real natural-square calls,
then an actual product and strict comparison. No computed intermediate tape
or supplied execution is part of the final raw guard contract. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtGuard
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
inductive Slot where
 | front (k : PaidDyadicSqrtInput.Slot) | square (which : Bool) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | product (k : PaidBinaryMachineCall.Slot) | compare (k : PaidBinaryMachineCall.Slot)
 deriving DecidableEq,Fintype
inductive Label (qS qP qC : ℕ) where
 | front (l : PaidDyadicSqrtInput.Label) | square (which : Bool) (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qS)
 | product (l : PaidBinaryMachineCall.Label qP) | compare (l : PaidBinaryMachineCall.Label qC) | done
 deriving DecidableEq,Fintype
instance (qS qP qC : ℕ) : Inhabited (Label qS qP qC) := ⟨.front default⟩
abbrev Local := PaidDyadicSqrtInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidBinaryMachineCall.Local
abbrev Config (qS qP qC : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qS qP qC) Local
abbrev rawSlot : Slot := .front PaidDyadicSqrtInput.rawSlot
abbrev outputSlot : Slot := .compare PaidBinaryMachineCall.outputSlot

def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidDyadicSqrtInput.Local) : Local := (w,v.2)
def getSquare (v : Local) := v.2.1
def putSquare (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w,v.2.2)
def getBinary (v : Local) := v.2.2
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,w)
def squareCode (which : Bool) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.front (if which then PaidDyadicSqrtInput.denominatorSlot else PaidDyadicSqrtInput.lowerSlot)
 | k=>.square which k
def productCode : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.front PaidDyadicSqrtInput.qSlot
 | .handoff .second=>.square true Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | k=>.product k
def compareCode : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.product PaidBinaryMachineCall.outputSlot
 | .handoff .second=>.square false Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | k=>.compare k

def program {qS qP qC : ℕ}
 (S : TM0.Machine Symbol (Fin (qS+1))) (P : TM0.Machine Symbol (Fin (qP+1))) (C : TM0.Machine Symbol (Fin (qC+1))) :
 Label qS qP qC→TM2.Stmt (fun _ : Slot=>Bool) (Label qS qP qC) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.square false default) getFront putFront (PaidDyadicSqrtInput.program l)
 | .square which l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (squareCode which) (Label.square which)
   (if which then .product default else .square true default) getSquare putSquare (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S l)
 | .product l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt productCode Label.product (.compare default) getBinary putBinary (PaidBinaryMachineCall.program P l)
 | .compare l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt compareCode Label.compare .done getBinary putBinary (PaidBinaryMachineCall.program C l)
 | .done=>.load (fun _=>default) .halt

def frontBanks (raw q c d : Bits) : PaidDyadicSqrtInput.Slot→Bits :=
 Function.update (Function.update (Function.update (Function.update (fun _=>[]) PaidDyadicSqrtInput.rawSlot raw)
  PaidDyadicSqrtInput.qSlot q) PaidDyadicSqrtInput.lowerSlot c) PaidDyadicSqrtInput.denominatorSlot d

def state (raw q c d cs ds product flag : Bits) : Slot→Bits
 | .front k=>frontBanks raw q c d k
 | .square false .output=>cs | .square true .output=>ds
 | .product (.call .output)=>product | .compare (.call .output)=>flag | _=>[]
def initial {qS qP qC : ℕ} (q : Frac) (c d : ℕ) : Config qS qP qC :=
 TM2.init rawSlot (DyadicSqrtGuardData.input q c d).reverse
def finalState (q : Frac) (c d : ℕ) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot [DyadicSqrtGuardData.flag q c d]

def squareTime (CS n : ℕ) := CS*(1+(natBits n).length)^3
def productTime (CP : ℕ) (q : Frac) (d : ℕ) :=
 CP*(1+(RedundantGridTable.encode q++RedundantGridTable.encode (DyadicSqrtGuardData.square d)).length)^3
def compareTime (CC : ℕ) (q : Frac) (c d : ℕ) :=
 CC*(1+(RedundantGridTable.encode (DyadicSqrtGuardData.product q d)++
 RedundantGridTable.encode (DyadicSqrtGuardData.square c)).length)^6

def budget (CS CP CC : ℕ) (q : Frac) (c d : ℕ) := PaidDyadicSqrtInput.budget q c d+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits c).length (squareTime CS c)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits d).length (squareTime CS d)+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode q) (RedundantGridTable.encode (DyadicSqrtGuardData.square d)) (productTime CP q d)+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode (DyadicSqrtGuardData.product q d))
  (RedundantGridTable.encode (DyadicSqrtGuardData.square c)) (compareTime CC q c d)+1

private theorem frontBanks_empty (raw : Bits) : frontBanks raw [] [] []=
 Function.update (fun _=>[]) PaidDyadicSqrtInput.rawSlot raw := by
 funext k
 cases k with
 | field i=>fin_cases i <;> simp [frontBanks,PaidDyadicSqrtInput.rawSlot,PaidDyadicSqrtInput.qSlot,PaidDyadicSqrtInput.lowerSlot,PaidDyadicSqrtInput.denominatorSlot]
 | pack j=>cases j <;> simp [frontBanks,PaidDyadicSqrtInput.rawSlot,PaidDyadicSqrtInput.qSlot,PaidDyadicSqrtInput.lowerSlot,PaidDyadicSqrtInput.denominatorSlot]
 | _=>simp [frontBanks,PaidDyadicSqrtInput.rawSlot,PaidDyadicSqrtInput.qSlot,PaidDyadicSqrtInput.lowerSlot,PaidDyadicSqrtInput.denominatorSlot]
private theorem frontBanks_final (q : Frac) (c d : ℕ) :
 frontBanks [] (RedundantGridTable.encode q).reverse (natBits c).reverse (natBits d).reverse=PaidDyadicSqrtInput.finalState q c d := by
 rw [PaidDyadicSqrtInput.finalState_eq_updates]
 unfold frontBanks
 congr 3
 funext k;simp

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qS qP qC : ℕ}
variable (S : TM0.Machine Symbol (Fin (qS+1))) (P : TM0.Machine Symbol (Fin (qP+1))) (C : TM0.Machine Symbol (Fin (qC+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qS qP qC) (ret : Label qS qP qC)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program S P C (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S P C) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program S P C) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem squareCode_inj (w : Bool) : Function.Injective (squareCode w) := by
 intro a b h;cases w <;> cases a <;> cases b <;> simp_all [squareCode]
private theorem productCode_inj : Function.Injective productCode := by
 decide
private theorem compareCode_inj : Function.Injective compareCode := by
 decide

private theorem front_call (q : Frac) (c d : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S P C) (initial q c d)
  ⟨some (.square false default),default,state [] (RedundantGridTable.encode q).reverse (natBits c).reverse (natBits d).reverse [] [] [] []⟩
  (PaidDyadicSqrtInput.budget q c d) := by
 have hi : (initial q c d : Config qS qP qC)=
  ⟨some (.front default),default,state (DyadicSqrtGuardData.input q c d).reverse [] [] [] [] [] [] []⟩ := by
  unfold initial TM2.init
  congr 1;funext k;cases k with
  | front k=>simp [state,frontBanks_empty,rawSlot,Function.update_apply]
  | square w k=>cases w <;> cases k <;> simp [state,rawSlot]
  | product k=>cases k with | handoff j=>cases j <;> simp [state,rawSlot] | call j=>cases j <;> simp [state,rawSlot]
  | compare k=>cases k with | handoff j=>cases j <;> simp [state,rawSlot] | call j=>cases j <;> simp [state,rawSlot]
 rw [hi]
 refine lift S P C Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.square false default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidDyadicSqrtInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidDyadicSqrtInput.source_exec q c d) ?_ ?_ ?_
 · intro k
   change frontBanks _ [] [] [] k=(PaidDyadicSqrtInput.initial q c d).stk k
   rw [frontBanks_empty]
   rfl
 · intro k;change frontBanks _ _ _ _ k=_;rw [frontBanks_final]
 · intro j hj;cases j with
   | front k=>exact (hj k rfl).elim
   | square w k=>cases w <;> cases k <;> rfl
   | product k=>cases k with | handoff j=>cases j <;> rfl | call j=>cases j <;> rfl
   | compare k=>cases k with | handoff j=>cases j <;> rfl | call j=>cases j <;> rfl

private theorem square_call (w : Bool) (qword cword dword cs : Bits)
 (n : ℕ) (time space : ℕ)
 (h : Runs S (natBits n) (RedundantGridTable.encode (DyadicSqrtGuardData.square n)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S P C)
  ⟨some (.square w default),default,
   if w then state [] qword cword (natBits n).reverse cs [] [] []
   else state [] qword (natBits n).reverse dword [] [] [] []⟩
  ⟨some (if w then .product default else .square true default),default,
   if w then state [] qword cword [] cs (RedundantGridTable.encode (DyadicSqrtGuardData.square n)).reverse [] []
   else state [] qword [] dword (RedundantGridTable.encode (DyadicSqrtGuardData.square n)).reverse [] [] []⟩
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits n).length time) := by
 refine lift S P C (squareCode w) (squareCode_inj w) (Label.square w)
  (if w then .product default else .square true default) getSquare putSquare
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S) (fun _=>rfl)
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec S _ _ time space h) ?_ ?_ ?_
 · intro k;cases w <;> cases k <;> simp [state,squareCode,frontBanks,PaidDyadicSqrtInput.lowerSlot,PaidDyadicSqrtInput.denominatorSlot,PaidDyadicSqrtInput.qSlot,PaidDyadicSqrtInput.rawSlot]
 · intro k;cases w <;> cases k <;> simp [state,squareCode,frontBanks]
 · intro j hj;cases j with
   | front k=>
     have hk:k≠(if w then PaidDyadicSqrtInput.denominatorSlot else PaidDyadicSqrtInput.lowerSlot) := by
      intro hk;apply hj .raw;subst k;rfl
     cases w <;> simp_all [state,frontBanks,Function.update_apply]
   | square v k=>cases w <;> cases v <;> cases k <;> first | rfl | exact (hj .output rfl).elim
   | product k=>cases w <;> cases k with | handoff j=>cases j <;> rfl | call j=>cases j <;> rfl
   | compare k=>cases w <;> cases k with | handoff j=>cases j <;> rfl | call j=>cases j <;> rfl

private theorem product_call (q : Frac) (c d : ℕ) (time space : ℕ)
 (h : Runs P (RedundantGridTable.encode q++RedundantGridTable.encode (DyadicSqrtGuardData.square d))
  (RedundantGridTable.encode (DyadicSqrtGuardData.product q d)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S P C)
  ⟨some (.product default),default,state [] (RedundantGridTable.encode q).reverse [] []
   (RedundantGridTable.encode (DyadicSqrtGuardData.square c)).reverse (RedundantGridTable.encode (DyadicSqrtGuardData.square d)).reverse [] []⟩
  ⟨some (.compare default),default,state [] [] [] []
   (RedundantGridTable.encode (DyadicSqrtGuardData.square c)).reverse [] (RedundantGridTable.encode (DyadicSqrtGuardData.product q d)).reverse []⟩
  (PaidBinaryMachineCall.budget (RedundantGridTable.encode q) (RedundantGridTable.encode (DyadicSqrtGuardData.square d)) time) := by
 refine lift S P C productCode productCode_inj Label.product (.compare default) getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program P) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec P _ _ _ time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff k=>cases k <;> simp [productCode,state,frontBanks,PaidBinaryMachineCall.state,PaidDyadicSqrtInput.qSlot,PaidDyadicSqrtInput.lowerSlot,PaidDyadicSqrtInput.denominatorSlot,PaidDyadicSqrtInput.rawSlot]
   | call k=>cases k <;> rfl
 · intro k;cases k with
   | handoff k=>cases k <;> simp [productCode,state,frontBanks,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
   | call k=>cases k <;> rfl
 · intro j hj;cases j with
   | front k=>
     have hk:k≠PaidDyadicSqrtInput.qSlot:=by intro hk;apply hj (.handoff .first);subst k;rfl
     simp [state,frontBanks,Function.update_apply,hk]
   | square w k=>cases w <;> cases k <;> first | rfl | exact (hj (.handoff .second) rfl).elim
   | product k=>cases k with
     | handoff j=>cases j <;> rfl
     | call j=>cases j <;> first | rfl | exact (hj (.call .output) rfl).elim
   | compare k=>cases k with | handoff j=>cases j <;> rfl | call j=>cases j <;> rfl

private theorem compare_call (q : Frac) (c d : ℕ) (time space : ℕ)
 (h : Runs C (RedundantGridTable.encode (DyadicSqrtGuardData.product q d)++RedundantGridTable.encode (DyadicSqrtGuardData.square c))
  [DyadicSqrtGuardData.flag q c d] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S P C)
  ⟨some (.compare default),default,state [] [] [] []
   (RedundantGridTable.encode (DyadicSqrtGuardData.square c)).reverse [] (RedundantGridTable.encode (DyadicSqrtGuardData.product q d)).reverse []⟩
  ⟨some .done,default,state [] [] [] [] [] [] [] [DyadicSqrtGuardData.flag q c d]⟩
  (PaidBinaryMachineCall.budget (RedundantGridTable.encode (DyadicSqrtGuardData.product q d))
   (RedundantGridTable.encode (DyadicSqrtGuardData.square c)) time) := by
 refine lift S P C compareCode compareCode_inj Label.compare .done getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program C) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec C _ _ _ time space h) ?_ ?_ ?_
 · intro k;cases k with | handoff j=>cases j <;> rfl | call j=>cases j <;> rfl
 · intro k;cases k with | handoff j=>cases j <;> rfl | call j=>cases j <;> rfl
 · intro j hj;cases j with
   | front k=>rfl
   | square w k=>cases w <;> cases k <;> first | rfl | exact (hj (.handoff .second) rfl).elim
   | product k=>cases k with
     | handoff j=>cases j <;> rfl
     | call j=>cases j <;> first | rfl | exact (hj (.handoff .first) rfl).elim
   | compare k=>cases k with
     | handoff j=>cases j <;> rfl
     | call j=>cases j <;> first | rfl | exact (hj (.call .output) rfl).elim

private theorem clean_state (flag : Bool) : state [] [] [] [] [] [] [] [flag]=Function.update (fun _=>[]) outputSlot [flag] := by
 funext k;cases k with
 | front k=>simp [state,frontBanks_empty,outputSlot]
 | square w k=>cases w <;> cases k <;> simp [state,outputSlot]
 | product k=>cases k with | handoff j=>cases j <;> simp [state,outputSlot] | call j=>cases j <;> simp [state,outputSlot]
 | compare k=>cases k with | handoff j=>cases j <;> simp [state,outputSlot] | call j=>cases j <;> simp [state,outputSlot]

/-- All middle words come from the preceding real executions. The auxiliary
uniform child contracts are discharged internally by `raw_guard`. -/
theorem source_exec (CS CP CC : ℕ)
 (hS : ∀ n,Runs S (natBits n) (RedundantGridTable.encode (DyadicSqrtGuardData.square n)) (squareTime CS n) (squareTime CS n))
 (hP : ∀ x y : Frac,Runs P (RedundantGridTable.encode x++RedundantGridTable.encode y)
  (RedundantGridTable.encode (mul x y)) (CP*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^3)
  (CP*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^3))
 (hC : ∀ x y : Frac,Runs C (RedundantGridTable.encode x++RedundantGridTable.encode y)
  [RedundantOrder.lt x y] (CC*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6)
  (CC*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6))
 (q : Frac) (c d : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S P C) (initial q c d) ⟨none,default,finalState q c d⟩ (budget CS CP CC q c d) := by
 have e0:=front_call S P C q c d
 have e1:=square_call S P C false (RedundantGridTable.encode q).reverse [] (natBits d).reverse [] c _ _ (hS c)
 have e2:=square_call S P C true (RedundantGridTable.encode q).reverse [] [] (RedundantGridTable.encode (DyadicSqrtGuardData.square c)).reverse d _ _ (hS d)
 have e3:=product_call S P C q c d _ _ (hP q (DyadicSqrtGuardData.square d))
 have e4:=compare_call S P C q c d _ _ (hC (DyadicSqrtGuardData.product q d) (DyadicSqrtGuardData.square c))
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program S P C) ⟨some .done,default,state [] [] [] [] [] [] [] [DyadicSqrtGuardData.flag q c d]⟩
  ⟨none,default,state [] [] [] [] [] [] [] [DyadicSqrtGuardData.flag q c d]⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans ed
 rw [clean_state] at ee
 exact ee

theorem output (q : Frac) (c d : ℕ) : finalState q c d outputSlot=[DyadicSqrtGuardData.flag q c d] := by simp [finalState]

structure Constants where
 square : ℕ
 product : ℕ
 compare : ℕ

def sourceSize (P : Constants) (n : ℕ) :=
 let W:=DyadicSqrtGuardData.width n
 10000*(1+n)^2+2*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.square*(1+W)^3)+200*(1+W)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.product*(1+W)^3)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.compare*(1+W)^6)+3

def sizeBudget (P : Constants) (n : ℕ) := (1+n)^2+sourceSize P n+4

private theorem raw_budget_mono {m n t u : ℕ} (hm : m ≤ n) (ht : t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

private theorem binary_budget_bound (left right : Bits) (time cap W : ℕ)
 (hl : left.length ≤ W) (hr : right.length ≤ W) (hj : (left++right).length ≤ W) (ht : time ≤ cap) :
 PaidBinaryMachineCall.budget left right time ≤
 100*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W cap+1 := by
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa only [List.length_reverse] using hl) (by simpa only [List.length_reverse] using hr)
 have hc:=raw_budget_mono (by simpa only [List.length_append] using hj) ht
 unfold PaidBinaryMachineCall.budget
 omega

theorem budget_bound (P : Constants) (q : Frac) (c d : ℕ) :
 budget P.square P.product P.compare q c d ≤ sourceSize P (DyadicSqrtGuardData.input q c d).length := by
 let n:=(DyadicSqrtGuardData.input q c d).length
 let W:=DyadicSqrtGuardData.width n
 obtain ⟨hq,hc,hd,hcs,hds,hprod,hpi,hci⟩:=DyadicSqrtGuardData.codec_lengths q c d
 change _ ≤ W at hq hc hd hcs hds hprod hpi hci
 have hsC:=raw_budget_mono hc (Nat.mul_le_mul_left P.square (Nat.pow_le_pow_left (Nat.add_le_add_left hc 1) 3))
 have hsD:=raw_budget_mono hd (Nat.mul_le_mul_left P.square (Nat.pow_le_pow_left (Nat.add_le_add_left hd 1) 3))
 have hp:=binary_budget_bound (RedundantGridTable.encode q) (RedundantGridTable.encode (DyadicSqrtGuardData.square d))
  (productTime P.product q d) (P.product*(1+W)^3) W hq hds hpi
  (Nat.mul_le_mul_left P.product (Nat.pow_le_pow_left (Nat.add_le_add_left hpi 1) 3))
 have hcmp:=binary_budget_bound (RedundantGridTable.encode (DyadicSqrtGuardData.product q d)) (RedundantGridTable.encode (DyadicSqrtGuardData.square c))
  (compareTime P.compare q c d) (P.compare*(1+W)^6) W hprod hcs hci
  (Nat.mul_le_mul_left P.compare (Nat.pow_le_pow_left (Nat.add_le_add_left hci 1) 6))
 unfold budget sourceSize PaidDyadicSqrtInput.budget PaidDyadicSqrtInput.budgetCoefficient
 change 10000*(1+n)^2+_+_+_+_+1 ≤
 10000*(1+n)^2+2*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.square*(1+W)^3)+200*(1+W)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.product*(1+W)^3)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.compare*(1+W)^6)+3
 change Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits c).length (squareTime P.square c) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.square*(1+W)^3) at hsC
 change Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits d).length (squareTime P.square d) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.square*(1+W)^3) at hsD
 omega

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (hm : m ≤ n) :
 sizeBudget P m ≤ sizeBudget P n := by
 unfold sizeBudget sourceSize DyadicSqrtGuardData.width Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 dsimp only
 gcongr

/-- One actual machine precedes every original fraction and natural pair.
All three child machines are internally selected; the only output is the
strict guard flag, with equality returning false. -/
theorem raw_guard :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Frac) (c d : ℕ),Runs M (DyadicSqrtGuardData.input q c d) [DyadicSqrtGuardData.flag q c d]
  (coef*sizeBudget P (DyadicSqrtGuardData.input q c d).length)
  (coef*sizeBudget P (DyadicSqrtGuardData.input q c d).length) := by
 obtain ⟨statesS,CS,MS,hCS,hS⟩:=PaidNaturalSquare.raw_fraction_square
 obtain ⟨statesP,CP,MP,hCP,hP⟩:=PaidRedundantFractionProduct.raw_product
 obtain ⟨statesC,CC,MC,hCC,hC⟩:=PaidFractionStrictComparison.raw_compare
 let P:Constants:=⟨CS,CP,CC⟩
 have hC' : ∀ x y : Frac,Runs MC (RedundantGridTable.encode x++RedundantGridTable.encode y)
  [RedundantOrder.lt x y] (CC*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6)
  (CC*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6) := by
  intro x y
  simpa only [RedundantOrder.lt_spec] using hC x y
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program MS MP MC) rawSlot outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q c d
 obtain ⟨ticks,hrun,hclock⟩:=source_exec MS MP MC CS CP CC hS hP hC' q c d
 have hh:=hM (DyadicSqrtGuardData.input q c d) [DyadicSqrtGuardData.flag q c d] ticks default hrun
 have hb:=budget_bound P q c d
 have hf : coef*((1+(DyadicSqrtGuardData.input q c d).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program MS MP MC) ticks
   (TM2.init rawSlot (DyadicSqrtGuardData.input q c d).reverse)+
  (1+([DyadicSqrtGuardData.flag q c d]:Bits).length)^2) ≤
  coef*sizeBudget P (DyadicSqrtGuardData.input q c d).length := by
  apply Nat.mul_le_mul_left
  simp only [List.length_singleton]
  unfold sizeBudget
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program MS MP MC) ticks
   (TM2.init rawSlot (DyadicSqrtGuardData.input q c d).reverse) ≤ budget CS CP CC q c d at hclock
  change budget CS CP CC q c d ≤ sourceSize P (DyadicSqrtGuardData.input q c d).length at hb
  omega
 exact runs_mono hh hf hf


end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtGuard
