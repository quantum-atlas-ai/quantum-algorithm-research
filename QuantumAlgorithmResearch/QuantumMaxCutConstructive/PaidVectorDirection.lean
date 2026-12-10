import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCountVectorInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DirectionChartData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual direction scaled by the executed norm upper, from count and twelve vector
fields. A real whole-word copy supplies the upper-norm machine while the
original word is parsed. Two real upper-norm copies and its original supply
three total divisions; packing consumes the retained count and all results. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorDirection
open VectorNormRadiusData DirectionChartData
inductive Bank where
 | raw | upperInput | upper | count | coordinate (i : Fin 3)
 | denominator (i : Fin 2) | direction (i : Fin 3) | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (r : Bank) | front (k : PaidCountVectorInput.Slot)
 | copy (k : PaidWordCopy.Slot) | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | binary (k : PaidBinaryMachineCall.Slot) | pack (k : PaidIndexedScoreInputPack.Slot)
 deriving DecidableEq,Fintype
inductive Label (qU qD : ℕ) where
 | copyInput (l : PaidWordCopy.Label) | upper (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qU)
 | front (l : PaidCountVectorInput.Label) | copyDen (i : Fin 2) (l : PaidWordCopy.Label)
 | divide (i : Fin 3) (l : PaidBinaryMachineCall.Label qD)
 | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qU qD : ℕ) : Inhabited (Label qU qD) := ⟨.copyInput default⟩
abbrev Local := PaidCountVectorInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidBinaryMachineCall.Local
abbrev Config (qU qD : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qU qD) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
def state (T : Store) : Slot→Bits | .bank r=>T r | _=>[]
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidCountVectorInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2.1
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getBinary (v : Local) := v.2.2.2
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def frontCode : PaidCountVectorInput.Slot→Slot
 | .front .raw=>.bank .raw | .front .precision=>.bank .count
 | .vector (.coordinate i)=>.bank (.coordinate i) | k=>.front k
def copyCode (src dst : Bank) : PaidWordCopy.Slot→Slot
 | .source=>.bank src | .output=>.bank dst | k=>.copy k
def upperCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank .upperInput | .output=>.bank .upper | k=>.unary k
def denominatorBank : Fin 3→Bank | 0=>.denominator 0 | 1=>.denominator 1 | _=>.upper
def binaryCode (i : Fin 3) : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.bank (.coordinate i) | .handoff .second=>.bank (denominatorBank i)
 | .call .output=>.bank (.direction i) | k=>.binary k
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.bank .count | .sign=>.bank (.direction 0) | .precision=>.bank (.direction 1)
 | .coordinates=>.bank (.direction 2) | .output=>.bank .output | k=>.pack k
def afterDivide {qU qD : ℕ} : Fin 3→Label qU qD
 | 0=>.copyDen 1 default | 1=>.divide 2 default | _=>.pack default

def program {qU qD : ℕ} (U : TM0.Machine Symbol (Fin (qU+1))) (D : TM0.Machine Symbol (Fin (qD+1))) :
 Label qU qD→TM2.Stmt (fun _ : Slot=>Bool) (Label qU qD) Local
 | .copyInput l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode .raw .upperInput) Label.copyInput (.upper default) getIO putIO (PaidWordCopy.program l)
 | .upper l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt upperCode Label.upper (.front default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program U l)
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.copyDen 0 default) getFront putFront (PaidCountVectorInput.program l)
 | .copyDen i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode .upper (.denominator i)) (Label.copyDen i) (.divide i.castSucc default) getIO putIO (PaidWordCopy.program l)
 | .divide i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode i) (Label.divide i) (afterDivide i) getBinary putBinary (PaidBinaryMachineCall.program D l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt

def copied (T : Store) (src dst : Bank) : Store := Function.update T dst (T src)
def upperResult (T : Store) (out : Bits) : Store := Function.update (Function.update T .upperInput []) .upper out.reverse
def frontResult (T : Store) (j : ℕ) (x : Vec) : Store :=
 Function.update (Function.update (Function.update (Function.update (Function.update T .raw []) .count (natBits j).reverse)
  (.coordinate 0) (RedundantGridTable.encode (x 0)).reverse) (.coordinate 1) (RedundantGridTable.encode (x 1)).reverse)
  (.coordinate 2) (RedundantGridTable.encode (x 2)).reverse
def divided (T : Store) (i : Fin 3) (out : Bits) : Store :=
 Function.update (Function.update (Function.update T (.coordinate i) []) (denominatorBank i) []) (.direction i) out.reverse
def packed (T : Store) (out : Bits) : Store :=
 Function.update (Function.update (Function.update (Function.update (Function.update T .count [])
  (.direction 0) []) (.direction 1) []) (.direction 2) []) .output out.reverse

def initial {qU qD : ℕ} (j : ℕ) (x : Vec) : Config qU qD := TM2.init rawSlot (DirectionChartData.input j x).reverse
def finalState (j : ℕ) (x : Vec) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (directionOutput j x).reverse
def budget (j : ℕ) (x : Vec) (tU : ℕ) (tD : Fin 3→ℕ) :=
 PaidWordCopy.budget (DirectionChartData.input j x)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (DirectionChartData.input j x).length tU+
 PaidCountVectorInput.budget j x+2*PaidWordCopy.budget (RedundantGridTable.encode (upper x j))+
 ∑i,PaidBinaryMachineCall.budget (RedundantGridTable.encode (x i)) (RedundantGridTable.encode (upper x j)) (tD i)+
 PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (direction x j 1))
  (RedundantGridTable.encode (direction x j 2)) (RedundantGridTable.encode (direction x j 0))+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qU qD : ℕ}
variable (U : TM0.Machine Symbol (Fin (qU+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qU qD) (ret : Label qU qD)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program U D (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U D) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program U D) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem copyCode_inj (src dst : Bank) (h:src≠dst) : Function.Injective (copyCode src dst) := by
 intro a b he;cases a <;> cases b <;> simp_all [copyCode]
private theorem upperCode_inj : Function.Injective upperCode := by decide
private theorem frontCode_inj : Function.Injective frontCode := by
 intro a b h;cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;> simp_all [frontCode]
private theorem binaryCode_inj (i : Fin 3) : Function.Injective (binaryCode i) := by
 fin_cases i <;> intro a b h <;> cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;> simp_all [binaryCode,denominatorBank]
private theorem packCode_inj : Function.Injective packCode := by decide

private theorem copy_call (src dst : Bank) (hne:src≠dst)
 (labels : PaidWordCopy.Label→Label qU qD) (ret : Label qU qD)
 (hcode:∀l,program U D (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode src dst) labels ret getIO putIO (PaidWordCopy.program l))
 (T : Store) (bits : Bits) (hs:T src=bits.reverse) (hd:T dst=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U D) ⟨some (labels default),default,state T⟩
  ⟨some ret,default,state (copied T src dst)⟩ (PaidWordCopy.budget bits) := by
 refine lift U D (copyCode src dst) (copyCode_inj src dst hne) labels ret getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program hcode
  default _ _ _ _ default default _ (PaidWordCopy.source_exec bits) ?_ ?_ ?_
 · intro k;cases k <;> simp [copyCode,state,PaidWordCopy.state,hs,hd]
 · intro k;cases k <;> simp [copyCode,state,PaidWordCopy.finalState,PaidWordCopy.state,copied,hne,hs]
 · intro k hk;cases k with
   | bank r=>
     have hr:r≠dst:=by intro hr;apply hk .output;subst r;rfl
     simp [state,copied,hr]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

private theorem upper_call (T : Store) (bits out : Bits) (time space : ℕ)
 (hs:T .upperInput=bits.reverse) (hd:T .upper=[])
 (h:Runs U bits out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U D) ⟨some (.upper default),default,state T⟩
  ⟨some (.front default),default,state (upperResult T out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget bits.length time) := by
 refine lift U D upperCode upperCode_inj Label.upper (.front default) getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program U) (fun _=>rfl)
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec U bits out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,upperCode,hs,hd]
 · intro k;cases k <;> simp [state,upperCode,upperResult,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank r=>
     have hi:r≠.upperInput:=by intro hr;apply hk .raw;subst r;rfl
     have ho:r≠.upper:=by intro hr;apply hk .output;subst r;rfl
     simp [state,upperResult,hi,ho]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

private theorem front_call (T : Store) (j : ℕ) (x : Vec)
 (hr:T .raw=(DirectionChartData.input j x).reverse) (hc:T .count=[]) (hx:∀i,T (.coordinate i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U D) ⟨some (.front default),default,state T⟩
  ⟨some (.copyDen 0 default),default,state (frontResult T j x)⟩ (PaidCountVectorInput.budget j x) := by
 refine lift U D frontCode frontCode_inj Label.front (.copyDen 0 default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidCountVectorInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidCountVectorInput.source_exec j x) ?_ ?_ ?_
 · intro k;cases k with
   | front k=>cases k with
     | raw=>exact hr
     | precision=>exact hc
     | _=>rfl
   | vector k=>cases k with
     | coordinate i=>exact hx i
     | _=>rfl
 · intro k;cases k with
   | front k=>cases k <;> rfl
   | vector k=>cases k with
     | coordinate i=>fin_cases i <;> rfl
     | _=>rfl
 · intro k hk;cases k with
   | bank r=>cases r with
     | raw=>exact (hk (.front .raw) rfl).elim
     | count=>exact (hk (.front .precision) rfl).elim
     | coordinate i=>exact (hk (.vector (.coordinate i)) rfl).elim
     | _=>rfl
   | front k=>cases k with | front k=>cases k <;> rfl | vector k=>cases k <;> rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

private theorem division_call (i : Fin 3) (T : Store) (left right out : Bits) (time space : ℕ)
 (hl:T (.coordinate i)=left.reverse) (hr:T (denominatorBank i)=right.reverse) (hd:T (.direction i)=[])
 (h:Runs D (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U D) ⟨some (.divide i default),default,state T⟩
  ⟨some (afterDivide i),default,state (divided T i out)⟩ (PaidBinaryMachineCall.budget left right time) := by
 refine lift U D (binaryCode i) (binaryCode_inj i) (Label.divide i) (afterDivide i) getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program D) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec D left right out time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hl,hr]
   | call k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hd]
 · intro k;fin_cases i <;> cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,divided,denominatorBank,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
   | call k=>cases k <;> simp [state,binaryCode,divided,denominatorBank,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠.coordinate i:=by intro hr;apply hk (.handoff .first);subst r;rfl
     have hr:r≠denominatorBank i:=by intro hr;apply hk (.handoff .second);subst r;rfl
     have hd:r≠.direction i:=by intro hr;apply hk (.call .output);subst r;rfl
     simp [state,divided,hl,hr,hd]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

private theorem pack_call (T : Store) (j : ℕ) (y : Vec)
 (hj:T .count=(natBits j).reverse) (hy:∀i,T (.direction i)=(RedundantGridTable.encode (y i)).reverse) (ho:T .output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U D) ⟨some (.pack default),default,state T⟩
  ⟨some .done,default,state (packed T (natBits j++VectorNormRadiusData.encode y))⟩
  (PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (y 1))
   (RedundantGridTable.encode (y 2)) (RedundantGridTable.encode (y 0))) := by
 refine lift U D packCode packCode_inj Label.pack .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec (natBits j)
   (RedundantGridTable.encode (y 1)) (RedundantGridTable.encode (y 2)) (RedundantGridTable.encode (y 0))) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,packCode,PaidIndexedScoreInputPack.state,hj,hy,ho]
 · intro k;cases k <;> simp [state,packCode,packed,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord,VectorNormRadiusData.encode]
 · intro k hk;cases k with
   | bank r=>
     have hc:r≠.count:=by intro hr;apply hk .target;subst r;rfl
     have h0:r≠.direction 0:=by intro hr;apply hk .sign;subst r;rfl
     have h1:r≠.direction 1:=by intro hr;apply hk .precision;subst r;rfl
     have h2:r≠.direction 2:=by intro hr;apply hk .coordinates;subst r;rfl
     have ho:r≠.output:=by intro hr;apply hk .output;subst r;rfl
     simp [state,packed,hc,h0,h1,h2,ho]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | pack k=>cases k <;> rfl

/-- Both fixed child runs are paid on their actual produced inputs. The
resource consumer chooses their uniform implementations internally. -/
theorem source_exec (j : ℕ) (x : Vec) (tU sU : ℕ) (tD sD : Fin 3→ℕ)
 (hU:Runs U (DirectionChartData.input j x) (RedundantGridTable.encode (upper x j)) tU sU)
 (hD:∀i,Runs D (RedundantGridTable.encode (x i)++RedundantGridTable.encode (upper x j))
  (RedundantGridTable.encode (direction x j i)) (tD i) (sD i)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U D) (initial j x) ⟨none,default,finalState j x⟩ (budget j x tU tD) := by
 let T0:Store:=Function.update (fun _=>[]) .raw (DirectionChartData.input j x).reverse
 let T1:=copied T0 .raw .upperInput
 let T2:=upperResult T1 (RedundantGridTable.encode (upper x j))
 let T3:=frontResult T2 j x
 let T4:=copied T3 .upper (.denominator 0)
 let T5:=divided T4 0 (RedundantGridTable.encode (direction x j 0))
 let T6:=copied T5 .upper (.denominator 1)
 let T7:=divided T6 1 (RedundantGridTable.encode (direction x j 1))
 let T8:=divided T7 2 (RedundantGridTable.encode (direction x j 2))
 let T9:=packed T8 (directionOutput j x)
 have hi:(initial j x : Config qU qD)=⟨some (.copyInput default),default,state T0⟩:=by
  unfold initial TM2.init
  congr 1;funext k;cases k <;> simp [state,T0,rawSlot,Function.update_apply]
 have e0:=copy_call U D .raw .upperInput (by decide) Label.copyInput (.upper default) (fun _=>rfl)
  T0 (DirectionChartData.input j x) rfl rfl
 have e1:=upper_call U D T1 (DirectionChartData.input j x) (RedundantGridTable.encode (upper x j)) tU sU rfl rfl hU
 have e2:=front_call U D T2 j x rfl rfl (by intro i;rfl)
 have e3:=copy_call U D .upper (.denominator 0) (by decide) (Label.copyDen 0) (.divide 0 default) (fun _=>rfl)
  T3 (RedundantGridTable.encode (upper x j)) rfl rfl
 have e4:=division_call U D 0 T4 (RedundantGridTable.encode (x 0)) (RedundantGridTable.encode (upper x j))
  (RedundantGridTable.encode (direction x j 0)) (tD 0) (sD 0) rfl rfl rfl (hD 0)
 have e5:=copy_call U D .upper (.denominator 1) (by decide) (Label.copyDen 1) (.divide 1 default) (fun _=>rfl)
  T5 (RedundantGridTable.encode (upper x j)) rfl rfl
 have e6:=division_call U D 1 T6 (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (upper x j))
  (RedundantGridTable.encode (direction x j 1)) (tD 1) (sD 1) rfl rfl rfl (hD 1)
 have e7:=division_call U D 2 T7 (RedundantGridTable.encode (x 2)) (RedundantGridTable.encode (upper x j))
  (RedundantGridTable.encode (direction x j 2)) (tD 2) (sD 2) rfl rfl rfl (hD 2)
 have e8:=pack_call U D T8 j (direction x j) rfl (by intro i;fin_cases i <;> rfl) rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U D) ⟨some .done,default,state T9⟩ ⟨none,default,state T9⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans ed)
 have hf:state T9=finalState j x:=by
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
 rw [hf,←hi] at ee
 apply ee.mono
 unfold budget
 rw [Fin.sum_univ_three]
 omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorDirection
