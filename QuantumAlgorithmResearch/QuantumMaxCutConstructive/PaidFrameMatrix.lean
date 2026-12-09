import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameQuotients
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameMatrixAssembly
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The actual original-count/chart-vector quotient source feeds real matrix
assembly in the same finite program. Its full honest terminal residue remains
visible. The resource consumer subsequently copies the matrix and drains every
bank with the actual residual compiler. No prepared parts enter this program. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameMatrix
open VectorNormRadiusData FrameMatrixData
inductive Slot where
 | quotient (k : PaidFrameQuotients.Slot) | assembly (k : PaidFrameMatrixAssembly.Slot)
 deriving DecidableEq,Fintype
inductive Label (qC qS qV : ℕ) where
 | quotient (l : PaidFrameQuotients.Label qC qS qV)
 | assembly (l : PaidFrameMatrixAssembly.Label) | done
 deriving DecidableEq,Fintype
instance (qC qS qV : ℕ) : Inhabited (Label qC qS qV) := ⟨.quotient default⟩
abbrev Local := PaidFrameQuotients.Local × PaidFrameMatrixAssembly.Local
abbrev Config (qC qS qV : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qC qS qV) Local
abbrev rawSlot : Slot := .quotient PaidFrameQuotients.rawSlot
abbrev outputSlot : Slot := .assembly PaidFrameMatrixAssembly.outputSlot
def getQuotient (v : Local) := v.1
def putQuotient (v : Local) (w : PaidFrameQuotients.Local) : Local := (w,v.2)
def getAssembly (v : Local) := v.2
def putAssembly (v : Local) (w : PaidFrameMatrixAssembly.Local) : Local := (v.1,w)
def partSource : Fin 3→PaidFrameQuotients.Slot
 | 0=>PaidFrameQuotients.r0Slot | 1=>PaidFrameQuotients.r1Slot | _=>PaidFrameQuotients.majorSlot
def assemblyCode : PaidFrameMatrixAssembly.Slot→Slot
 | .bank (.original i)=>.quotient (partSource i)
 | .bank .flag=>.quotient PaidFrameQuotients.flagSlot
 | k=>.assembly k

def program {qC qS qV : ℕ}
 (C : TM0.Machine Symbol (Fin (qC+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (V : TM0.Machine Symbol (Fin (qV+1))) :
 Label qC qS qV→TM2.Stmt (fun _ : Slot=>Bool) (Label qC qS qV) Local
 | .quotient l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.quotient Label.quotient (.assembly default)
    getQuotient putQuotient (PaidFrameQuotients.program C S V l)
 | .assembly l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt assemblyCode Label.assembly .done
    getAssembly putAssembly (PaidFrameMatrixAssembly.program l)
 | .done=>.load (fun _=>default) .halt

def quotientState (j : ℕ) (y : Vec) : Slot→Bits
 | .quotient k=>PaidFrameQuotients.finalState j y k | _=>[]
def initial {qC qS qV : ℕ} (j : ℕ) (y : Vec) : Config qC qS qV :=
 TM2.init rawSlot (FrameMatrixData.input j y).reverse
noncomputable def finalState (j : ℕ) (y : Vec) : Slot→Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame assemblyCode (quotientState j y)
  (PaidFrameMatrixAssembly.finalState (r0 j y) (r1 j y) (major j y) (south y))
def budget (j : ℕ) (y : Vec) (quotientBudget : ℕ) :=
 quotientBudget+PaidFrameMatrixAssembly.budget (r0 j y) (r1 j y) (major j y) (south y)+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qC qS qV : ℕ}
variable (C : TM0.Machine Symbol (Fin (qC+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (V : TM0.Machine Symbol (Fin (qV+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qC qS qV) (ret : Label qC qS qV)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program C S V (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program C S V) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,PaidFrameMatrixAssembly.initial,putAssembly,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,PaidFrameMatrixAssembly.initial,putAssembly,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem assemblyCode_inj : Function.Injective assemblyCode := by
 intro a b h
 cases a with
 | bank a=>
   cases a with
   | original i=>
     fin_cases i <;> cases b with
     | bank b=>cases b with
       | original j=>fin_cases j <;> first | rfl | cases h
       | _=>cases h
     | _=>cases h
   | negative i=>
     cases b with
     | bank b=>cases b with
       | original j=>fin_cases j <;> cases h
       | _=>cases h <;> rfl
     | _=>cases h
   | zero=>
     cases b with
     | bank b=>cases b with
       | original j=>fin_cases j <;> cases h
       | _=>cases h <;> rfl
     | _=>cases h
   | flag=>
     cases b with
     | bank b=>cases b with
       | original j=>fin_cases j <;> cases h
       | _=>cases h <;> rfl
     | _=>cases h
   | output=>
     cases b with
     | bank b=>cases b with
       | original j=>fin_cases j <;> cases h
       | _=>cases h <;> rfl
     | _=>cases h
 | negation i k=>
   cases b with
   | bank b=>cases b with
     | original j=>fin_cases j <;> cases h
     | _=>cases h
   | _=>cases h <;> rfl
 | assembly branchTag k=>
   cases b with
   | bank b=>cases b with
     | original j=>fin_cases j <;> cases h
     | _=>cases h
   | _=>cases h <;> rfl

/-- A budget and execution of the fixed quotient source are proof data. They
supply neither a runtime value nor a prepared bank. The raw resource theorem
constructs this execution from internally selected arithmetic implementations. -/
theorem source_exec (j : ℕ) (y : Vec) (B : ℕ)
 (hQ:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidFrameQuotients.program C S V) (PaidFrameQuotients.initial j y)
  ⟨none,default,PaidFrameQuotients.finalState j y⟩ B) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) (initial j y) ⟨none,default,finalState j y⟩ (budget j y B) := by
 have e0:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) (initial j y)
  ⟨some (.assembly default),default,quotientState j y⟩ B:=by
  refine lift C S V Slot.quotient (fun _ _ h=>Slot.quotient.inj h) Label.quotient (.assembly default)
   getQuotient putQuotient (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
   (PaidFrameQuotients.program C S V) (fun _=>rfl)
   default _ _ _ _ default default B hQ ?_ ?_ ?_
  · intro k
    by_cases hk:k=PaidFrameQuotients.rawSlot
    · subst k;simp [rawSlot]
    · simp [rawSlot,hk]
  · intro k;rfl
  · intro k hk;cases k with
    | quotient i=>exact (hk i rfl).elim
    | assembly i=>simp [quotientState,rawSlot]
 have hi:∀k,quotientState j y (assemblyCode k)=
  (PaidFrameMatrixAssembly.initialStack (r0 j y) (r1 j y) (major j y) (south y)) k:=by
  intro k
  cases k with
  | bank r=>cases r with
    | original i=>fin_cases i <;> rfl
    | _=>rfl
  | _=>rfl
 have e1:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V)
  ⟨some (.assembly default),default,quotientState j y⟩
  ⟨some .done,default,finalState j y⟩
  (PaidFrameMatrixAssembly.budget (r0 j y) (r1 j y) (major j y) (south y)):=by
  have h:=PaidFrameMatrixAssembly.source_exec (r0 j y) (r1 j y) (major j y) (south y)
  obtain ⟨ticks,hr,hclock⟩:=h
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution assemblyCode Label.assembly .done getAssembly putAssembly
   (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame assemblyCode (quotientState j y))
   (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at assemblyCode (quotientState j y) data assemblyCode_inj k)
   (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update assemblyCode (quotientState j y) data assemblyCode_inj k bits)
   (fun _ _=>rfl) (fun _ _ _=>rfl) PaidFrameMatrixAssembly.program (program C S V) (fun _=>rfl)
   default ticks _ _ hr
  have hfirst:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same assemblyCode (quotientState j y) _ assemblyCode_inj hi
  have hput : putAssembly (default : Local) default = default := rfl
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,PaidFrameMatrixAssembly.initial,hput,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hfirst,finalState] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,PaidFrameMatrixAssembly.initial,hput,Option.map_some,Option.getD_some,hfirst] using hC.trans_le hclock
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some .done,default,finalState j y⟩
  ⟨none,default,finalState j y⟩ 1:=⟨1,rfl,le_rfl⟩
 exact (e0.trans e1).trans ed

theorem output (j : ℕ) (y : Vec) : finalState j y outputSlot=(FrameMatrixData.encode j y).reverse := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at assemblyCode (quotientState j y)
  (PaidFrameMatrixAssembly.finalState (r0 j y) (r1 j y) (major j y) (south y))
  assemblyCode_inj PaidFrameMatrixAssembly.outputSlot
 change finalState j y outputSlot=_ at h
 rw [h]
 exact PaidFrameMatrixAssembly.output (r0 j y) (r1 j y) (major j y) (south y)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameMatrix
