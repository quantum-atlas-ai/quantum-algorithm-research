import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixAssembly
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual assembly in the original frame layout. Three physical negations
preserve their sources, a paid literal zero is written, and the consumed
singleton chart sign selects a fixed injective alias of four actual banks.
All original, negated and child assembly residue is retained in finalState. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameMatrixAssembly
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
inductive Bank where
 | original (i : Fin 3) | negative (i : Fin 3) | zero | flag | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | negation (i : Fin 3) (k : PaidFractionNegation.Slot)
 | assembly (b : Bool) (k : PaidCandidateMatrixAssembly.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | negation (i : Fin 3) (l : PaidFractionNegation.Label) | literal | branch
 | assembly (b : Bool) (l : PaidCandidateMatrixAssembly.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.negation 0 default⟩
abbrev Local := PaidFractionNegation.Local × PaidCandidateMatrixAssembly.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev Store := Bank→Bits
abbrev r0Slot : Slot := .bank (.original 0)
abbrev r1Slot : Slot := .bank (.original 1)
abbrev majorSlot : Slot := .bank (.original 2)
abbrev flagSlot : Slot := .bank .flag
abbrev outputSlot : Slot := .bank .output
abbrev parts := FrameMatrixData.parts

def fractions (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac | 0=>r0 | 1=>r1 | _=>major
def state (T : Store) : Slot→Bits | .bank b=>T b | _=>[]
def initialStore (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) : Store
 | .original i=>(RedundantGridTable.encode (fractions r0 r1 major i)).reverse
 | .flag=>[b] | _=>[]
def initialStack (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) : Slot→Bits := state (initialStore r0 r1 major b)
def initial (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) : Config := ⟨some default,default,initialStack r0 r1 major b⟩
def readyStore (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Store
 | .original i=>(RedundantGridTable.encode (fractions r0 r1 major i)).reverse
 | .negative i=>(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (fractions r0 r1 major i))).reverse
 | .zero=>(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)).reverse | _=>[]
def readyBankState (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot→Bits := state (readyStore r0 r1 major)
def negationCode (i : Fin 3) : PaidFractionNegation.Slot→Slot
 | .source=>.bank (.original i) | .output=>.bank (.negative i) | k=>.negation i k

def partBank : Bool→Fin 4→Bank
 | false,0=>.original 2 | false,1=>.zero | false,2=>.negative 0 | false,_=>.original 1
 | true,0=>.original 0 | true,1=>.negative 1 | true,2=>.negative 2 | true,_=>.zero

def branchMap (b : Bool) : PaidCandidateMatrixAssembly.Slot→Slot
 | .part i=>.bank (partBank b i) | .output=>outputSlot | k=>.assembly b k

def getNeg (v : Local) := v.1
def putNeg (v : Local) (w : PaidFractionNegation.Local) : Local := (w,v.2)
def getAssembly (v : Local) := v.2.1
def putAssembly (v : Local) (w : PaidCandidateMatrixAssembly.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def afterNegation (i : Fin 3) : Label :=
 if h:i.val+1<3 then .negation ⟨i.val+1,h⟩ default else .literal

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .negation i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (negationCode i) (Label.negation i) (afterNegation i) getNeg putNeg (PaidFractionNegation.program l)
 | .literal=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank .zero) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)) (.goto (fun _=>.branch))
 | .branch=>.pop flagSlot putIO (.branch (fun v=>(getIO v).getD false)
    (.load (fun v=>putIO v default) (.goto (fun _=>.assembly true default)))
    (.load (fun v=>putIO v default) (.goto (fun _=>.assembly false default))))
 | .assembly b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (branchMap b) (Label.assembly b) .done getAssembly putAssembly (PaidCandidateMatrixAssembly.program l)
 | .done=>.load (fun _=>default) .halt

/-- Honest residual ledger: the chosen original/negative banks are aliases,
not copies or prefilled parts. Every outside bank remains as actually left. -/
noncomputable def finalState (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) : Slot→Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (branchMap b) (readyBankState r0 r1 major)
  (PaidCandidateMatrixAssembly.finalState (parts r0 r1 major b))
def budget (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) :=
 PaidFractionNegation.budget r0+PaidFractionNegation.budget r1+PaidFractionNegation.budget major+
 50+20+PaidCandidateMatrixAssembly.budget (parts r0 r1 major b)+1

def sizeBudget (k : ℕ) := 30000*(8*k+13)^2+PaidCandidateMatrixAssembly.sizeBudget k+100

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label) (ret : Label)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,s⟩ ⟨none,get default,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),default,X⟩ ⟨some ret,default,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M program hcode default ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem negationCode_inj (i : Fin 3) : Function.Injective (negationCode i) := by
 intro a b h;cases a <;> cases b <;> simp_all [negationCode]

theorem branchMap_injective (b : Bool) : Function.Injective (branchMap b) := by
 cases b <;> decide

def negated (T : Store) (i : Fin 3) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Store :=
 Function.update T (.negative i) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse
private theorem negation_call (T : Store) (i : Fin 3) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (hs:T (.original i)=(RedundantGridTable.encode x).reverse) (ho:T (.negative i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.negation i default),default,state T⟩
 ⟨some (afterNegation i),default,state (negated T i x)⟩ (PaidFractionNegation.budget x) := by
 refine lift (negationCode i) (negationCode_inj i) (Label.negation i) (afterNegation i) getNeg putNeg
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionNegation.program (fun _=>rfl)
  _ _ _ _ default _ (PaidFractionNegation.source_exec x) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,negationCode,PaidFractionNegation.state,hs,ho]
 · intro k;cases k <;> simp [state,negationCode,negated,PaidFractionNegation.finalState,PaidFractionNegation.state,hs]
 · intro k hk;cases k with
   | bank r=>
     have hr:r≠.negative i:=by intro he;apply hk .output;subst r;rfl
     simp [state,negated,hr]
   | negation j k=>cases k <;> rfl
   | assembly b k=>rfl

private theorem literal_call (T : Store) (h:T .zero=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .literal,default,state T⟩
 ⟨some .branch,default,state (Function.update T .zero (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)).reverse)⟩ 50 := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one];simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2;funext k;cases k <;> simp [state,Function.update_apply,h]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,h,RedundantGridTable.encode,natBits_length,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat ]

private theorem branch_call (T : Store) (b : Bool) (h:T .flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .branch,default,state T⟩
 ⟨some (.assembly b default),default,state (Function.update T .flag [])⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,getIO,flagSlot,h]
   all_goals constructor
   all_goals first | rfl | (funext j;cases j <;> simp [state,Function.update_apply])
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,putIO,getIO,flagSlot,h]

private theorem assembly_call (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.assembly b default),default,readyBankState r0 r1 major⟩
 ⟨some .done,default,finalState r0 r1 major b⟩ (PaidCandidateMatrixAssembly.budget (parts r0 r1 major b)) := by
 refine lift (branchMap b) (branchMap_injective b) (Label.assembly b) .done getAssembly putAssembly
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidCandidateMatrixAssembly.program (fun _=>rfl)
  _ _ _ _ default _ (PaidCandidateMatrixAssembly.source_exec (parts r0 r1 major b)) ?_ ?_ ?_
 · intro k;cases b <;> cases k with
   | part i=>fin_cases i <;> simp [readyBankState,state,branchMap,partBank,readyStore,parts,FrameMatrixData.parts,
      PaidCandidateMatrixAssembly.initialStack,PaidCandidateMatrixAssembly.state,fractions]
   | negAi k=>cases k <;> rfl
   | negBr k=>cases k <;> rfl
   | _=>rfl
 · intro k;exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at (branchMap b) (readyBankState r0 r1 major) _ (branchMap_injective b) k
 · intro k hk
   exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (branchMap b) (readyBankState r0 r1 major) _ k hk

theorem source_exec (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial r0 r1 major b)
 ⟨none,default,finalState r0 r1 major b⟩ (budget r0 r1 major b) := by
 let T0:=initialStore r0 r1 major b
 let T1:=negated T0 0 r0
 let T2:=negated T1 1 r1
 let T3:=negated T2 2 major
 let T4:=Function.update T3 .zero (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)).reverse
 let T5:=Function.update T4 .flag []
 have e0:=negation_call T0 0 r0 rfl rfl
 have e1:=negation_call T1 1 r1 rfl rfl
 have e2:=negation_call T2 2 major rfl rfl
 have e3:=literal_call T3 rfl
 have e4:=branch_call T4 b rfl
 have he:state T5=readyBankState r0 r1 major:=by
  funext k;cases k with
  | bank r=>cases r <;> try (rename_i i;fin_cases i)
            all_goals rfl
  | _=>rfl
 have e5:=assembly_call r0 r1 major b
 rw [←he] at e5
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState r0 r1 major b⟩
  ⟨none,default,finalState r0 r1 major b⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans (e5.trans ed)
 exact ee.mono (by unfold budget;omega)

theorem output (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) :
 finalState r0 r1 major b outputSlot=(CandidateMatrixData.encodeParts (parts r0 r1 major b)).reverse := by
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (branchMap b) (readyBankState r0 r1 major)
  (PaidCandidateMatrixAssembly.finalState (parts r0 r1 major b)) (branchMap b .output)=_
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (branchMap_injective b)]
 exact PaidCandidateMatrixAssembly.output _

theorem budget_bound {k : ℕ} {r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
 (h0:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound k r0) (h1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound k r1) (hm:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound k major) (b : Bool) :
 budget r0 r1 major b≤ sizeBudget k := by
 have hN0:=PaidFractionNegation.budget_bound h0
 have hN1:=PaidFractionNegation.budget_bound h1
 have hNM:=PaidFractionNegation.budget_bound hm
 have hA:=PaidCandidateMatrixAssembly.budget_bound (FrameMatrixData.parts_bound_from h0 h1 hm b)
 change PaidCandidateMatrixAssembly.budget (parts r0 r1 major b)≤ PaidCandidateMatrixAssembly.sizeBudget k at hA
 unfold budget sizeBudget
 omega

theorem sizeBudget_mono {k K : ℕ} (h:k≤K) : sizeBudget k≤ sizeBudget K := by
 unfold sizeBudget PaidCandidateMatrixAssembly.sizeBudget
 gcongr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameMatrixAssembly
