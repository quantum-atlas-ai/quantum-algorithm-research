import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtWedgeData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual multiplication of two original Gaussian words. The four fraction
products are computed by intrinsic multiplication programs; subtraction and
addition retain their honest arithmetic residuals. The two component banks
are deliberately not joined, so an enclosing actual source may consume them.
The raw consumer must physically join them and clear every remaining bank. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianProduct
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev G := RedundantCayley.Gaussian
inductive Bank where
 | raw | reader | rightRaw | component (i : Fin 4) | clone (i : Fin 4)
 | mulInput (i : Fin 4) | product (i : Fin 4)
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | prefix (k : PaidGaussianInput.Slot) | right (k : PaidGaussianInput.Slot)
 | copy (i : Fin 4) (k : PaidWordCopy.Slot)
 | hand (i : Fin 4) (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 | multiply (i : Fin 4) (k : PaidFractionMultiplication.Slot)
 | sub (k : PaidFractionSubtraction.Slot) | addition (k : PaidFractionAdditionFromCodecs.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | prefix (l : PaidGaussianInput.Label) | transfer (l : Fin 1) | right (l : PaidGaussianInput.Label)
 | copy (i : Fin 4) (l : PaidWordCopy.Label)
 | hand (i : Fin 4) (l : PaidFractionMultiplicationAdditionHandoff.Label)
 | multiply (i : Fin 4) (l : PaidFractionMultiplication.Label)
 | sub (l : PaidFractionSubtraction.Label) | addition (l : PaidFractionAdditionFromCodecs.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.prefix default⟩
structure Local where
 front : PaidGaussianInput.Local
 right : PaidGaussianInput.Local
 io : Symbol
 multiply : PaidFractionMultiplication.Local
 sub : PaidFractionSubtraction.Local
 addition : PaidFractionAdditionFromCodecs.Local
 deriving Inhabited
noncomputable section
set_option synthInstance.maxSize 10000 in
deriving instance Fintype for Local
end
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev Store := Bank→Bits
abbrev inputSlot : Slot := .bank .raw
abbrev rawSlot := inputSlot
abbrev realSlot : Slot := .sub PaidFractionSubtraction.outputSlot
abbrev imagSlot : Slot := .addition PaidFractionAdditionFromCodecs.outputSlot
abbrev input := SchmidtWedgeData.productInput

def component (z w : G) : Fin 4→Frac | 0=>z.1 | 1=>z.2 | 2=>w.1 | _=>w.2
def leftBank : Fin 4→Bank | 0=>.component 0 | 1=>.component 1 | 2=>.clone 0 | _=>.clone 1
def rightBank : Fin 4→Bank | 0=>.component 2 | 1=>.component 3 | 2=>.clone 3 | _=>.clone 2
def left (z _w : G) : Fin 4→Frac | 0=>z.1 | 1=>z.2 | 2=>z.1 | _=>z.2
def right (_z w : G) : Fin 4→Frac | 0=>w.1 | 1=>w.2 | 2=>w.2 | _=>w.1
def product (z w : G) (i : Fin 4) := mul (left z w i) (right z w i)
def mulWord (z w : G) (i : Fin 4) := RedundantGridTable.encode (left z w i)++RedundantGridTable.encode (right z w i)

def prefixCode : PaidGaussianInput.Slot→Slot
 | .raw=>.bank .raw | .reader=>.bank .reader | .real=>.bank (.component 0) | .imag=>.bank (.component 1) | k=>.prefix k
def rightCode : PaidGaussianInput.Slot→Slot
 | .raw=>.bank .rightRaw | .real=>.bank (.component 2) | .imag=>.bank (.component 3) | k=>.right k
def transferCode : Fin 2→Slot | 0=>.bank .reader | _=>.bank .rightRaw
def copyCode (i : Fin 4) : PaidWordCopy.Slot→Slot
 | .source=>.bank (.component i) | .output=>.bank (.clone i) | k=>.copy i k
def handCode (i : Fin 4) : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank (leftBank i) | .second=>.bank (rightBank i) | .input=>.bank (.mulInput i) | k=>.hand i k
abbrev mulRaw : PaidFractionMultiplication.Slot := .work (.work .raw)
def multiplyCode (i : Fin 4) (k : PaidFractionMultiplication.Slot) : Slot :=
 if k=mulRaw then .bank (.mulInput i) else if k=.output then .bank (.product i) else .multiply i k

def subCode (k : PaidFractionSubtraction.Slot) : Slot :=
 if k=PaidFractionSubtraction.sourceXSlot then .bank (.product 0) else
 if k=PaidFractionSubtraction.sourceYSlot then .bank (.product 1) else .sub k

def addCode : PaidFractionAdditionFromCodecs.Slot→Slot
 | .first=>.bank (.product 2) | .second=>.bank (.product 3) | k=>.addition k

def getPrefix (v : Local) := v.front
def putPrefix (v : Local) (w : PaidGaussianInput.Local) : Local := {v with front:=w}
def getRight (v : Local) := v.right
def putRight (v : Local) (w : PaidGaussianInput.Local) : Local := {v with right:=w}
def getIO (v : Local) := v.io
def putIO (v : Local) (w : Symbol) : Local := {v with io:=w}
def getMul (v : Local) := v.multiply
def putMul (v : Local) (w : PaidFractionMultiplication.Local) : Local := {v with multiply:=w}
def getSub (v : Local) := v.sub
def putSub (v : Local) (w : PaidFractionSubtraction.Local) : Local := {v with sub:=w}
def getAdd (v : Local) := v.addition
def putAdd (v : Local) (w : PaidFractionAdditionFromCodecs.Local) : Local := {v with addition:=w}
def afterCopy (i : Fin 4) : Label := if h:i.val+1<4 then .copy ⟨i.val+1,h⟩ default else .hand 0 default
def afterMul (i : Fin 4) : Label := if h:i.val+1<4 then .hand ⟨i.val+1,h⟩ default else .sub default

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .prefix l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt prefixCode Label.prefix (.transfer 0) getPrefix putPrefix (PaidGaussianInput.program l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.right default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .right l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt rightCode Label.right (.copy 0 default) getRight putRight (PaidGaussianInput.program l)
 | .copy i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode i) (Label.copy i) (afterCopy i) getIO putIO (PaidWordCopy.program l)
 | .hand i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handCode i) (Label.hand i) (.multiply i (.start 0)) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .multiply i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (multiplyCode i) (Label.multiply i) (afterMul i) getMul putMul (PaidFractionMultiplication.program l)
 | .sub l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt subCode Label.sub (.addition default) getSub putSub (PaidFractionSubtraction.program l)
 | .addition l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt addCode Label.addition .done getAdd putAdd (PaidFractionAdditionFromCodecs.program l)
 | .done=>.load (fun _=>default) .halt

def state (T : Store) (sub : PaidFractionSubtraction.Slot→Bits) (add : PaidFractionAdditionFromCodecs.Slot→Bits) : Slot→Bits
 | .bank b=>T b | .sub k=>sub k | .addition k=>add k | _=>[]
def clean (T : Store) := state T (fun _=>[]) (fun _=>[])
def afterPrefix (z w : G) : Store
 | .reader=>GaussianCodec.encode w | .component 0=>(RedundantGridTable.encode z.1).reverse
 | .component 1=>(RedundantGridTable.encode z.2).reverse | _=>[]
def transferred (T : Store) : Store := Function.update (Function.update T .reader []) .rightRaw (T .reader).reverse

def parsed (z w : G) : Store
 | .component i=>(RedundantGridTable.encode (component z w i)).reverse | _=>[]
def copied (T : Store) (i : Fin 4) : Store := Function.update T (.clone i) (T (.component i))
def handed (T : Store) (i : Fin 4) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T (leftBank i) []) (rightBank i) []) (.mulInput i) word.reverse
def multiplied (T : Store) (i : Fin 4) (word : Bits) : Store :=
 Function.update (Function.update T (.mulInput i) []) (.product i) word.reverse

def copyState (z w : G) : ℕ→Store
 | 0=>parsed z w | j+1=>copied (copyState z w j) ⟨j%4,Nat.mod_lt _ (by decide)⟩
def mulState (z w : G) : ℕ→Store
 | 0=>copyState z w 4
 | j+1=>let i:Fin 4:=⟨j%4,Nat.mod_lt _ (by decide)⟩
   multiplied (handed (mulState z w j) i (mulWord z w i)) i (RedundantGridTable.encode (product z w i))

def subResidual (x y : Frac) (k : PaidFractionSubtraction.Slot) : Bits :=
 if k=PaidFractionSubtraction.sourceXSlot ∨ k=PaidFractionSubtraction.sourceYSlot then [] else
 PaidFractionSubtraction.finalState x y k
def maskedSub (z w : G) := subResidual (product z w 0) (product z w 1)

def addStore (z w : G) := Function.update (Function.update (mulState z w 4) (.product 2) []) (.product 3) []
def addResidual (x y : Frac) : PaidFractionAdditionFromCodecs.Slot→Bits
 | .first=>[] | .second=>[] | k=>PaidFractionAdditionFromCodecs.finalState x y k
def maskedAdd (z w : G) := addResidual (product z w 2) (product z w 3)

def initial (z w : G) : Config := TM2.init inputSlot (input z w).reverse
def finalState (z w : G) := state (addStore z w) (maskedSub z w) (maskedAdd z w)
def handBudget (z w : G) (i : Fin 4) := PaidFractionMultiplicationAdditionHandoff.handoffBudget
 (RedundantGridTable.encode (left z w i)).reverse (RedundantGridTable.encode (right z w i)).reverse
def productBudget (z w : G) (i : Fin 4) := 5000000*(1+(mulWord z w i).length)^3

def budget (z w : G) := GaussianPrefixInput.budget z (GaussianCodec.encode w)+
 20*(1+(GaussianCodec.encode w).length)^2+PaidGaussianInput.budget w+
 (∑ i:Fin 4,PaidWordCopy.budget (RedundantGridTable.encode (component z w i)))+
 (∑ i:Fin 4,(handBudget z w i+productBudget z w i))+
 PaidFractionSubtraction.budget (product z w 0) (product z w 1)+
 PaidFractionAdditionFromCodecs.budget (product z w 2) (product z w 3)+1

theorem real_ne_imag : realSlot≠imagSlot := by decide
theorem input_ne_real : inputSlot≠realSlot := by decide
theorem input_ne_imag : inputSlot≠imagSlot := by decide
theorem initial_state (z w : G) : (initial z w).stk=Function.update (fun _=>[]) inputSlot (input z w).reverse := rfl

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

private theorem prefixCode_inj : Function.Injective prefixCode := by intro a b h;cases a <;> cases b <;> simp_all [prefixCode]
private theorem rightCode_inj : Function.Injective rightCode := by intro a b h;cases a <;> cases b <;> simp_all [rightCode]
private theorem transferCode_inj : Function.Injective transferCode := by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem copyCode_inj (i : Fin 4) : Function.Injective (copyCode i) := by intro a b h;cases a <;> cases b <;> simp_all [copyCode]
private theorem handCode_inj (i : Fin 4) : Function.Injective (handCode i) := by
 fin_cases i <;> intro a b h <;> cases a <;> cases b <;> simp_all [handCode,leftBank,rightBank]
private theorem multiplyCode_inj (i : Fin 4) : Function.Injective (multiplyCode i) := by
 intro a b h;simp only [multiplyCode] at h;split_ifs at h <;> simp_all
private theorem subCode_inj : Function.Injective subCode := by intro a b h;simp only [subCode] at h;split_ifs at h <;> simp_all
private theorem addCode_inj : Function.Injective addCode := by intro a b h;cases a <;> cases b <;> simp_all [addCode]

private theorem prefix_call (z w : G) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z w) ⟨some (.transfer 0),default,clean (afterPrefix z w)⟩
 (GaussianPrefixInput.budget z (GaussianCodec.encode w)) := by
 have hi:initial z w=⟨some (.prefix default),default,
  clean (Function.update (fun _=>[]) .raw (input z w).reverse)⟩:=by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [clean,state,inputSlot,Function.update_apply]
 rw [hi]
 refine lift prefixCode prefixCode_inj Label.prefix (.transfer 0) getPrefix putPrefix
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (GaussianPrefixInput.source_exec z (GaussianCodec.encode w)) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,prefixCode,GaussianPrefixInput.input,input,SchmidtWedgeData.productInput,GaussianCodec.encode]
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank b=>cases b <;> (try (rename_i i;fin_cases i)) <;>
      first | rfl | exact (hk .raw rfl).elim | exact (hk .reader rfl).elim |
       exact (hk .real rfl).elim | exact (hk .imag rfl).elim
   | _=>rfl

private theorem transfer_call (T : Store) (word : Bits) (hr:T .reader=word) (he:T .rightRaw=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),default,clean T⟩
 ⟨some (.right default),default,clean (transferred T)⟩ (20*(1+word.length)^2) := by
 have hr0:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr0 hc
 refine lift transferCode transferCode_inj Label.transfer (.right default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  _ _ _ _ 0 _ ⟨word.length+1,hr0,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [clean,state,transferCode,hr,he]
 · intro k;fin_cases k <;> simp [clean,state,transferCode,transferred,hr]
 · intro k hk;cases k with
   | bank b=>
     have hr:b≠.reader:=by intro he;apply hk 0;subst b;rfl
     have he:b≠.rightRaw:=by intro he;apply hk 1;subst b;rfl
     simp [clean,state,transferred,hr,he]
   | _=>rfl

private theorem right_call (z w : G) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.right default),default,clean (transferred (afterPrefix z w))⟩
 ⟨some (.copy 0 default),default,clean (parsed z w)⟩ (PaidGaussianInput.budget w) := by
 refine lift rightCode rightCode_inj Label.right (.copy 0 default) getRight putRight
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (PaidGaussianInput.source_exec w) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank b=>cases b <;> (try (rename_i i;fin_cases i)) <;>
      first | rfl | exact (hk .raw rfl).elim | exact (hk .real rfl).elim | exact (hk .imag rfl).elim
   | _=>rfl

private theorem copy_call (i : Fin 4) (T : Store) (word : Bits)
 (hs:T (.component i)=word.reverse) (ho:T (.clone i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy i default),default,clean T⟩
 ⟨some (afterCopy i),default,clean (copied T i)⟩ (PaidWordCopy.budget word) := by
 refine lift (copyCode i) (copyCode_inj i) (Label.copy i) (afterCopy i) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  _ _ _ _ default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,copyCode,PaidWordCopy.state,hs,ho]
 · intro k;cases k <;> simp [clean,state,copyCode,copied,PaidWordCopy.finalState,PaidWordCopy.state,hs]
 · intro k hk;cases k with
   | bank b=>
     have ho:b≠.clone i:=by intro he;apply hk .output;subst b;rfl
     simp [clean,state,copied,ho]
   | _=>rfl

private theorem hand_call (i : Fin 4) (T : Store) (a b : Bits)
 (hl:T (leftBank i)=a.reverse) (hr:T (rightBank i)=b.reverse) (ho:T (.mulInput i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.hand i default),default,clean T⟩
 ⟨some (.multiply i (.start 0)),default,clean (handed T i (a++b))⟩
 (PaidFractionMultiplicationAdditionHandoff.handoffBudget a.reverse b.reverse) := by
 refine lift (handCode i) (handCode_inj i) (Label.hand i) (.multiply i (.start 0)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  _ _ _ _ default _ (PaidFractionMultiplicationAdditionHandoff.source_exec a.reverse b.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,handCode,PaidFractionMultiplicationAdditionHandoff.state,hl,hr,ho]
 · intro k;fin_cases i <;> cases k <;> simp [clean,state,handCode,handed,leftBank,rightBank,
    PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank b=>
     have hl:b≠leftBank i:=by intro he;apply hk .first;subst b;rfl
     have hr:b≠rightBank i:=by intro he;apply hk .second;subst b;rfl
     have ho:b≠.mulInput i:=by intro he;apply hk .input;subst b;rfl
     simp [clean,state,handed,hl,hr,ho]
   | _=>rfl

private theorem multiply_final (word : Bits) :
 PaidFractionMultiplication.state (PaidFractionMultiplication.operands [] [] [] [] [] [] [] []) [] [] [] word=
 Function.update (fun _=>[]) PaidFractionMultiplication.Slot.output word := by
 funext k
 cases k with
 | arg i=>fin_cases i <;> rfl
 | work k=>cases k with
   | work j=>cases j <;> rfl
   | _=>rfl
 | output=>rfl

private theorem multiply_call (i : Fin 4) (T : Store) (x y : Frac)
 (hi:T (.mulInput i)=(RedundantGridTable.encode x++RedundantGridTable.encode y).reverse)
 (ho:T (.product i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.multiply i (.start 0)),default,clean T⟩
 ⟨some (afterMul i),default,clean (multiplied T i (RedundantGridTable.encode (mul x y)))⟩
 (5000000*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^3) := by
 have em:=PaidFractionMultiplication.source_exec x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2
 have hei:PaidFractionMultiplication.input x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2=
  RedundantGridTable.encode x++RedundantGridTable.encode y:=by
   simp only [PaidFractionMultiplication.input,RedundantGridTable.encode,List.append_assoc]
 rw [hei,PaidFractionMultiplication.output_encode_mul,multiply_final] at em
 refine lift (multiplyCode i) (multiplyCode_inj i) (Label.multiply i) (afterMul i) getMul putMul
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplication.program (fun _=>rfl)
  _ _ _ _ (.start 0) _ em ?_ ?_ ?_
 · intro k
   by_cases hk:k=mulRaw
   · subst k;simp [multiplyCode,clean,state,hi]
   by_cases he:k=.output
   · subst k;simp [multiplyCode,clean,state,ho,mulRaw]
   simp only [multiplyCode,if_neg hk,if_neg he,clean,state]
   simp only [Function.update_of_ne hk]
 · intro k
   by_cases hk:k=mulRaw
   · subst k;simp [multiplyCode,clean,state,multiplied,mulRaw]
   by_cases he:k=.output
   · subst k;simp [multiplyCode,clean,state,multiplied,mulRaw]
   simp [multiplyCode,if_neg hk,clean,state,he]
 · intro k hk;cases k with
   | bank b=>
     have hi:b≠.mulInput i:=by intro he;apply hk mulRaw;subst b;rfl
     have ho:b≠.product i:=by intro he;apply hk .output;subst b;rfl
     simp [clean,state,multiplied,hi,ho]
   | _=>rfl

private theorem product_call (z w : G) (i : Fin 4) (T : Store)
 (hl:T (leftBank i)=(RedundantGridTable.encode (left z w i)).reverse)
 (hr:T (rightBank i)=(RedundantGridTable.encode (right z w i)).reverse)
 (hi:T (.mulInput i)=[]) (ho:T (.product i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.hand i default),default,clean T⟩
 ⟨some (afterMul i),default,clean (multiplied (handed T i (mulWord z w i)) i (RedundantGridTable.encode (product z w i)))⟩
 (handBudget z w i+productBudget z w i) := by
 have eh:=hand_call i T _ _ hl hr hi
 have em:=multiply_call i (handed T i (mulWord z w i)) (left z w i) (right z w i) (by simp [handed,mulWord]) (by
  fin_cases i <;> simpa [handed,leftBank,rightBank] using ho)
 exact eh.trans em

private theorem sub_call (T : Store) (x y : Frac)
 (hx:T (.product 0)=(RedundantGridTable.encode x).reverse)
 (hy:T (.product 1)=(RedundantGridTable.encode y).reverse) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.sub default),default,clean T⟩
 ⟨some (.addition default),default,state T (subResidual x y) (fun _=>[])⟩
 (PaidFractionSubtraction.budget x y) := by
 refine lift subCode subCode_inj Label.sub (.addition default) getSub putSub
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionSubtraction.program (fun _=>rfl)
  _ _ _ _ default _ (PaidFractionSubtraction.source_exec x y) ?_ ?_ ?_
 · intro k
   by_cases hX:k=PaidFractionSubtraction.sourceXSlot
   · subst k;exact hx
   by_cases hY:k=PaidFractionSubtraction.sourceYSlot
   · subst k;exact hy
   simp only [subCode,if_neg hX,if_neg hY,clean,state]
   cases k with
   | negation j=>cases j <;> simp_all [PaidFractionSubtraction.state,
      PaidFractionNegation.initial,PaidFractionNegation.state,PaidFractionSubtraction.sourceXSlot,PaidFractionSubtraction.sourceYSlot]
   | _=>simp_all [PaidFractionSubtraction.state,PaidFractionSubtraction.sourceXSlot,PaidFractionSubtraction.sourceYSlot]
 · intro k
   by_cases hX:k=PaidFractionSubtraction.sourceXSlot
   · subst k;change T (.product 0)=_;rw [hx];exact (PaidFractionSubtraction.sourceX x y).symm
   by_cases hY:k=PaidFractionSubtraction.sourceYSlot
   · subst k;change T (.product 1)=_;rw [hy];exact (PaidFractionSubtraction.sourceY x y).symm
   simp [subCode,subResidual,state,hX,hY]
 · intro k hk;cases k with
   | sub j=>
     by_cases hj:j=PaidFractionSubtraction.sourceXSlot ∨ j=PaidFractionSubtraction.sourceYSlot
     · simp [state,clean,subResidual,hj]
     · have hh:subCode j=.sub j:=by simp [subCode,not_or.mp hj]
       exact (hk j hh).elim
   | _=>rfl

private theorem add_call (T : Store) (S : PaidFractionSubtraction.Slot→Bits) (x y : Frac)
 (hx:T (.product 2)=(RedundantGridTable.encode x).reverse)
 (hy:T (.product 3)=(RedundantGridTable.encode y).reverse) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.addition default),default,state T S (fun _=>[])⟩
 ⟨some .done,default,state (Function.update (Function.update T (.product 2) []) (.product 3) []) S (addResidual x y)⟩
 (PaidFractionAdditionFromCodecs.budget x y) := by
 refine lift addCode addCode_inj Label.addition .done getAdd putAdd
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionAdditionFromCodecs.program (fun _=>rfl)
  _ _ _ _ default _ (PaidFractionAdditionFromCodecs.source_exec x y) ?_ ?_ ?_
 · intro k;cases k with
   | first=>exact hx
   | second=>exact hy
   | temp b=>cases b <;> rfl
   | _=>rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank b=>
     have h2:b≠.product 2:=by intro he;apply hk .first;subst b;rfl
     have h3:b≠.product 3:=by intro he;apply hk .second;subst b;rfl
     simp [state,h2,h3]
   | addition j=>cases j with
     | first=>rfl
     | second=>rfl
     | temp b=>exact (hk (.temp b) rfl).elim
     | addition a=>exact (hk (.addition a) rfl).elim
   | _=>rfl

/-- The same fixed program parses both original words, makes every required
copy, and performs all four products and both component operations. -/
theorem source_exec (z w : G) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z w) ⟨none,default,finalState z w⟩ (budget z w) := by
 have e0:=prefix_call z w
 have e1:=transfer_call (afterPrefix z w) (GaussianCodec.encode w) rfl rfl
 have e2:=right_call z w
 have e3:=copy_call 0 (copyState z w 0) (RedundantGridTable.encode (component z w 0)) rfl rfl
 have e4:=copy_call 1 (copyState z w 1) (RedundantGridTable.encode (component z w 1)) rfl rfl
 have e5:=copy_call 2 (copyState z w 2) (RedundantGridTable.encode (component z w 2)) rfl rfl
 have e6:=copy_call 3 (copyState z w 3) (RedundantGridTable.encode (component z w 3)) rfl rfl
 have e7:=product_call z w 0 (mulState z w 0) rfl rfl rfl rfl
 have e8:=product_call z w 1 (mulState z w 1) rfl rfl rfl rfl
 have e9:=product_call z w 2 (mulState z w 2) rfl rfl rfl rfl
 have e10:=product_call z w 3 (mulState z w 3) rfl rfl rfl rfl
 have e11:=sub_call (mulState z w 4) (product z w 0) (product z w 1) rfl rfl
 have e12:=add_call (mulState z w 4) (maskedSub z w) (product z w 2) (product z w 3) rfl rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState z w⟩ ⟨none,default,finalState z w⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12).trans ed
 apply ee.mono
 simp only [budget,Fin.sum_univ_four]
 omega

theorem real_output (z w : G) : finalState z w realSlot=
 (RedundantGridTable.encode (SchmidtWedgeData.product z w).1).reverse := by
 change subResidual (product z w 0) (product z w 1) PaidFractionSubtraction.outputSlot=_
 simp only [subResidual,show ¬(PaidFractionSubtraction.outputSlot=PaidFractionSubtraction.sourceXSlot ∨
  PaidFractionSubtraction.outputSlot=PaidFractionSubtraction.sourceYSlot) by decide,if_false]
 exact PaidFractionSubtraction.output _ _

theorem imag_output (z w : G) : finalState z w imagSlot=
 (RedundantGridTable.encode (SchmidtWedgeData.product z w).2).reverse :=
 PaidFractionAdditionFromCodecs.output _ _

theorem outputs (z w : G) :
 finalState z w realSlot=(RedundantGridTable.encode (SchmidtWedgeData.product z w).1).reverse ∧
 finalState z w imagSlot=(RedundantGridTable.encode (SchmidtWedgeData.product z w).2).reverse :=
 ⟨real_output z w,imag_output z w⟩

def inputBudget (b : ℕ) :=
 10000*(32*b+49)^2+10020*(16*b+25)^2+800*(8*b+13)^2+
 20000000*(16*b+25)^3+PaidFractionSubtraction.inputBudget (2*b+1) (2*b+1)+
 PaidFractionAdditionFromCodecs.inputBudget (2*b+1) (2*b+1)+1

theorem budget_bound {b : ℕ} {z w : G} (hz : RedundantCayley.PairBound b z) (hw : RedundantCayley.PairBound b w) :
 budget z w ≤ inputBudget b := by
 have hcomp:∀i:Fin 4,Bound b (component z w i):=by intro i;fin_cases i <;> first | exact hz.1 | exact hz.2 | exact hw.1 | exact hw.2
 have hl:∀i:Fin 4,Bound b (left z w i):=by intro i;fin_cases i <;> first | exact hz.1 | exact hz.2
 have hr:∀i:Fin 4,Bound b (right z w i):=by intro i;fin_cases i <;> first | exact hw.1 | exact hw.2
 have hp:∀i:Fin 4,Bound (2*b+1) (product z w i):=by
  intro i
  simpa only [product,two_mul] using mul_bound (hl i) (hr i)
 have hzlen:=GaussianCodec.encode_length hz
 have hwlen:=GaussianCodec.encode_length hw
 have hprefix:GaussianPrefixInput.budget z (GaussianCodec.encode w) ≤ 10000*(32*b+49)^2:=by
  apply (GaussianPrefixInput.budget_bound _ _).trans
  apply Nat.mul_le_mul_left 10000
  apply Nat.pow_le_pow_left _ 2
  simp only [List.length_append]
  omega
 have hright:PaidGaussianInput.budget w ≤ 10000*(16*b+25)^2:=by
  apply (PaidGaussianInput.budget_bound _).trans
  exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (by omega) 2)
 have htransfer:20*(1+(GaussianCodec.encode w).length)^2 ≤ 20*(16*b+25)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (by omega) 2)
 have hcopy:∀i:Fin 4,PaidWordCopy.budget (RedundantGridTable.encode (component z w i)) ≤ 100*(8*b+13)^2:=by
  intro i
  apply (PaidWordCopy.budget_bound _).trans
  apply Nat.mul_le_mul_left 100
  exact Nat.pow_le_pow_left (by have h:=RedundantGridTable.encode_length (hcomp i);omega) 2
 have hhand:∀i:Fin 4,handBudget z w i ≤ 100*(8*b+13)^2:=by
  intro i
  have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
   (L:=8*b+12) (RedundantGridTable.encode (left z w i)).reverse (RedundantGridTable.encode (right z w i)).reverse
   (by simpa only [List.length_reverse] using RedundantGridTable.encode_length (hl i))
   (by simpa only [List.length_reverse] using RedundantGridTable.encode_length (hr i))
  simpa only [handBudget,show 1+(8*b+12)=8*b+13 by omega] using hh
 have hmul:∀i:Fin 4,productBudget z w i ≤ 5000000*(16*b+25)^3:=by
  intro i
  unfold productBudget mulWord
  apply Nat.mul_le_mul_left 5000000
  apply Nat.pow_le_pow_left _ 3
  have ha:=RedundantGridTable.encode_length (hl i)
  have hb:=RedundantGridTable.encode_length (hr i)
  simp only [List.length_append]
  omega
 have hs:=PaidFractionSubtraction.budget_bound (hp 0) (hp 1)
 have ha:=PaidFractionAdditionFromCodecs.budget_bound (hp 2) (hp 3)
 have hc0:=hcopy 0
 have hc1:=hcopy 1
 have hc2:=hcopy 2
 have hc3:=hcopy 3
 have hh0:=hhand 0
 have hh1:=hhand 1
 have hh2:=hhand 2
 have hh3:=hhand 3
 have hm0:=hmul 0
 have hm1:=hmul 1
 have hm2:=hmul 2
 have hm3:=hmul 3
 unfold budget inputBudget
 simp only [Fin.sum_univ_four]
 omega

theorem inputBudget_cubic (b : ℕ) : inputBudget b ≤ 10000000000000000*(1+b)^3 := by
 unfold inputBudget PaidFractionSubtraction.inputBudget PaidFractionAdditionFromCodecs.inputBudget
 nlinarith only [Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianProduct
