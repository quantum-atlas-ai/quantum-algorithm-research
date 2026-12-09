import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Total phase correction on the three actual unreduced fraction codecs.
The inverse runs its real zero test; the subtraction residues are retained
for the caller's paid cleanup. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhaseFinish
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

inductive Bank where
 | raw | reader | n | m | d | dc | inv | invc | h | literal
 | mulInput (b : Bool) | product (b : Bool) | real | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (k : Bank) | front (k : PaidGaussianInput.Slot)
 | copy (b : Bool) (k : PaidWordCopy.Slot) | inverse (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot)
 | sub (b : Bool) (k : PaidFractionSubtraction.Slot)
 | hand (b : Bool) (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 | multiply (b : Bool) (k : PaidFractionMultiplication.Slot)
 | join (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | front (l : PaidGaussianInput.Label) | transfer (l : Fin 1)
 | copy (b : Bool) (l : PaidWordCopy.Label) | inverse (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Label)
 | sub (b : Bool) (l : PaidFractionSubtraction.Label)
 | hand (b : Bool) (l : PaidFractionMultiplicationAdditionHandoff.Label)
 | multiply (b : Bool) (l : PaidFractionMultiplication.Label)
 | literal | join (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
structure Local where
 front : PaidGaussianInput.Local
 inverse : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Local
 sub : PaidFractionSubtraction.Local
 multiply : PaidFractionMultiplication.Local
 io : Symbol
 deriving Inhabited
noncomputable section
set_option synthInstance.maxSize 10000 in
deriving instance Fintype for Local
end
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev Store := Bank → Bits
abbrev inputSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := SchmidtPhaseData.finishInput
def output (n m d : Frac) := GaussianCodec.encode (SchmidtPhaseData.finishResult n m d)
def hval (n d : Frac) := sub d n
def pval (d : Frac) := inv d
def tval (n d : Frac) := mul (hval n d) (pval d)
def jval (m d : Frac) := mul m (pval d)
def rval (n d : Frac) := sub (ofNat 1) (tval n d)

def frontCode : PaidGaussianInput.Slot → Slot
 | .raw => .bank .raw | .reader => .bank .reader
 | .real => .bank .n | .imag => .bank .m | k => .front k
def transferCode : Fin 2 → Slot | 0 => .bank .reader | _ => .bank .d
def copySource (b : Bool) : Bank := if b then .inv else .d
def copyTarget (b : Bool) : Bank := if b then .invc else .dc
def copyCode (b : Bool) : PaidWordCopy.Slot → Slot
 | .source => .bank (copySource b) | .output => .bank (copyTarget b) | k => .copy b k
def inverseCode : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot → Slot
 | .raw => .bank .d | .output => .bank .inv | k => .inverse k
def subLeft (b : Bool) : Bank := if b then .literal else .dc
def subRight (b : Bool) : Bank := if b then .product false else .n
def subOutput (b : Bool) : Bank := if b then .real else .h
def subCode (b : Bool) (k : PaidFractionSubtraction.Slot) : Slot :=
 if k=PaidFractionSubtraction.sourceXSlot then .bank (subLeft b)
 else if k=PaidFractionSubtraction.sourceYSlot then .bank (subRight b)
 else if k=PaidFractionSubtraction.outputSlot then .bank (subOutput b)
 else .sub b k
def handLeft (b : Bool) : Bank := if b then .m else .h
def handRight (b : Bool) : Bank := if b then .invc else .inv
def handCode (b : Bool) : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => .bank (handLeft b) | .second => .bank (handRight b)
 | .input => .bank (.mulInput b) | k => .hand b k
abbrev mulRaw : PaidFractionMultiplication.Slot := .work (.work .raw)
def mulCode (b : Bool) (k : PaidFractionMultiplication.Slot) : Slot :=
 if k=mulRaw then .bank (.mulInput b) else
 if k=.output then .bank (.product b) else .multiply b k
def joinCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => .bank .real | .second => .bank (.product true)
 | .input => .bank .output | k => .join k

def getFront (v : Local) := v.front
def putFront (v : Local) (w : PaidGaussianInput.Local) : Local := {v with front:=w}
def getInv (v : Local) := v.inverse
def putInv (v : Local) (w : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Local) : Local := {v with inverse:=w}
def getSub (v : Local) := v.sub
def putSub (v : Local) (w : PaidFractionSubtraction.Local) : Local := {v with sub:=w}
def getMul (v : Local) := v.multiply
def putMul (v : Local) (w : PaidFractionMultiplication.Local) : Local := {v with multiply:=w}
def getIO (v : Local) := v.io
def putIO (v : Local) (w : Symbol) : Local := {v with io:=w}

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.transfer 0) getFront putFront (PaidGaussianInput.program l)
 | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.copy false default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .copy false l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode false) (Label.copy false) (.inverse default) getIO putIO (PaidWordCopy.program l)
 | .inverse l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt inverseCode Label.inverse (.copy true default) getInv putInv (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program l)
 | .copy true l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode true) (Label.copy true) (.sub false default) getIO putIO (PaidWordCopy.program l)
 | .sub false l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (subCode false) (Label.sub false) (.hand false default) getSub putSub (PaidFractionSubtraction.program l)
 | .hand false l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handCode false) (Label.hand false) (.multiply false (.start 0)) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .multiply false l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (mulCode false) (Label.multiply false) (.hand true default) getMul putMul (PaidFractionMultiplication.program l)
 | .hand true l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handCode true) (Label.hand true) (.multiply true (.start 0)) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .multiply true l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (mulCode true) (Label.multiply true) .literal getMul putMul (PaidFractionMultiplication.program l)
 | .literal => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank .literal) (RedundantGridTable.encode (ofNat 1)) (.goto (fun _ => .sub true default))
 | .sub true l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (subCode true) (Label.sub true) (.join default) getSub putSub (PaidFractionSubtraction.program l)
 | .join l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt joinCode Label.join .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done => .load (fun _ => default) .halt

def state (T : Store) (S : Bool → PaidFractionSubtraction.Slot → Bits) : Slot → Bits
 | .bank b => T b | .sub b k => S b k | _ => []
def clean (T : Store) := state T (fun _ _ => [])
def afterFront (n m d : Frac) : Store
 | .reader => RedundantGridTable.encode d | .n => (RedundantGridTable.encode n).reverse
 | .m => (RedundantGridTable.encode m).reverse | _ => []
def transferred (T : Store) := Function.update (Function.update T .reader []) .d (T .reader).reverse
def copied (T : Store) (b : Bool) := Function.update T (copyTarget b) (T (copySource b))
def inverted (T : Store) (word : Bits) := Function.update (Function.update T .d []) .inv word.reverse
def subbed (T : Store) (b : Bool) (word : Bits) := Function.update T (subOutput b) word.reverse
def handed (T : Store) (b : Bool) (word : Bits) :=
 Function.update (Function.update (Function.update T (handLeft b) []) (handRight b) []) (.mulInput b) word.reverse
def multiplied (T : Store) (b : Bool) (word : Bits) := Function.update (Function.update T (.mulInput b) []) (.product b) word.reverse
def joined (T : Store) (word : Bits) :=
 Function.update (Function.update (Function.update T .real []) (.product true) []) .output word.reverse
def subResidual (x y : Frac) (k : PaidFractionSubtraction.Slot) : Bits :=
 if k=PaidFractionSubtraction.sourceXSlot ∨ k=PaidFractionSubtraction.sourceYSlot ∨ k=PaidFractionSubtraction.outputSlot
 then [] else PaidFractionSubtraction.finalState x y k

def initial (n m d : Frac) : Config := TM2.init inputSlot (input n m d).reverse
def budget (n m d : Frac) :=
 GaussianPrefixInput.budget (n,m) (RedundantGridTable.encode d)+20*(1+(RedundantGridTable.encode d).length)^2+
 PaidWordCopy.budget (RedundantGridTable.encode d)+10000*(1+(RedundantGridTable.encode d).length)^2+
 PaidWordCopy.budget (RedundantGridTable.encode (pval d))+
 PaidFractionSubtraction.budget d n+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (hval n d)).reverse (RedundantGridTable.encode (pval d)).reverse+
 5000000*(1+(RedundantGridTable.encode (hval n d)++RedundantGridTable.encode (pval d)).length)^3+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode m).reverse (RedundantGridTable.encode (pval d)).reverse+
 5000000*(1+(RedundantGridTable.encode m++RedundantGridTable.encode (pval d)).length)^3+
 82+PaidFractionSubtraction.budget (ofNat 1) (tval n d)+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (rval n d)).reverse (RedundantGridTable.encode (jval m d)).reverse+1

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

private theorem frontCode_inj : Function.Injective frontCode := by intro a b h;cases a <;> cases b <;> simp_all [frontCode]
private theorem transferCode_inj : Function.Injective transferCode := by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem copyCode_inj (b : Bool) : Function.Injective (copyCode b) := by
 cases b <;> intro a c h <;> cases a <;> cases c <;> simp_all [copyCode,copySource,copyTarget]
private theorem inverseCode_inj : Function.Injective inverseCode := by
 intro a b h;cases a <;> cases b <;> simp_all [inverseCode]
private theorem subCode_inj (b : Bool) : Function.Injective (subCode b) := by
 cases b <;> intro a c h <;> simp only [subCode] at h <;> split_ifs at h <;> simp_all [subLeft,subRight,subOutput]
private theorem handCode_inj (b : Bool) : Function.Injective (handCode b) := by
 cases b <;> intro a c h <;> cases a <;> cases c <;> simp_all [handCode,handLeft,handRight]
private theorem mulCode_inj (b : Bool) : Function.Injective (mulCode b) := by
 intro a c h;simp only [mulCode] at h;split_ifs at h <;> simp_all
private theorem joinCode_inj : Function.Injective joinCode := by
 intro a b h;cases a <;> cases b <;> simp_all [joinCode]

private theorem front_call (n m d : Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial n m d) ⟨some (.transfer 0),default,clean (afterFront n m d)⟩
 (GaussianPrefixInput.budget (n,m) (RedundantGridTable.encode d)) := by
 have hi:initial n m d=⟨some (.front default),default,
  clean (Function.update (fun _=>[]) .raw (input n m d).reverse)⟩:=by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [clean,state,inputSlot,Function.update_apply]
 rw [hi]
 refine lift frontCode frontCode_inj Label.front (.transfer 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (GaussianPrefixInput.source_exec (n,m) (RedundantGridTable.encode d)) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,frontCode,GaussianPrefixInput.input,input,SchmidtPhaseData.finishInput]
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank b=>cases b <;>
      first | rfl | exact (hk .raw rfl).elim | exact (hk .reader rfl).elim |
       exact (hk .real rfl).elim | exact (hk .imag rfl).elim
   | _=>rfl

private theorem transfer_call (T : Store) (word : Bits) (hr:T .reader=word) (he:T .d=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),default,clean T⟩
 ⟨some (.copy false default),default,clean (transferred T)⟩ (20*(1+word.length)^2) := by
 have hr0:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr0 hc
 refine lift transferCode transferCode_inj Label.transfer (.copy false default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  _ _ _ _ 0 _ ⟨word.length+1,hr0,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [clean,state,transferCode,hr,he]
 · intro k;fin_cases k <;> simp [clean,state,transferCode,transferred,hr]
 · intro k hk;cases k with
   | bank b=>
     have hr:b≠.reader:=by intro he;apply hk 0;subst b;rfl
     have he:b≠.d:=by intro he;apply hk 1;subst b;rfl
     simp [clean,state,transferred,hr,he]
   | _=>rfl

private theorem copy_call (b : Bool) (T : Store) (word : Bits)
 (hs:T (copySource b)=word.reverse) (ho:T (copyTarget b)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy b default),default,clean T⟩
 ⟨some (if b then .sub false default else .inverse default),default,clean (copied T b)⟩
 (PaidWordCopy.budget word) := by
 refine lift (copyCode b) (copyCode_inj b) (Label.copy b) _ getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (by intro l;cases b <;> rfl)
  _ _ _ _ default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,copyCode,PaidWordCopy.state,hs,ho]
 · intro k;cases b <;> cases k <;> simp [clean,state,copyCode,copied,copySource,copyTarget,PaidWordCopy.finalState,PaidWordCopy.state]
   all_goals simpa [copySource] using hs
 · intro k hk;cases k with
   | bank r=>
     have ho:r≠copyTarget b:=by intro he;apply hk .output;subst r;rfl
     simp [clean,state,copied,ho]
   | _=>rfl

private theorem encode_inverse (d : Frac) :
 RedundantGridTable.encode (inv d)=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output d.num.1 d.num.2 d.den.1 d.den.2 := by
 by_cases hz:d.num.1=d.num.2
 · simp only [RedundantGridTable.encode,inv,dif_pos hz,ofNat,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output,
   if_pos hz,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.zeroCodec,List.append_assoc]
 · simp only [RedundantGridTable.encode,inv,dif_neg hz,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output,if_neg hz,List.append_assoc]

private theorem inverse_final (word : Bits) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.state (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.operands [] [] [] []) [] [] [] [] word=
 Function.update (fun _=>[]) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.output word := by
 funext k;cases k with
 | arg i=>fin_cases i <;> rfl
 | _=>rfl

private theorem inverse_call (T : Store) (d : Frac)
 (hi:T .d=(RedundantGridTable.encode d).reverse) (ho:T .inv=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.inverse default),default,clean T⟩
 ⟨some (.copy true default),default,clean (inverted T (RedundantGridTable.encode (inv d)))⟩
 (10000*(1+(RedundantGridTable.encode d).length)^2) := by
 have e:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.source_exec d.num.1 d.num.2 d.den.1 d.den.2
 have hei:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input d.num.1 d.num.2 d.den.1 d.den.2=RedundantGridTable.encode d:=by
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input,RedundantGridTable.encode,List.append_assoc]
 rw [hei,←encode_inverse,inverse_final] at e
 refine lift inverseCode inverseCode_inj Label.inverse (.copy true default) getInv putInv
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program (fun _=>rfl)
  _ _ _ _ default _ e ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,inverseCode,hi,ho]
 · intro k;cases k <;> simp [clean,state,inverseCode,inverted]
 · intro k hk;cases k with
   | bank b=>
     have hi:b≠.d:=by intro he;apply hk .raw;subst b;rfl
     have ho:b≠.inv:=by intro he;apply hk .output;subst b;rfl
     simp [clean,state,inverted,hi,ho]
   | _=>rfl

private theorem subtraction_initial (x y : Frac) : (PaidFractionSubtraction.initial x y).stk =
 Function.update (Function.update (fun _=>[]) PaidFractionSubtraction.sourceXSlot (RedundantGridTable.encode x).reverse)
 PaidFractionSubtraction.sourceYSlot (RedundantGridTable.encode y).reverse := by
 funext k
 cases k with
 | negation k=>cases k <;> rfl
 | _=>rfl

private theorem sub_call (b : Bool) (T : Store) (S : Bool → PaidFractionSubtraction.Slot → Bits) (x y : Frac)
 (hx:T (subLeft b)=(RedundantGridTable.encode x).reverse)
 (hy:T (subRight b)=(RedundantGridTable.encode y).reverse)
 (ho:T (subOutput b)=[]) (hs:∀ k,S b k=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.sub b default),default,state T S⟩
 ⟨some (if b then .join default else .hand false default),default,
  state (subbed T b (RedundantGridTable.encode (sub x y))) (Function.update S b (subResidual x y))⟩
 (PaidFractionSubtraction.budget x y) := by
 refine lift (subCode b) (subCode_inj b) (Label.sub b) _ getSub putSub
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionSubtraction.program (by intro l;cases b <;> rfl)
  _ _ _ _ default _ (PaidFractionSubtraction.source_exec x y) ?_ ?_ ?_
 · intro k
   change state T S (subCode b k)=(PaidFractionSubtraction.initial x y).stk k
   rw [subtraction_initial]
   by_cases hX:k=PaidFractionSubtraction.sourceXSlot
   · subst k;cases b <;> simpa [subCode,subLeft,state] using hx
   by_cases hY:k=PaidFractionSubtraction.sourceYSlot
   · subst k;cases b <;> simpa [subCode,subRight,state] using hy
   by_cases hO:k=PaidFractionSubtraction.outputSlot
   · subst k
     cases b <;> simp [subOutput] at ho
     all_goals simp [subCode,subOutput,state,ho,PaidFractionSubtraction.sourceXSlot,PaidFractionSubtraction.sourceYSlot,PaidFractionSubtraction.outputSlot]
   simp [subCode,state,hX,hY,hO,hs]
 · intro k
   by_cases hX:k=PaidFractionSubtraction.sourceXSlot
   · subst k
     have h:subOutput b≠subLeft b:=by cases b <;> decide
     simpa [subCode,state,subbed,Ne.symm h,hx] using (PaidFractionSubtraction.sourceX x y).symm
   by_cases hY:k=PaidFractionSubtraction.sourceYSlot
   · subst k
     have h:subOutput b≠subRight b:=by cases b <;> decide
     simpa [subCode,state,subbed,Ne.symm h,hy] using (PaidFractionSubtraction.sourceY x y).symm
   by_cases hO:k=PaidFractionSubtraction.outputSlot
   · subst k
     simpa [subCode,state,subbed,PaidFractionSubtraction.sourceXSlot,PaidFractionSubtraction.sourceYSlot,PaidFractionSubtraction.outputSlot]
      using (PaidFractionSubtraction.output x y).symm
   simp [subCode,state,subResidual,hX,hY,hO]
 · intro j hj
   cases j with
   | bank r=>
     have ho:r≠subOutput b:=by intro he;apply hj PaidFractionSubtraction.outputSlot;subst r;cases b <;> rfl
     simp [state,subbed,ho]
   | sub c k=>
     by_cases hc:c=b
     · subst c
       by_cases hk:k=PaidFractionSubtraction.sourceXSlot ∨ k=PaidFractionSubtraction.sourceYSlot ∨ k=PaidFractionSubtraction.outputSlot
       · simp [state,subResidual,hk,hs]
       · have hX:k≠PaidFractionSubtraction.sourceXSlot:=by intro h;exact hk (Or.inl h)
         have hY:k≠PaidFractionSubtraction.sourceYSlot:=by intro h;exact hk (Or.inr (Or.inl h))
         have hO:k≠PaidFractionSubtraction.outputSlot:=by intro h;exact hk (Or.inr (Or.inr h))
         have hh:subCode b k=.sub b k:=by simp [subCode,hX,hY,hO]
         exact (hj k hh).elim
     · simp [state,hc]
   | _=>rfl

private theorem hand_call (b : Bool) (T : Store) (S : Bool → PaidFractionSubtraction.Slot → Bits) (a c : Bits)
 (hl:T (handLeft b)=a.reverse) (hr:T (handRight b)=c.reverse) (ho:T (.mulInput b)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.hand b default),default,state T S⟩
 ⟨some (.multiply b (.start 0)),default,state (handed T b (a++c)) S⟩
 (PaidFractionMultiplicationAdditionHandoff.handoffBudget a.reverse c.reverse) := by
 refine lift (handCode b) (handCode_inj b) (Label.hand b) (.multiply b (.start 0)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (by intro l;cases b <;> rfl)
  _ _ _ _ default _ (PaidFractionMultiplicationAdditionHandoff.source_exec a.reverse c.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,handCode,PaidFractionMultiplicationAdditionHandoff.state,hl,hr,ho]
 · intro k;cases b <;> cases k <;> simp [state,handCode,handed,handLeft,handRight,
    PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠handLeft b:=by intro he;apply hk .first;subst r;rfl
     have hr:r≠handRight b:=by intro he;apply hk .second;subst r;rfl
     have ho:r≠.mulInput b:=by intro he;apply hk .input;subst r;rfl
     simp [state,handed,hl,hr,ho]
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

private theorem multiply_call (b : Bool) (T : Store) (S : Bool → PaidFractionSubtraction.Slot → Bits) (x y : Frac)
 (hi:T (.mulInput b)=(RedundantGridTable.encode x++RedundantGridTable.encode y).reverse)
 (ho:T (.product b)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.multiply b (.start 0)),default,state T S⟩
 ⟨some (if b then .literal else .hand true default),default,state (multiplied T b (RedundantGridTable.encode (mul x y))) S⟩
 (5000000*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^3) := by
 have em:=PaidFractionMultiplication.source_exec x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2
 have hei:PaidFractionMultiplication.input x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2=
  RedundantGridTable.encode x++RedundantGridTable.encode y:=by
   simp only [PaidFractionMultiplication.input,RedundantGridTable.encode,List.append_assoc]
 rw [hei,PaidFractionMultiplication.output_encode_mul,multiply_final] at em
 refine lift (mulCode b) (mulCode_inj b) (Label.multiply b) _ getMul putMul
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplication.program (by intro l;cases b <;> rfl)
  _ _ _ _ (.start 0) _ em ?_ ?_ ?_
 · intro k
   by_cases hk:k=mulRaw
   · subst k;simp [mulCode,state,hi]
   by_cases he:k=.output
   · subst k;simp [mulCode,state,ho,mulRaw]
   simp only [mulCode,if_neg hk,if_neg he,state]
   simp only [Function.update_of_ne hk]
 · intro k
   by_cases hk:k=mulRaw
   · subst k;simp [mulCode,state,multiplied,mulRaw]
   by_cases he:k=.output
   · subst k;simp [mulCode,state,multiplied,mulRaw]
   simp [mulCode,if_neg hk,state,he]
 · intro k hk;cases k with
   | bank r=>
     have hi:r≠.mulInput b:=by intro he;apply hk mulRaw;subst r;rfl
     have ho:r≠.product b:=by intro he;apply hk .output;subst r;rfl
     simp [state,multiplied,hi,ho]
   | _=>rfl

private theorem literal_call (T : Store) (S : Bool → PaidFractionSubtraction.Slot → Bits) (h:T .literal=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .literal,default,state T S⟩
 ⟨some (.sub true default),default,state (Function.update T .literal (RedundantGridTable.encode (ofNat 1)).reverse) S⟩ 82 := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one];simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2;funext k;cases k <;> simp [state,Function.update_apply,h]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,h,
    RedundantGridTable.encode,ofNat,natBits_length]

private theorem join_call (T : Store) (S : Bool → PaidFractionSubtraction.Slot → Bits) (a b word : Bits)
 (ha:T .real=a.reverse) (hb:T (.product true)=b.reverse) (ho:T .output=[])
 (hw:word=a++b) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.join default),default,state T S⟩
 ⟨some .done,default,state (joined T word) S⟩
 (PaidFractionMultiplicationAdditionHandoff.handoffBudget a.reverse b.reverse) := by
 rw [hw]
 refine lift joinCode joinCode_inj Label.join .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  _ _ _ _ default _ (PaidFractionMultiplicationAdditionHandoff.source_exec a.reverse b.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,joinCode,PaidFractionMultiplicationAdditionHandoff.state,ha,hb,ho]
 · intro k;cases k <;> simp [state,joinCode,joined,PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank r=>
     have ha:r≠.real:=by intro he;apply hk .first;subst r;rfl
     have hb:r≠.product true:=by intro he;apply hk .second;subst r;rfl
     have ho:r≠.output:=by intro he;apply hk .input;subst r;rfl
     simp [state,joined,ha,hb,ho]
   | _=>rfl

def emptyResidual : Bool → PaidFractionSubtraction.Slot → Bits := fun _ _=>[]
def firstResidual (n d : Frac) := Function.update emptyResidual false (subResidual d n)
def finalResidual (n d : Frac) := Function.update (firstResidual n d) true (subResidual (ofNat 1) (tval n d))
def finalStore (n m d : Frac) : Store :=
 let T0:=afterFront n m d
 let T1:=transferred T0
 let T2:=copied T1 false
 let T3:=inverted T2 (RedundantGridTable.encode (pval d))
 let T4:=copied T3 true
 let T5:=subbed T4 false (RedundantGridTable.encode (hval n d))
 let T6:=handed T5 false (RedundantGridTable.encode (hval n d)++RedundantGridTable.encode (pval d))
 let T7:=multiplied T6 false (RedundantGridTable.encode (tval n d))
 let T8:=handed T7 true (RedundantGridTable.encode m++RedundantGridTable.encode (pval d))
 let T9:=multiplied T8 true (RedundantGridTable.encode (jval m d))
 let T10:=Function.update T9 .literal (RedundantGridTable.encode (ofNat 1)).reverse
 let T11:=subbed T10 true (RedundantGridTable.encode (rval n d))
 joined T11 (output n m d)
def finalState (n m d : Frac) := state (finalStore n m d) (finalResidual n d)

/-- The fixed controller executes all steps from the three original codecs.
Both subtraction programs retain their real source and arithmetic residues. -/
theorem source_exec (n m d : Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial n m d) ⟨none,default,finalState n m d⟩ (budget n m d) := by
 let T0:=afterFront n m d
 let T1:=transferred T0
 let T2:=copied T1 false
 let T3:=inverted T2 (RedundantGridTable.encode (pval d))
 let T4:=copied T3 true
 let T5:=subbed T4 false (RedundantGridTable.encode (hval n d))
 let T6:=handed T5 false (RedundantGridTable.encode (hval n d)++RedundantGridTable.encode (pval d))
 let T7:=multiplied T6 false (RedundantGridTable.encode (tval n d))
 let T8:=handed T7 true (RedundantGridTable.encode m++RedundantGridTable.encode (pval d))
 let T9:=multiplied T8 true (RedundantGridTable.encode (jval m d))
 let T10:=Function.update T9 .literal (RedundantGridTable.encode (ofNat 1)).reverse
 let T11:=subbed T10 true (RedundantGridTable.encode (rval n d))
 let T12:=joined T11 (output n m d)
 let S0:=emptyResidual
 let S1:=firstResidual n d
 let S2:=finalResidual n d
 have e0:=front_call n m d
 have e1:=transfer_call T0 (RedundantGridTable.encode d) rfl rfl
 have e2:=copy_call false T1 (RedundantGridTable.encode d) rfl rfl
 have e3:=inverse_call T2 d rfl rfl
 have e4:=copy_call true T3 (RedundantGridTable.encode (pval d)) rfl rfl
 have e5:=sub_call false T4 S0 d n rfl rfl rfl (by intro k;rfl)
 have e6:=hand_call false T5 S1 (RedundantGridTable.encode (hval n d)) (RedundantGridTable.encode (pval d)) rfl rfl rfl
 have e7:=multiply_call false T6 S1 (hval n d) (pval d) rfl rfl
 have e8:=hand_call true T7 S1 (RedundantGridTable.encode m) (RedundantGridTable.encode (pval d)) rfl rfl rfl
 have e9:=multiply_call true T8 S1 m (pval d) rfl rfl
 have e10:=literal_call T9 S1 rfl
 have e11:=sub_call true T10 S1 (ofNat 1) (tval n d) rfl rfl rfl (by intro k;rfl)
 have e12:=join_call T11 S2 (RedundantGridTable.encode (rval n d)) (RedundantGridTable.encode (jval m d))
  (output n m d) rfl rfl rfl rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state T12 S2⟩ ⟨none,default,state T12 S2⟩ 1:=⟨1,rfl,le_rfl⟩
 have e:=((((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12).trans ed
 simpa only [T0,T1,T2,T3,T4,T5,T6,T7,T8,T9,T10,T11,T12,S0,S1,S2,
  emptyResidual,firstResidual,finalResidual,finalStore,finalState,clean,budget,hval,pval,tval,jval,rval] using e

theorem output_correct (n m d : Frac) : finalState n m d outputSlot=(output n m d).reverse := by
 simp [finalState,state,finalStore,joined]

theorem input_lengths (n m d : Frac) :
 (RedundantGridTable.encode n).length ≤ (input n m d).length ∧
 (RedundantGridTable.encode m).length ≤ (input n m d).length ∧
 (RedundantGridTable.encode d).length ≤ (input n m d).length := by
 simp only [input,SchmidtPhaseData.finishInput,GaussianCodec.encode,List.length_append]
 omega

theorem input_bounds (n m d : Frac) :
 Bound (input n m d).length n ∧ Bound (input n m d).length m ∧ Bound (input n m d).length d := by
 obtain ⟨hn,hm,hd⟩:=input_lengths n m d
 exact ⟨mono (ScaledDyadicSqrtData.codec_bound n) hn,mono (ScaledDyadicSqrtData.codec_bound m) hm,
  mono (ScaledDyadicSqrtData.codec_bound d) hd⟩

theorem output_length (n m d : Frac) :
 (output n m d).length ≤ 48*(input n m d).length+104 := by
 obtain ⟨hn,hm,hd⟩:=input_bounds n m d
 have h:=GaussianCodec.encode_length (SchmidtPhaseData.finishResult_bound hn hm hd)
 unfold output
 omega

def sourceCoefficient : ℕ := 100000000000000000000

/-- The whole source budget is cubic in the only supplied three-fraction
word. The bound includes real copies, both multipliers, inverse, two
subtractions, literal emission, all handoffs and the terminal instruction. -/
theorem budget_cubic (n m d : Frac) :
 budget n m d ≤ sourceCoefficient*(1+(input n m d).length)^3 := by
 let L:=(input n m d).length
 obtain ⟨hn,hm,hd⟩:=input_lengths n m d
 obtain ⟨hnB,hmB,hdB⟩:=input_bounds n m d
 have hP:Bound L (pval d):=inv_bound hdB
 have hH:Bound (2*L+2) (hval n d):=mono (sub_bound hdB hnB) (by omega)
 have hT:Bound (3*L+3) (tval n d):=mono (mul_bound hH hP) (by omega)
 have hJ:Bound (2*L+1) (jval m d):=mono (mul_bound hmB hP) (by omega)
 have hR:Bound (3*L+5) (rval n d):=mono
  (sub_bound (ofNat_bound (b:=0) (n:=1) (by decide)) hT) (by omega)
 have hPL:(RedundantGridTable.encode (pval d)).length ≤ 8*L+12:=RedundantGridTable.encode_length hP
 have hHL:(RedundantGridTable.encode (hval n d)).length ≤ 16*L+28:=by
  have h:=RedundantGridTable.encode_length hH
  omega
 have hJL:(RedundantGridTable.encode (jval m d)).length ≤ 16*L+20:=by
  have h:=RedundantGridTable.encode_length hJ
  omega
 have hRL:(RedundantGridTable.encode (rval n d)).length ≤ 24*L+52:=by
  have h:=RedundantGridTable.encode_length hR
  omega
 have hSub1:=PaidFractionSubtraction.budget_bound hdB hnB
 change PaidFractionSubtraction.budget d n ≤ PaidFractionSubtraction.inputBudget L L at hSub1
 have hSub2:=PaidFractionSubtraction.budget_bound (ofNat_bound (b:=0) (n:=1) (by decide)) hT
 have hCopyD:PaidWordCopy.budget (RedundantGridTable.encode d) ≤ 100*(1+L)^2:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hd 1) 2))
 have hCopyP:PaidWordCopy.budget (RedundantGridTable.encode (pval d)) ≤ 100*(1+16*L+28)^2:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega) 2))
 have hHandH:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L:=16*L+28)
  (RedundantGridTable.encode (hval n d)).reverse (RedundantGridTable.encode (pval d)).reverse
  (by simpa only [List.length_reverse] using hHL) (by simp only [List.length_reverse];omega)
 have hHandJ:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L:=16*L+28)
  (RedundantGridTable.encode m).reverse (RedundantGridTable.encode (pval d)).reverse
  (by simp only [List.length_reverse];omega) (by simp only [List.length_reverse];omega)
 have hHandFinal:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L:=24*L+52)
  (RedundantGridTable.encode (rval n d)).reverse (RedundantGridTable.encode (jval m d)).reverse
  (by simpa only [List.length_reverse] using hRL) (by simp only [List.length_reverse];omega)
 have hHandH' : PaidFractionMultiplicationAdditionHandoff.handoffBudget
  (RedundantGridTable.encode (hval n d)).reverse (RedundantGridTable.encode (pval d)).reverse ≤
  100*(1+16*L+28)^2 := by simpa only [Nat.add_assoc] using hHandH
 have hHandJ' : PaidFractionMultiplicationAdditionHandoff.handoffBudget
  (RedundantGridTable.encode m).reverse (RedundantGridTable.encode (pval d)).reverse ≤
  100*(1+16*L+28)^2 := by simpa only [Nat.add_assoc] using hHandJ
 have hHandFinal' : PaidFractionMultiplicationAdditionHandoff.handoffBudget
  (RedundantGridTable.encode (rval n d)).reverse (RedundantGridTable.encode (jval m d)).reverse ≤
  100*(1+24*L+52)^2 := by simpa only [Nat.add_assoc] using hHandFinal
 have hMulH:(1+(RedundantGridTable.encode (hval n d)++RedundantGridTable.encode (pval d)).length)^3 ≤ (24*L+41)^3:=by
  apply Nat.pow_le_pow_left
  simp only [List.length_append]
  omega
 have hMulJ:(1+(RedundantGridTable.encode m++RedundantGridTable.encode (pval d)).length)^3 ≤ (24*L+41)^3:=by
  apply Nat.pow_le_pow_left
  simp only [List.length_append]
  omega
 have hTransfer:(1+(RedundantGridTable.encode d).length)^2 ≤ (1+L)^2:=
  Nat.pow_le_pow_left (Nat.add_le_add_left hd 1) 2
 have hPrefix:GaussianPrefixInput.budget (n,m) (RedundantGridTable.encode d)=10000*(1+L)^2:=rfl
 have hEnvelope:budget n m d ≤ 20120*(1+L)^2+300*(1+16*L+28)^2+
  10000000*(24*L+41)^3+PaidFractionSubtraction.inputBudget L L+
  PaidFractionSubtraction.inputBudget 0 (3*L+3)+100*(1+24*L+52)^2+83 := by
  unfold budget
  rw [hPrefix]
  omega
 unfold sourceCoefficient
 change budget n m d ≤ 100000000000000000000*(1+L)^3
 apply hEnvelope.trans
 unfold PaidFractionSubtraction.inputBudget
 nlinarith only [Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3)]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhaseFinish
