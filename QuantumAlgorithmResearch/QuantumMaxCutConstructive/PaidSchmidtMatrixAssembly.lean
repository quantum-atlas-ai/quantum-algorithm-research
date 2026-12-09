import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixAssembly
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual prepared Schmidt matrix from the phase and root codecs. Three
intrinsic products share a physically copied total inverse. The existing
candidate assembly performs its own actual negations and eight copies.
All remaining workspaces are retained for the caller's paid cleanup. -/
set_option autoImplicit false
open Turing
open scoped BigOperators
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtMatrixAssembly
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev G := RedundantCayley.Gaussian

inductive Bank where
 | raw | reader | re | im | root | inv | invA | invB | literal7
 | mulInput (i : Fin 3) | quotient (i : Fin 3) | part (i : Fin 4) | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | front (k : PaidGaussianInput.Slot)
 | inverse (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot) | copy (b : Bool) (k : PaidWordCopy.Slot)
 | hand (i : Fin 3) (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 | multiply (i : Fin 3) (k : PaidFractionMultiplication.Slot)
 | negate (k : PaidFractionNegation.Slot) | assembly (k : PaidCandidateMatrixAssembly.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | front (l : PaidGaussianInput.Label) | transfer (l : Fin 1)
 | inverse (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Label) | copy (b : Bool) (l : PaidWordCopy.Label)
 | literal7 | hand (i : Fin 3) (l : PaidFractionMultiplicationAdditionHandoff.Label)
 | multiply (i : Fin 3) (l : PaidFractionMultiplication.Label)
 | negate (l : PaidFractionNegation.Label) | literal0
 | assembly (l : PaidCandidateMatrixAssembly.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
structure Local where
 front : PaidGaussianInput.Local
 inverse : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Local
 multiply : PaidFractionMultiplication.Local
 negate : PaidFractionNegation.Local
 assembly : PaidCandidateMatrixAssembly.Local
 io : Symbol
 deriving Inhabited
noncomputable section
set_option synthInstance.maxSize 10000 in
deriving instance Fintype for Local
end
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev Store := Bank→Bits
abbrev inputSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output

def operand (z : G) : Fin 3→Frac | 0=>ofNat 7 | 1=>z.1 | _=>z.2
def quotient (z : G) (s : Frac) (i : Fin 3) := mul (operand z i) (inv s)
def input (z : G) (s : Frac) := GaussianCodec.encode z++RedundantGridTable.encode s

def frontCode : PaidGaussianInput.Slot→Slot
 | .raw=>.bank .raw | .reader=>.bank .reader | .real=>.bank .re | .imag=>.bank .im | k=>.front k
def transferCode : Fin 2→Slot | 0=>.bank .reader | _=>.bank .root
def inverseCode : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot→Slot
 | .raw=>.bank .root | .output=>.bank .inv | k=>.inverse k
def copyTarget (b : Bool) : Bank := if b then .invB else .invA
def copyCode (b : Bool) : PaidWordCopy.Slot→Slot
 | .source=>.bank .inv | .output=>.bank (copyTarget b) | k=>.copy b k
def handLeft : Fin 3→Bank | 0=>.literal7 | 1=>.re | _=>.im
def handRight : Fin 3→Bank | 0=>.inv | 1=>.invA | _=>.invB
def handCode (i : Fin 3) : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank (handLeft i) | .second=>.bank (handRight i)
 | .input=>.bank (.mulInput i) | k=>.hand i k
abbrev mulRaw : PaidFractionMultiplication.Slot := .work (.work .raw)
def mulOutput : Fin 3→Bank | 0=>.part 0 | 1=>.quotient 1 | _=>.part 3
def mulCode (i : Fin 3) (k : PaidFractionMultiplication.Slot) : Slot :=
 if k=mulRaw then .bank (.mulInput i) else if k=.output then .bank (mulOutput i) else .multiply i k
def negCode : PaidFractionNegation.Slot→Slot
 | .source=>.bank (.quotient 1) | .output=>.bank (.part 2) | k=>.negate k
def assemblyCode : PaidCandidateMatrixAssembly.Slot→Slot
 | .part i=>.bank (.part i) | .output=>.bank .output | k=>.assembly k

def getFront (v : Local) := v.front
def putFront (v : Local) (w : PaidGaussianInput.Local) : Local := {v with front:=w}
def getInv (v : Local) := v.inverse
def putInv (v : Local) (w : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Local) : Local := {v with inverse:=w}
def getMul (v : Local) := v.multiply
def putMul (v : Local) (w : PaidFractionMultiplication.Local) : Local := {v with multiply:=w}
def getNeg (v : Local) := v.negate
def putNeg (v : Local) (w : PaidFractionNegation.Local) : Local := {v with negate:=w}
def getAssembly (v : Local) := v.assembly
def putAssembly (v : Local) (w : PaidCandidateMatrixAssembly.Local) : Local := {v with assembly:=w}
def getIO (v : Local) := v.io
def putIO (v : Local) (w : Symbol) : Local := {v with io:=w}
def afterMul (i : Fin 3) : Label := if h:i.val+1<3 then .hand ⟨i.val+1,h⟩ default else .negate default

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.transfer 0) getFront putFront (PaidGaussianInput.program l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.inverse default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .inverse l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt inverseCode Label.inverse (.copy false default) getInv putInv (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program l)
 | .copy b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode b) (Label.copy b) (if b then .literal7 else .copy true default)
    getIO putIO (PaidWordCopy.program l)
 | .literal7=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank .literal7) (RedundantGridTable.encode (ofNat 7)) (.goto (fun _=>.hand 0 default))
 | .hand i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handCode i) (Label.hand i) (.multiply i (.start 0))
    getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .multiply i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (mulCode i) (Label.multiply i) (afterMul i) getMul putMul (PaidFractionMultiplication.program l)
 | .negate l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt negCode Label.negate .literal0 getNeg putNeg (PaidFractionNegation.program l)
 | .literal0=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank (.part 1)) (RedundantGridTable.encode (ofNat 0)) (.goto (fun _=>.assembly default))
 | .assembly l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt assemblyCode Label.assembly .done getAssembly putAssembly (PaidCandidateMatrixAssembly.program l)
 | .done=>.load (fun _=>default) .halt

def state (T : Store) (A : PaidCandidateMatrixAssembly.Slot→Bits) : Slot→Bits
 | .bank b=>T b | .assembly k=>A k | _=>[]
def clean (T : Store) := state T (fun _=>[])
def afterFront (z : G) (s : Frac) : Store
 | .reader=>RedundantGridTable.encode s | .re=>(RedundantGridTable.encode z.1).reverse
 | .im=>(RedundantGridTable.encode z.2).reverse | _=>[]
def transferred (T : Store) := Function.update (Function.update T .reader []) .root (T .reader).reverse
def inverted (T : Store) (word : Bits) := Function.update (Function.update T .root []) .inv word.reverse
def copied (T : Store) (b : Bool) := Function.update T (copyTarget b) (T .inv)
def handed (T : Store) (i : Fin 3) (word : Bits) :=
 Function.update (Function.update (Function.update T (handLeft i) []) (handRight i) []) (.mulInput i) word.reverse
def multiplied (T : Store) (i : Fin 3) (word : Bits) :=
 Function.update (Function.update T (.mulInput i) []) (mulOutput i) word.reverse
def negated (T : Store) (word : Bits) := Function.update T (.part 2) word.reverse
def assemblyResidual (f : CandidateMatrixData.Parts) (k : PaidCandidateMatrixAssembly.Slot) : Bits :=
 match k with | .part _ | .output=>[] | _=>PaidCandidateMatrixAssembly.finalState f k
def assembled (T : Store) (word : Bits) := Function.update T .output word.reverse
def initial (z : G) (s : Frac) : Config := TM2.init inputSlot (input z s).reverse

def handBudget (z : G) (s : Frac) (i : Fin 3) :=
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (operand z i)).reverse
  (RedundantGridTable.encode (inv s)).reverse
def productBudget (z : G) (s : Frac) (i : Fin 3) :=
 5000000*(1+(RedundantGridTable.encode (operand z i)++RedundantGridTable.encode (inv s)).length)^3
def budget (z : G) (s : Frac) :=
 GaussianPrefixInput.budget z (RedundantGridTable.encode s)+20*(1+(RedundantGridTable.encode s).length)^2+
 10000*(1+(RedundantGridTable.encode s).length)^2+2*PaidWordCopy.budget (RedundantGridTable.encode (inv s))+170+
 (∑ i : Fin 3, (handBudget z s i+productBudget z s i))+PaidFractionNegation.budget (quotient z s 1)+50+
 PaidCandidateMatrixAssembly.budget (SchmidtMatrixData.parts z s)+1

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
private theorem inverseCode_inj : Function.Injective inverseCode := by intro a b h;cases a <;> cases b <;> simp_all [inverseCode]
private theorem copyCode_inj (b : Bool) : Function.Injective (copyCode b) := by
 cases b <;> intro a c h <;> cases a <;> cases c <;> simp_all [copyCode,copyTarget]
private theorem handCode_inj (i : Fin 3) : Function.Injective (handCode i) := by
 fin_cases i <;> intro a b h <;> cases a <;> cases b <;> simp_all [handCode,handLeft,handRight]
private theorem mulCode_inj (i : Fin 3) : Function.Injective (mulCode i) := by
 fin_cases i <;> intro a b h <;> simp only [mulCode] at h <;> split_ifs at h <;> simp_all [mulOutput]
private theorem negCode_inj : Function.Injective negCode := by
 intro a b h;cases a <;> cases b <;> simp_all [negCode]
private theorem assemblyCode_inj : Function.Injective assemblyCode := by
 intro a b h;cases a <;> cases b <;> simp_all [assemblyCode]

private theorem front_call (z : G) (s : Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z s) ⟨some (.transfer 0),default,clean (afterFront z s)⟩
 (GaussianPrefixInput.budget z (RedundantGridTable.encode s)) := by
 have hi:initial z s=⟨some (.front default),default,
  clean (Function.update (fun _=>[]) .raw (input z s).reverse)⟩:=by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [clean,state,inputSlot,Function.update_apply]
 rw [hi]
 refine lift frontCode frontCode_inj Label.front (.transfer 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (GaussianPrefixInput.source_exec z (RedundantGridTable.encode s)) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,frontCode,GaussianPrefixInput.input,input]
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank b=>cases b <;>
      first | rfl | exact (hk .raw rfl).elim | exact (hk .reader rfl).elim |
       exact (hk .real rfl).elim | exact (hk .imag rfl).elim
   | _=>rfl

private theorem transfer_call (T : Store) (word : Bits) (hr:T .reader=word) (he:T .root=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),default,clean T⟩
 ⟨some (.inverse default),default,clean (transferred T)⟩ (20*(1+word.length)^2) := by
 have hr0:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr0 hc
 refine lift transferCode transferCode_inj Label.transfer (.inverse default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  _ _ _ _ 0 _ ⟨word.length+1,hr0,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [clean,state,transferCode,hr,he]
 · intro k;fin_cases k <;> simp [clean,state,transferCode,transferred,hr]
 · intro k hk;cases k with
   | bank b=>
     have hr:b≠.reader:=by intro he;apply hk 0;subst b;rfl
     have he:b≠.root:=by intro he;apply hk 1;subst b;rfl
     simp [clean,state,transferred,hr,he]
   | _=>rfl

private theorem encode_inverse (s : Frac) :
 RedundantGridTable.encode (inv s)=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output s.num.1 s.num.2 s.den.1 s.den.2 := by
 by_cases hz:s.num.1=s.num.2
 · simp only [RedundantGridTable.encode,inv,dif_pos hz,ofNat,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output,
   if_pos hz,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.zeroCodec,List.append_assoc]
 · simp only [RedundantGridTable.encode,inv,dif_neg hz,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output,if_neg hz,List.append_assoc]

private theorem inverse_final (word : Bits) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.state (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.operands [] [] [] []) [] [] [] [] word=
 Function.update (fun _=>[]) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.output word := by
 funext k;cases k with
 | arg i=>fin_cases i <;> rfl
 | _=>rfl

private theorem inverse_call (T : Store) (s : Frac)
 (hi:T .root=(RedundantGridTable.encode s).reverse) (ho:T .inv=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.inverse default),default,clean T⟩
 ⟨some (.copy false default),default,clean (inverted T (RedundantGridTable.encode (inv s)))⟩
 (10000*(1+(RedundantGridTable.encode s).length)^2) := by
 have e:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.source_exec s.num.1 s.num.2 s.den.1 s.den.2
 have hei:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input s.num.1 s.num.2 s.den.1 s.den.2=RedundantGridTable.encode s:=by
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input,RedundantGridTable.encode,List.append_assoc]
 rw [hei,←encode_inverse,inverse_final] at e
 refine lift inverseCode inverseCode_inj Label.inverse (.copy false default) getInv putInv
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program (fun _=>rfl)
  _ _ _ _ default _ e ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,inverseCode,hi,ho]
 · intro k;cases k <;> simp [clean,state,inverseCode,inverted]
 · intro k hk;cases k with
   | bank b=>
     have hi:b≠.root:=by intro he;apply hk .raw;subst b;rfl
     have ho:b≠.inv:=by intro he;apply hk .output;subst b;rfl
     simp [clean,state,inverted,hi,ho]
   | _=>rfl

private theorem copy_call (b : Bool) (T : Store) (word : Bits)
 (hs:T .inv=word.reverse) (ho:T (copyTarget b)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy b default),default,clean T⟩
 ⟨some (if b then .literal7 else .copy true default),default,clean (copied T b)⟩
 (PaidWordCopy.budget word) := by
 refine lift (copyCode b) (copyCode_inj b) (Label.copy b) _ getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (by intro l;cases b <;> rfl)
  _ _ _ _ default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,copyCode,PaidWordCopy.state,hs,ho]
 · intro k;cases b <;> cases k <;> simp [clean,state,copyCode,copied,copyTarget,PaidWordCopy.finalState,PaidWordCopy.state]
   all_goals simpa using hs
 · intro k hk;cases k with
   | bank r=>
     have ho:r≠copyTarget b:=by intro he;apply hk .output;subst r;rfl
     simp [clean,state,copied,ho]
   | _=>rfl

private theorem literal7_call (T : Store) (h:T .literal7=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .literal7,default,clean T⟩
 ⟨some (.hand 0 default),default,clean (Function.update T .literal7 (RedundantGridTable.encode (ofNat 7)).reverse)⟩ 170 := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one];simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2;funext k;cases k <;> simp [clean,state,Function.update_apply,h]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,clean,state,h,
    RedundantGridTable.encode,ofNat,natBits_length]
   norm_num [show (7:ℕ).bits.length=3 from rfl]

private theorem hand_call (i : Fin 3) (T : Store) (a b : Bits)
 (hl:T (handLeft i)=a.reverse) (hr:T (handRight i)=b.reverse) (ho:T (.mulInput i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.hand i default),default,clean T⟩
 ⟨some (.multiply i (.start 0)),default,clean (handed T i (a++b))⟩
 (PaidFractionMultiplicationAdditionHandoff.handoffBudget a.reverse b.reverse) := by
 refine lift (handCode i) (handCode_inj i) (Label.hand i) (.multiply i (.start 0)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  _ _ _ _ default _ (PaidFractionMultiplicationAdditionHandoff.source_exec a.reverse b.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,handCode,PaidFractionMultiplicationAdditionHandoff.state,hl,hr,ho]
 · intro k;fin_cases i <;> cases k <;> simp [clean,state,handCode,handed,handLeft,handRight,
    PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠handLeft i:=by intro he;apply hk .first;subst r;rfl
     have hr:r≠handRight i:=by intro he;apply hk .second;subst r;rfl
     have ho:r≠.mulInput i:=by intro he;apply hk .input;subst r;rfl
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

private theorem multiply_call (i : Fin 3) (T : Store) (x y : Frac)
 (hi:T (.mulInput i)=(RedundantGridTable.encode x++RedundantGridTable.encode y).reverse)
 (ho:T (mulOutput i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.multiply i (.start 0)),default,clean T⟩
 ⟨some (afterMul i),default,clean (multiplied T i (RedundantGridTable.encode (mul x y)))⟩
 (5000000*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^3) := by
 have em:=PaidFractionMultiplication.source_exec x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2
 have hei:PaidFractionMultiplication.input x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2=
  RedundantGridTable.encode x++RedundantGridTable.encode y:=by
   simp only [PaidFractionMultiplication.input,RedundantGridTable.encode,List.append_assoc]
 rw [hei,PaidFractionMultiplication.output_encode_mul,multiply_final] at em
 refine lift (mulCode i) (mulCode_inj i) (Label.multiply i) (afterMul i) getMul putMul
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplication.program (fun _=>rfl)
  _ _ _ _ (.start 0) _ em ?_ ?_ ?_
 · intro k
   by_cases hk:k=mulRaw
   · subst k;simp [mulCode,clean,state,hi]
   by_cases he:k=.output
   · subst k;simp [mulCode,clean,state,ho,mulRaw]
   simp only [mulCode,if_neg hk,if_neg he,clean,state]
   simp only [Function.update_of_ne hk]
 · intro k
   by_cases hk:k=mulRaw
   · subst k;fin_cases i <;> simp [mulCode,clean,state,multiplied,mulRaw,mulOutput]
   by_cases he:k=.output
   · subst k;fin_cases i <;> simp [mulCode,clean,state,multiplied,mulRaw,mulOutput]
   simp [mulCode,if_neg hk,clean,state,he]
 · intro k hk;cases k with
   | bank r=>
     have hi:r≠.mulInput i:=by intro he;apply hk mulRaw;subst r;rfl
     have ho:r≠mulOutput i:=by intro he;apply hk .output;subst r;rfl
     simp [clean,state,multiplied,hi,ho]
   | _=>rfl

private theorem neg_call (T : Store) (x : Frac)
 (hs:T (.quotient 1)=(RedundantGridTable.encode x).reverse) (ho:T (.part 2)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.negate default),default,clean T⟩
 ⟨some .literal0,default,clean (negated T (RedundantGridTable.encode (neg x)))⟩
 (PaidFractionNegation.budget x) := by
 refine lift negCode negCode_inj Label.negate .literal0 getNeg putNeg
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionNegation.program (fun _=>rfl)
  _ _ _ _ default _ (PaidFractionNegation.source_exec x) ?_ ?_ ?_
 · intro k;cases k <;> simp [clean,state,negCode,PaidFractionNegation.state,hs,ho]
 · intro k;cases k <;> simp [clean,state,negCode,negated,PaidFractionNegation.finalState,PaidFractionNegation.state,hs]
 · intro k hk;cases k with
   | bank r=>
     have ho:r≠.part 2:=by intro he;apply hk .output;subst r;rfl
     simp [clean,state,negated,ho]
   | _=>rfl

private theorem literal0_call (T : Store) (h:T (.part 1)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .literal0,default,clean T⟩
 ⟨some (.assembly default),default,clean (Function.update T (.part 1) (RedundantGridTable.encode (ofNat 0)).reverse)⟩ 50 := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one];simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2;funext k;cases k <;> simp [clean,state,Function.update_apply,h]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,clean,state,h,
    RedundantGridTable.encode,ofNat,natBits_length]

private theorem assembly_call (T : Store) (f : CandidateMatrixData.Parts)
 (hp:∀ i,T (.part i)=(RedundantGridTable.encode (f i)).reverse) (ho:T .output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.assembly default),default,clean T⟩
 ⟨some .done,default,state (assembled T (CandidateMatrixData.encodeParts f)) (assemblyResidual f)⟩
 (PaidCandidateMatrixAssembly.budget f) := by
 refine lift assemblyCode assemblyCode_inj Label.assembly .done getAssembly putAssembly
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidCandidateMatrixAssembly.program (fun _=>rfl)
  _ _ _ _ default _ (PaidCandidateMatrixAssembly.source_exec f) ?_ ?_ ?_
 · intro k
   cases k with
   | negAi j => cases j <;> rfl
   | negBr j => cases j <;> rfl
   | _ => simp [clean,state,assemblyCode,PaidCandidateMatrixAssembly.initialStack,
       PaidCandidateMatrixAssembly.state,hp,ho]
 · intro k;cases k with
   | part i=>simpa [state,assemblyCode,assembled] using (hp i).trans (PaidCandidateMatrixAssembly.part_preserved f i).symm
   | output=>simpa [state,assemblyCode,assembled] using (PaidCandidateMatrixAssembly.output f).symm
   | _=>rfl
 · intro k hk;cases k with
   | bank b=>
     cases b with
     | part i=>exact (hk (.part i) rfl).elim
     | output=>exact (hk .output rfl).elim
     | _=>rfl
   | assembly a=>
     cases a with
     | part i=>rfl
     | output=>rfl
     | negAi j=>exact (hk (.negAi j) rfl).elim
     | negBr j=>exact (hk (.negBr j) rfl).elim
     | temporary=>exact (hk .temporary rfl).elim
     | buffer=>exact (hk .buffer rfl).elim
   | _=>rfl

def finalStore (z : G) (s : Frac) : Store :=
 let T0:=afterFront z s
 let T1:=transferred T0
 let T2:=inverted T1 (RedundantGridTable.encode (inv s))
 let T3:=copied T2 false
 let T4:=copied T3 true
 let T5:=Function.update T4 .literal7 (RedundantGridTable.encode (ofNat 7)).reverse
 let T6:=handed T5 0 (RedundantGridTable.encode (operand z 0)++RedundantGridTable.encode (inv s))
 let T7:=multiplied T6 0 (RedundantGridTable.encode (quotient z s 0))
 let T8:=handed T7 1 (RedundantGridTable.encode (operand z 1)++RedundantGridTable.encode (inv s))
 let T9:=multiplied T8 1 (RedundantGridTable.encode (quotient z s 1))
 let T10:=handed T9 2 (RedundantGridTable.encode (operand z 2)++RedundantGridTable.encode (inv s))
 let T11:=multiplied T10 2 (RedundantGridTable.encode (quotient z s 2))
 let T12:=negated T11 (RedundantGridTable.encode (neg (quotient z s 1)))
 let T13:=Function.update T12 (.part 1) (RedundantGridTable.encode (ofNat 0)).reverse
 assembled T13 (CandidateMatrixData.encodeParts (SchmidtMatrixData.parts z s))
def finalState (z : G) (s : Frac) := state (finalStore z s) (assemblyResidual (SchmidtMatrixData.parts z s))

/-- Fixed source on the original phase and root words. Every inverse,
copy, literal, multiplication, negation and assembly is physically run. -/
theorem source_exec (z : G) (s : Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z s) ⟨none,default,finalState z s⟩ (budget z s) := by
 let T0:=afterFront z s
 let T1:=transferred T0
 let T2:=inverted T1 (RedundantGridTable.encode (inv s))
 let T3:=copied T2 false
 let T4:=copied T3 true
 let T5:=Function.update T4 .literal7 (RedundantGridTable.encode (ofNat 7)).reverse
 let T6:=handed T5 0 (RedundantGridTable.encode (operand z 0)++RedundantGridTable.encode (inv s))
 let T7:=multiplied T6 0 (RedundantGridTable.encode (quotient z s 0))
 let T8:=handed T7 1 (RedundantGridTable.encode (operand z 1)++RedundantGridTable.encode (inv s))
 let T9:=multiplied T8 1 (RedundantGridTable.encode (quotient z s 1))
 let T10:=handed T9 2 (RedundantGridTable.encode (operand z 2)++RedundantGridTable.encode (inv s))
 let T11:=multiplied T10 2 (RedundantGridTable.encode (quotient z s 2))
 let T12:=negated T11 (RedundantGridTable.encode (neg (quotient z s 1)))
 let T13:=Function.update T12 (.part 1) (RedundantGridTable.encode (ofNat 0)).reverse
 let f:=SchmidtMatrixData.parts z s
 let T14:=assembled T13 (CandidateMatrixData.encodeParts f)
 have e0:=front_call z s
 have e1:=transfer_call T0 (RedundantGridTable.encode s) rfl rfl
 have e2:=inverse_call T1 s rfl rfl
 have e3:=copy_call false T2 (RedundantGridTable.encode (inv s)) rfl rfl
 have e4:=copy_call true T3 (RedundantGridTable.encode (inv s)) rfl rfl
 have e5:=literal7_call T4 rfl
 have e6:=hand_call 0 T5 (RedundantGridTable.encode (operand z 0)) (RedundantGridTable.encode (inv s)) rfl rfl rfl
 have e7:=multiply_call 0 T6 (operand z 0) (inv s) rfl rfl
 have e8:=hand_call 1 T7 (RedundantGridTable.encode (operand z 1)) (RedundantGridTable.encode (inv s)) rfl rfl rfl
 have e9:=multiply_call 1 T8 (operand z 1) (inv s) rfl rfl
 have e10:=hand_call 2 T9 (RedundantGridTable.encode (operand z 2)) (RedundantGridTable.encode (inv s)) rfl rfl rfl
 have e11:=multiply_call 2 T10 (operand z 2) (inv s) rfl rfl
 have e12:=neg_call T11 (quotient z s 1) rfl rfl
 have e13:=literal0_call T12 rfl
 have hp:∀ i,T13 (.part i)=(RedundantGridTable.encode (f i)).reverse:=by
  intro i;fin_cases i <;> rfl
 have e14:=assembly_call T13 f hp rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state T14 (assemblyResidual f)⟩
  ⟨none,default,state T14 (assemblyResidual f)⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12).trans e13).trans e14).trans ed
 dsimp only [f] at ee
 apply ee.mono
 simp only [budget,Fin.sum_univ_three,handBudget,productBudget]
 omega

theorem output_correct (z : G) (s : Frac) :
 finalState z s outputSlot=(SchmidtMatrixData.output z s).reverse := by
 simp only [finalState,state,finalStore,assembled,Function.update_self]
 rw [SchmidtMatrixData.output_eq_parts]

def sourceCoefficient : ℕ := 1000000000000000

theorem budget_cubic (z : G) (s : Frac) :
 budget z s ≤ sourceCoefficient*(1+(input z s).length)^3 := by
 let n:=(input z s).length
 let W:=8*n+12
 have hz:RedundantCayley.PairBound n z := (SchmidtMatrixData.input_bounds z s).1
 have hs:Bound n s := (SchmidtMatrixData.input_bounds z s).2
 have hsl:(RedundantGridTable.encode s).length ≤ n := (SchmidtMatrixData.input_lengths z s).2
 have hi:Bound n (inv s) := inv_bound hs
 have hil:(RedundantGridTable.encode (inv s)).length ≤ W := RedundantGridTable.encode_length hi
 have hzl:(GaussianCodec.encode z).length ≤ n := (SchmidtMatrixData.input_lengths z s).1
 have h0:(RedundantGridTable.encode z.1).length ≤ n:=by
  simp only [GaussianCodec.encode,List.length_append] at hzl;omega
 have h1:(RedundantGridTable.encode z.2).length ≤ n:=by
  simp only [GaussianCodec.encode,List.length_append] at hzl;omega
 have h7:(RedundantGridTable.encode (ofNat 7)).length=12:=by decide
 have hn:n ≤ W:=by unfold W;omega
 have hl (i : Fin 3) : (RedundantGridTable.encode (operand z i)).length ≤ W := by
  fin_cases i <;> simp [operand,h7] <;> omega
 have hcopy:=PaidWordCopy.budget_bound (RedundantGridTable.encode (inv s))
 have hcopy':PaidWordCopy.budget (RedundantGridTable.encode (inv s)) ≤ 100*(1+W)^2:=
  hcopy.trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hil 1) 2))
 have hh (i : Fin 3) : handBudget z s i ≤ 100*(1+W)^2 := by
  unfold handBudget
  exact PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths _ _
   (by simpa only [List.length_reverse] using hl i)
   (by simpa only [List.length_reverse] using hil)
 have hp (i : Fin 3) : productBudget z s i ≤ 5000000*(1+2*W)^3 := by
  unfold productBudget
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left _ 3
  simp only [List.length_append]
  have h:=hl i
  omega
 have hneg:=PaidFractionNegation.budget_bound (SchmidtMatrixData.real_bound z s)
 change PaidFractionNegation.budget (quotient z s 1) ≤ 10000*(8*(2*n+1)+13)^2 at hneg
 have hasm:=PaidCandidateMatrixAssembly.budget_bound (SchmidtMatrixData.parts_bound z s)
 change PaidCandidateMatrixAssembly.budget (SchmidtMatrixData.parts z s) ≤
  PaidCandidateMatrixAssembly.sizeBudget (2*n+4) at hasm
 have hs2: (1+(RedundantGridTable.encode s).length)^2 ≤ (1+n)^2 :=
  Nat.pow_le_pow_left (Nat.add_le_add_left hsl 1) 2
 have hh0:=hh 0
 have hh1:=hh 1
 have hh2:=hh 2
 have hp0:=hp 0
 have hp1:=hp 1
 have hp2:=hp 2
 have hprefix:GaussianPrefixInput.budget z (RedundantGridTable.encode s)=10000*(1+n)^2:=rfl
 have henvelope:budget z s ≤ 30020*(1+n)^2+500*(1+W)^2+
  15000000*(1+2*W)^3+10000*(8*(2*n+1)+13)^2+
  PaidCandidateMatrixAssembly.sizeBudget (2*n+4)+221 := by
  unfold budget
  rw [hprefix]
  simp only [Fin.sum_univ_three]
  omega
 unfold sourceCoefficient
 change budget z s ≤ 1000000000000000*(1+n)^3
 apply henvelope.trans
 dsimp only [W]
 unfold PaidCandidateMatrixAssembly.sizeBudget
 nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3)]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtMatrixAssembly
