import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual second-fraction projection from both original fraction codecs.
The old eight-field parser really reads and emits both fractions, then the
first fraction is physically drained. The original parsed second bank is
returned directly, with all other stacks empty and finite control reset. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSecond
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Slot := PaidGaussianInput.Slot
inductive Label where | front (l : PaidGaussianInput.Label) | drain (l : Fin 1) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidGaussianInput.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := PaidGaussianInput.rawSlot
abbrev outputSlot : Slot := PaidGaussianInput.imagSlot

def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidGaussianInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.front (.drain 0) getFront putFront (PaidGaussianInput.program l)
 | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>PaidGaussianInput.realSlot) Label.drain .done
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done=>.load (fun _=>default) .halt

def input (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := RedundantGridTable.encode a++RedundantGridTable.encode b
def initial (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config := TM2.init rawSlot (input a b).reverse
def finalState (b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot→Bits := Function.update (fun _=>[]) outputSlot (RedundantGridTable.encode b).reverse
def drainFee (word : Bits) := word.length^2+3*word.length+3
def budget (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := 11000*(1+(input a b).length)^2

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

private theorem front_call (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b)
 ⟨some (.drain 0),default,PaidGaussianInput.finalState (a,b)⟩ (PaidGaussianInput.budget (a,b)) := by
 refine lift id (fun _ _ h=>h) Label.front (.drain 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (PaidGaussianInput.source_exec (a,b)) (fun _=>rfl) (fun _=>rfl) ?_
 intro k hk;exact (hk k rfl).elim

private theorem drain_call (T : Slot→Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0),default,T⟩
 ⟨some .done,default,Function.update T PaidGaussianInput.realSlot []⟩ (drainFee (T PaidGaussianInput.realSlot)) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (T PaidGaussianInput.realSlot) none
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (T PaidGaussianInput.realSlot) none
 refine lift (fun _ : Fin 1=>PaidGaussianInput.realSlot) (fun _ _ _=>Subsingleton.elim _ _) Label.drain .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
  _ _ _ _ 0 _ ⟨(T PaidGaussianInput.realSlot).length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro i;fin_cases i;rfl
 · intro i;fin_cases i;simp
 · intro k hk
   have he:k≠PaidGaussianInput.realSlot:=by intro he;apply hk 0;exact he.symm
   exact Function.update_of_ne he _ T

/-- Both original stored codecs are the sole input. All parsing and deletion
are part of this execution; no bank, fraction slice or run is supplied. -/
theorem source_exec (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b) ⟨none,default,finalState b⟩ (budget a b) := by
 let T:=PaidGaussianInput.finalState (a,b)
 let U:=Function.update T PaidGaussianInput.realSlot []
 have e0:=front_call a b
 have e1:=drain_call T
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,U⟩ ⟨none,default,U⟩ 1:=⟨1,rfl,le_rfl⟩
 have he:U=finalState b:=by
  change Function.update (PaidGaussianInput.finalState (a,b)) PaidGaussianInput.realSlot []=_
  rw [PaidGaussianInput.finalState_eq_updates]
  funext k;cases k <;> simp [finalState,outputSlot,PaidGaussianInput.realSlot,PaidGaussianInput.imagSlot]
 have ee:=(e0.trans e1).trans ed
 rw [he] at ee
 apply ee.mono
 have ha:(RedundantGridTable.encode a).length≤(input a b).length:=by
  simp only [input,List.length_append];omega
 have hs:=Nat.pow_le_pow_left ha 2
 have hd:drainFee (RedundantGridTable.encode a)≤5*(1+(input a b).length)^2:=by
  unfold drainFee;nlinarith only [ha,hs,Nat.zero_le ((input a b).length),Nat.zero_le ((input a b).length^2)]
 have hd0:drainFee (T PaidGaussianInput.realSlot)=drainFee (RedundantGridTable.encode a):=by
  change drainFee (RedundantGridTable.encode a).reverse=_
  simp only [drainFee,List.length_reverse]
 rw [hd0]
 change 10000*(1+(input a b).length)^2+drainFee (RedundantGridTable.encode a)+1≤11000*(1+(input a b).length)^2
 have hp:1≤(1+(input a b).length)^2:=Nat.one_le_pow _ _ (by omega)
 omega

theorem budget_bound (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : budget a b≤11000*(1+(input a b).length)^2:=le_rfl
theorem output_length (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (RedundantGridTable.encode b).length≤(input a b).length:=by
 simp only [input,List.length_append];omega

theorem output_only (b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState b outputSlot=(RedundantGridTable.encode b).reverse := by simp [finalState]
theorem outside (b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : Slot) (h:k≠outputSlot) : finalState b k=[] := by simp [finalState,h]

/-- A single fixed machine before both arbitrary fractions, including redundant
zero numerators and negative denominators. It returns the exact second codec. -/
theorem raw_second :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (RedundantGridTable.encode a++RedundantGridTable.encode b) (RedundantGridTable.encode b)
  (coef*(1+(RedundantGridTable.encode a++RedundantGridTable.encode b).length)^2)
  (coef*(1+(RedundantGridTable.encode a++RedundantGridTable.encode b).length)^2) := by
 obtain ⟨states,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨states,11002*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro a b
 obtain ⟨ticks,hr,hclock⟩:=source_exec a b
 have h:=hM (input a b) (RedundantGridTable.encode b) ticks default hr
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length a b) 1) 2
 have hf:C*((1+(input a b).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
  (TM2.init rawSlot (input a b).reverse)+(1+(RedundantGridTable.encode b).length)^2)≤
  (11002*C)*(1+(input a b).length)^2:=by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input a b).reverse)≤11000*(1+(input a b).length)^2 at hclock
  have hh:(1+(input a b).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
   (TM2.init rawSlot (input a b).reverse)+(1+(RedundantGridTable.encode b).length)^2≤11002*(1+(input a b).length)^2:=by omega
  exact (Nat.mul_le_mul_left C hh).trans_eq (by ring)
 exact runs_mono h hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSecond
