import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual projection of the runtime counter from the six original state
fields. The fraction and power are physically drained after parsing. The
counter stays on its original parsed bank, without another copy or emission. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilCount
abbrev Slot := PaidDyadicSqrtInput.Slot
inductive Label where | front (l : PaidDyadicSqrtInput.Label) | drain (b : Bool) (l : Fin 1) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidDyadicSqrtInput.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := PaidDyadicSqrtInput.rawSlot
abbrev outputSlot : Slot := PaidDyadicSqrtInput.lowerSlot
abbrev input := PaidDyadicSqrtInput.input

def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidDyadicSqrtInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def drainSlot (b : Bool) : Slot := if b then PaidDyadicSqrtInput.denominatorSlot else PaidDyadicSqrtInput.qSlot
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.front (.drain false 0) getFront putFront (PaidDyadicSqrtInput.program l)
 | .drain b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>drainSlot b) (Label.drain b) (if b then .done else .drain true 0)
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done=>.load (fun _=>default) .halt

def initial (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) : Config := TM2.init rawSlot (input q k p).reverse
def finalState (k : ℕ) : Slot→Bits := Function.update (fun _=>[]) outputSlot (natBits k).reverse
def drainFee (word : Bits) := word.length^2+3*word.length+3
def budget (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) := 11000*(1+(input q k p).length)^2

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

private theorem front_call (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q k p)
 ⟨some (.drain false 0),default,PaidDyadicSqrtInput.finalState q k p⟩ (PaidDyadicSqrtInput.budget q k p) := by
 refine lift id (fun _ _ h=>h) Label.front (.drain false 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidDyadicSqrtInput.program (fun _=>rfl)
  _ _ _ _ default _ (PaidDyadicSqrtInput.source_exec q k p) (fun _=>rfl) (fun _=>rfl) ?_
 intro i hi;exact (hi i rfl).elim

private theorem drain_call (T : Slot→Bits) (b : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain b 0),default,T⟩
 ⟨some (if b then .done else .drain true 0),default,Function.update T (drainSlot b) []⟩ (drainFee (T (drainSlot b))) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (T (drainSlot b)) none
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (T (drainSlot b)) none
 refine lift (fun _ : Fin 1=>drainSlot b) (fun _ _ _=>Subsingleton.elim _ _) (Label.drain b) _ getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
  _ _ _ _ 0 _ ⟨(T (drainSlot b)).length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro i;fin_cases i;rfl
 · intro i;fin_cases i;simp
 · intro i hi
   have he:i≠drainSlot b:=by intro he;apply hi 0;exact he.symm
   exact Function.update_of_ne he _ T

theorem source_exec (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q k p) ⟨none,default,finalState k⟩ (budget q k p) := by
 let T0:=PaidDyadicSqrtInput.finalState q k p
 let T1:=Function.update T0 (drainSlot false) []
 let T2:=Function.update T1 (drainSlot true) []
 have e0:=front_call q k p
 have e1:=drain_call T0 false
 have e2:=drain_call T1 true
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,T2⟩ ⟨none,default,T2⟩ 1:=⟨1,rfl,le_rfl⟩
 have he:T2=finalState k:=by
  rw [show T2=Function.update (Function.update (PaidDyadicSqrtInput.finalState q k p)
   PaidDyadicSqrtInput.qSlot []) PaidDyadicSqrtInput.denominatorSlot [] from rfl]
  rw [PaidDyadicSqrtInput.finalState_eq_updates]
  funext i
  by_cases hq:i=PaidDyadicSqrtInput.qSlot
  · subst i;simp [finalState,outputSlot]
  by_cases hp:i=PaidDyadicSqrtInput.denominatorSlot
  · subst i;simp [finalState,outputSlot]
  simp [finalState,outputSlot,Function.update_apply,hq,hp]
 have ee:=((e0.trans e1).trans e2).trans ed
 rw [he] at ee
 apply ee.mono
 have hq:(RedundantGridTable.encode q).length≤(input q k p).length:=by
  simp only [input,PaidDyadicSqrtInput.input,List.length_append];omega
 have hp:(natBits p).length≤(input q k p).length:=by
  simp only [input,PaidDyadicSqrtInput.input,List.length_append];omega
 have hd (word : Bits) (h:word.length≤(input q k p).length) :
  drainFee word≤5*(1+(input q k p).length)^2:=by
  have hs:=Nat.pow_le_pow_left h 2
  unfold drainFee;nlinarith only [h,hs,Nat.zero_le ((input q k p).length),Nat.zero_le ((input q k p).length^2)]
 have hdq:=hd (RedundantGridTable.encode q) hq
 have hdp:=hd (natBits p) hp
 have h0:drainFee (T0 (drainSlot false))=drainFee (RedundantGridTable.encode q):=by
  change drainFee (RedundantGridTable.encode q).reverse=_;simp only [drainFee,List.length_reverse]
 have h1:drainFee (T1 (drainSlot true))=drainFee (natBits p):=by
  change drainFee (natBits p).reverse=_;simp only [drainFee,List.length_reverse]
 rw [h0,h1]
 change 10000*(1+(input q k p).length)^2+drainFee (RedundantGridTable.encode q)+drainFee (natBits p)+1≤11000*(1+(input q k p).length)^2
 have hpos:1≤(1+(input q k p).length)^2:=Nat.one_le_pow _ _ (by omega)
 omega

theorem output_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) : (natBits k).length≤(input q k p).length:=by
 simp only [input,PaidDyadicSqrtInput.input,List.length_append];omega

theorem budget_bound (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 budget q k p≤11000*(1+(input q k p).length)^2:=le_rfl

theorem raw_count :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ),Runs M (input q k p) (natBits k)
  (coef*(1+(input q k p).length)^2) (coef*(1+(input q k p).length)^2) := by
 obtain ⟨states,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨states,11002*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro q k p
 obtain ⟨ticks,hr,hclock⟩:=source_exec q k p
 have h:=hM (input q k p) (natBits k) ticks default hr
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length q k p) 1) 2
 have hf:C*((1+(input q k p).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
  (TM2.init rawSlot (input q k p).reverse)+(1+(natBits k).length)^2)≤
  (11002*C)*(1+(input q k p).length)^2:=by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input q k p).reverse)≤11000*(1+(input q k p).length)^2 at hclock
  have hh:(1+(input q k p).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
   (TM2.init rawSlot (input q k p).reverse)+(1+(natBits k).length)^2≤11002*(1+(input q k p).length)^2:=by omega
  exact (Nat.mul_le_mul_left C hh).trans_eq (by ring)
 exact runs_mono h hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilCount
