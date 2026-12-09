import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinScanData
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A fixed finite-control scanner consumes an actual isolated MSB-first fair
bit block and emits the original singleton counted bit. It does not isolate a
block from a shared tape; that is a separate paid caller obligation. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinScan
open SingletonCoinScanData

inductive Label where | start (l : Fin 1) | reset | scan deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := State × Symbol
abbrev Config := TM2.Cfg (fun _ : Fin 2=>Bool) Label Local
abbrev rawSlot : Fin 2 := 0
abbrev outputSlot : Fin 2 := 0
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def state (raw reader : Bits) : Fin 2→Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair raw reader

def program : Label→TM2.Stmt (fun _ : Fin 2=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.start .reset getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .reset=>.load (fun _=>(initial,none)) (.goto (fun _=>.scan))
 | .scan=>.pop 1 (fun v w=>(v.1,w))
    (.branch (fun v=>v.2.isSome)
      (.load (fun v=>(advance v.1 (v.2.getD false),none)) (.goto (fun _=>.scan)))
      (.push 0 (fun v=>decide (v.1.2=Order.less)) (.load (fun _=>default) .halt)))

def input (bits : Bits) := bits
def outputBits (bits : Bits) : Bits := [output bits]
def initialConfig (bits : Bits) : Config := TM2.init rawSlot (input bits).reverse
def finalState (bits : Bits) : Fin 2→Bits := Function.update (fun _=>[]) outputSlot (outputBits bits).reverse
def budget (bits : Bits) := 100*(1+bits.length)^2

private theorem initial_eq (bits : Bits) : initialConfig bits =
 ⟨some (.start 0),default,state bits.reverse []⟩ := by
 unfold initialConfig TM2.init
 congr 1
 funext k
 fin_cases k <;> simp [state,rawSlot,input,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair]

private theorem start_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initialConfig bits) ⟨some .reset,default,state [] bits⟩ (20*(1+bits.length)^2) := by
 rw [initial_eq]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] none
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] none
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (id : Fin 2→Fin 2) Label.start .reset getIO putIO id
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _ _=>rfl) (fun _ _ _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _=>rfl) (default : Local) (bits.length+1) _ _ hr
 have hdefault : ((default : Local).1, (none : Symbol)) = (default : Local) := rfl
 refine ⟨bits.length+1,?_,?_⟩
 · simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,getIO,putIO,state,hdefault] using hR
 · have hfee: bits.length*(2*bits.length+5)+3 ≤ 20*(1+bits.length)^2 := by nlinarith [Nat.zero_le bits.length]
   simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,getIO,putIO,state,hdefault] using hC.trans_le (hc.le.trans hfee)

private theorem reset_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset,default,state [] bits⟩
  ⟨some .scan,(initial,none),state [] bits⟩ 1 := by
 refine ⟨1,?_,?_⟩
 · rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

private theorem scan_step (s : State) (bit : Bool) (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .scan,(s,none),state [] (bit::bits)⟩
  ⟨some .scan,(advance s bit,none),state [] bits⟩ (10*(1+(bit::bits).length)) := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,TM2.stepAux,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair]
   omega

private theorem scan_done (s : State) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .scan,(s,none),state [] []⟩
  ⟨none,default,state [decide (s.2=Order.less)] []⟩ 10 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,TM2.stepAux,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair]

private theorem scan_exec (bits : Bits) (s : State) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .scan,(s,none),state [] bits⟩
  ⟨none,default,state [decide ((bits.foldl advance s).2=Order.less)] []⟩
  (20*(1+bits.length)^2) := by
 induction bits generalizing s with
 | nil=>
  have h:=scan_done s
  exact h.mono (by simp)
 | cons bit bits ih=>
  have e:=(scan_step s bit bits).trans (ih (advance s bit))
  apply e.mono
  simp only [List.length_cons]
  nlinarith [Nat.zero_le bits.length]

/-- The actual input block is scanned once, and the only final stack is the
original counted-bit value. -/
theorem source_exec (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initialConfig bits) ⟨none,default,finalState bits⟩ (budget bits) := by
 have e:=(start_call bits).trans (reset_call bits) |>.trans (scan_exec bits initial)
 have hf:state [output bits] []=finalState bits:=by
  funext k
  fin_cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,finalState,outputSlot,outputBits]
 simp only [output,scan] at hf
 have hcfg : (⟨none,default,state [decide ((bits.foldl advance initial).2=Order.less)] []⟩ : Config) =
   ⟨none,default,finalState bits⟩ := by congr 1
 rw [hcfg] at e
 apply e.mono
 unfold budget
 have hp:1≤(1+bits.length)^2:=Nat.one_le_pow 2 _ (by omega)
 omega

theorem raw_scan :
 ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
 ∀ bits : Bits, Runs M bits [output bits]
  (coef*(1+bits.length)^2) (coef*(1+bits.length)^2) := by
 obtain ⟨q,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨q,105*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro bits
 obtain ⟨ticks,hr,hcost⟩:=source_exec bits
 have hh:=hM bits [output bits] ticks default hr
 have hfee:(1+bits.length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initialConfig bits)+
  (1+[output bits].length)^2 ≤ 105*(1+bits.length)^2:=by
  unfold budget at hcost
  have hp:1≤(1+bits.length)^2:=Nat.one_le_pow 2 _ (by omega)
  simp only [List.length_singleton]
  omega
 have hm:=Nat.mul_le_mul_left C hfee
 have hc:C*(105*(1+bits.length)^2)=105*C*(1+bits.length)^2:=by ring
 exact runs_mono hh (hm.trans_eq hc) (hm.trans_eq hc)

/-- The same actual machine on the original isolated fair-bit block. The
block length is not supplied separately, and no integer index is an input. -/
theorem raw_counted :
 ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
 ∀ (a : ℕ) (bits : Reg a), Runs M (List.ofFn bits)
  [(FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1]
  (coef*(1+a)^2) (coef*(1+a)^2) := by
 obtain ⟨q,coef,M,hcoef,hM⟩:=raw_scan
 refine ⟨q,coef,M,hcoef,?_⟩
 intro a bits
 have h:=hM (List.ofFn bits)
 rw [SingletonCoinScanData.output_eq_counted a bits] at h
 simpa only [List.length_ofFn] using h
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinScan
