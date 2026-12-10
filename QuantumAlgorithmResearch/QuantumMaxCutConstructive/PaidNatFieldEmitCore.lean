import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNatFieldEmitCore
set_option backward.isDefEq.respectTransparency false in
inductive Slot where | arg | temp | output deriving DecidableEq,Fintype
inductive Label where
  | emit (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | drain (l : Fin 1)
  | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.emit .count⟩
abbrev Local := Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
def state (arg temp output : Bits) : Slot → Bits | .arg=>arg | .temp=>temp | .output=>output
def code : Fin 3 → Slot | 0=>.arg | 1=>.temp | _=>.output
def getIO (v : Local) : Symbol := v
def putIO (_v : Local) (x : Symbol) : Local := x
def program : Label → TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .emit l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code Label.emit (.drain 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .arg) Label.drain Label.done
     getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done=>.halt
private theorem code_inj : Function.Injective code := by intro x y h; fin_cases x <;> fin_cases y <;> simp_all [code]
private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k,T (code k)=data k) (ho : ∀ j,(∀ k,code k≠j)→T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
  classical
  funext j
  by_cases h : ∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift (v : Local) (S T : Slot → Bits) (s t : Fin 3 → Bits) (last : Local)
    (budget : ℕ) (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program ⟨some .count,v,s⟩ ⟨none,last,t⟩ budget)
    (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
    (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit .count),v,S⟩ ⟨some (.drain 0),last,T⟩ budget := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hn,hnc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code Label.emit (.drain 0) getIO putIO
   (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun d k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S d code_inj k)
   (fun d k b=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S d code_inj k b) (fun _ _=>rfl) (fun _ _ _=>rfl)
   Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program program (fun _=>rfl) v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s code_inj hS
 have hf:=frame_eq code code_inj S T t hT ho
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hi,hf,getIO,putIO] using hn
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hi,getIO,putIO] using hnc.trans_le hc

private theorem drain_call (bits : Bits) (output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain 0),v,state bits [] output⟩
      ⟨some .done,putIO v none,state [] [] output⟩
      (bits.length ^ 2 + 3 * bits.length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run bits (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock bits (getIO v)
  let code' : Fin 1 → Slot := fun _ => .arg
  have hi : Function.Injective code' := by
    intro x y h
    fin_cases x; fin_cases y; rfl
  have hS : ∀ k, (state bits [] output) (code' k) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits k := by
    intro k
    fin_cases k
    simp [code', state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  have hT : ∀ k, (state [] [] output) (code' k) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack [] k := by
    intro k
    fin_cases k
    simp [code', state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code' Label.drain .done getIO putIO
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code' (state bits [] output))
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code' (state bits [] output) data hi k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code' (state bits [] output) data hi k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl) v (bits.length + 1) _ _ hr
  have hframe := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code' (state bits [] output)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits) hi hS
  have hout := frame_eq code' hi (state bits [] output) (state [] [] output)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []) hT
    (by
      intro j hj
      cases j with
      | arg => exact (hj 0 rfl).elim
      | temp => rfl
      | output => rfl)
  refine ⟨bits.length + 1, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hframe, hout, getIO, putIO] using hn
  · have hclock :
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (bits.length + 1)
          ⟨some (.drain 0), v, state bits [] output⟩ =
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (bits.length + 1)
          ⟨some 0, getIO v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits⟩ := by
      simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,
        Option.map_some, Option.getD_some, hframe, getIO, putIO] using hnc
    rw [hclock]
    exact hc.le

theorem source_exec (n : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.emit .count),default,state n.bits [] []⟩
      ⟨none,none,state [] [] (natBits n).reverse⟩
      (100*(1+n.bits.length)^2 + n.bits.length^2 + 3*n.bits.length + 4) := by
 have hr := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete n [] default).1
 have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.clock_bound n [] default
 simp only [List.append_nil] at hr
 have e:=lift default (state n.bits [] []) (state n.bits [] (natBits n).reverse)
   (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple n.bits [] []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple n.bits [] (natBits n).reverse) none (100*(1+n.bits.length)^2)
   ⟨4*n.bits.length+5,hr,hc⟩ (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)
   (by intro j hj; cases j <;> first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | exact (hj 2 rfl).elim)
 have ed := drain_call n.bits (natBits n).reverse none
 have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some .done, none, state [] [] (natBits n).reverse⟩
    ⟨none, none, state [] [] (natBits n).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee := (e.trans ed).trans ef
 simpa [state] using ee.mono (by omega)

theorem source_exec_append (n : ℕ) (output : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.emit .count), default,
        state n.bits [] output⟩
      ⟨none, none, state [] [] ((natBits n).reverse ++ output)⟩
      (100 * (1 + n.bits.length + output.length) ^ 2 +
        n.bits.length ^ 2 + 3 * n.bits.length + 4) := by
  have hr := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete n output default).1
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.clock_bound n output default
  have e := lift default (state n.bits [] output)
    (state n.bits [] ((natBits n).reverse ++ output))
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple n.bits [] output)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple n.bits [] ((natBits n).reverse ++ output)) none
    (100 * (1 + n.bits.length + output.length) ^ 2)
    ⟨4 * n.bits.length + 5, hr, hc⟩
    (by intro k; fin_cases k <;> rfl)
    (by intro k; fin_cases k <;> rfl)
    (by intro j hj; cases j <;>
      first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim |
        exact (hj 2 rfl).elim)
  have ed := drain_call n.bits ((natBits n).reverse ++ output) none
  have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, none, state [] [] ((natBits n).reverse ++ output)⟩
      ⟨none, none, state [] [] ((natBits n).reverse ++ output)⟩ 1 :=
    ⟨1, rfl, le_rfl⟩
  have ee := (e.trans ed).trans ef
  simpa [state] using ee.mono (by omega)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNatFieldEmitCore
