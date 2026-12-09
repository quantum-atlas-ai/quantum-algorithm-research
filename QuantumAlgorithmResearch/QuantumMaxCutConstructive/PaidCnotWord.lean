import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A real fixed-prefix producer for the original one-record word encoding.
The input is arbitrary bits: this machine does not validate wire indices. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCnotWord

set_option backward.isDefEq.respectTransparency false in
inductive Slot where | raw | temporary | output
 deriving DecidableEq,Fintype
inductive Label where | transfer (second : Bool) (l : Fin 1) | prefix | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.transfer false 0⟩
abbrev Local := Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def prefixWord : Bits := natBits 1 ++ natBits 7
def output (x : Bits) : Bits := prefixWord ++ x
def transferCode (second : Bool) : Fin 2 → Slot
 | 0 => if second then .temporary else .raw
 | _ => if second then .output else .temporary
def afterTransfer (second : Bool) : Label := if second then .done else .prefix
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .transfer second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode second) (Label.transfer second)
     (afterTransfer second) id (fun _ x=>x) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .prefix => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .temporary prefixWord.reverse (.goto (fun _ => .transfer true 0))
 | .done => .load (fun _ => default) .halt
def state (raw temporary out : Bits) : Slot → Bits
 | .raw => raw | .temporary => temporary | .output => out
def initial (x : Bits) : Config := TM2.init rawSlot x.reverse
def finalState (x : Bits) : Slot → Bits := Function.update (fun _=>[]) outputSlot (output x).reverse
def budget (x : Bits) : ℕ := 20*(1+x.length)^2 +
  (1+prefixWord.length*(2*x.length+prefixWord.length+2)) + 20*(1+(output x).length)^2 + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k,T (code k)=data k) (ho : ∀ j,(∀ k,code k≠j) → T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
  classical
  funext j
  by_cases hj : ∃ k,code k=j
  · obtain ⟨k,rfl⟩:=hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

theorem transferCode_inj (second : Bool) : Function.Injective (transferCode second) := by
  intro i j h; cases second <;> fin_cases i <;> fin_cases j <;> simp_all [transferCode]

/-- Real transfer, including every source pop and destination push. -/
theorem transfer_call (second : Bool) (S T : Slot → Bits) (word : Bits) (v : Local)
    (hs : S (transferCode second 0) = word) (he : S (transferCode second 1) = [])
    (hT : ∀ j,T j = Function.update (Function.update S (transferCode second 0) [])
      (transferCode second 1) word.reverse j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer second 0),v,S⟩
      ⟨some (afterTransfer second),none,T⟩ (20*(1+word.length)^2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] v
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] v
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  obtain ⟨hR,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (transferCode second) (Label.transfer second)
    (afterTransfer second) id (fun _ x=>x) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (transferCode second) S)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at (transferCode second) S data (transferCode_inj second) k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update (transferCode second) S data (transferCode_inj second) k bit)
    (fun _ _=>rfl) (fun _ _ _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _=>rfl)
    v (word.length+1) _ _ hr
  have hi : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (transferCode second) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair word []) = S := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same (transferCode second) S _ (transferCode_inj second)
    intro k; fin_cases k <;> simp [hs,he]
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (transferCode second) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] word.reverse) = T := by
    apply frame_eq (transferCode second) (transferCode_inj second) S T _
    · intro k; rw [hT]; cases second <;> fin_cases k <;> simp [transferCode]
    · intro j hj; rw [hT]; simp only [Function.update_of_ne (hj 1).symm,Function.update_of_ne (hj 0).symm]
  refine ⟨word.length+1,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
      Option.getD_none,id_eq,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,id_eq,hi,hc] using hC.trans_le (hc.le.trans (by nlinarith))

theorem source_exec (x : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x)
    ⟨none,default,finalState x⟩ (budget x) := by
  let A := state x.reverse [] []
  let B := state [] x []
  let C := state [] (output x) []
  let D := state [] [] (output x).reverse
  have e0 := transfer_call false A B x.reverse default rfl rfl
    (by intro j; cases j <;> simp [A,B,state,transferCode])
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .prefix,default,B⟩ ⟨some (.transfer true 0),default,C⟩
      (1+prefixWord.length*(2*x.length+prefixWord.length+2)) := by
    refine ⟨1,?_,?_⟩
    · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux,List.reverse_reverse]
      congr 2
      funext j
      cases j <;> simp [B,C,state,output]
    · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,B,state]
  have e2 := transfer_call true C D (output x) default rfl rfl
    (by intro j; cases j <;> simp [C,D,state,transferCode])
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,D⟩ ⟨none,default,D⟩ 1 := ⟨1,rfl,le_rfl⟩
  have hi : initial x = ⟨some (.transfer false 0),default,A⟩ := by
    unfold initial TM2.init
    congr 1
    funext j
    cases j <;> simp [A,state,rawSlot]
  have hf : D = finalState x := by
    funext j
    cases j <;> simp [D,state,finalState,outputSlot]
  have e := ((e0.trans e1).trans e2).trans e3
  rw [←hi,hf] at e
  simpa [budget,List.length_reverse] using e

theorem prefix_length : prefixWord.length = 10 := by decide

theorem budget_bound (x : Bits) : budget x ≤ 10000*(1+x.length)^2 := by
  have h := prefix_length
  simp only [budget,output,List.length_append,h]
  nlinarith [Nat.zero_le x.length]

/-- One fixed raw machine, charged for both time and space on arbitrary input. -/
theorem raw_machine :
    ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
      ∀ x : Bits, Runs M x (prefixWord ++ x)
        (coef*(1+x.length)^2) (coef*(1+x.length)^2) := by
  obtain ⟨states,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
  refine ⟨states,10122*C,M,Nat.mul_pos (by decide) hC,?_⟩
  intro x
  obtain ⟨ticks,hr,hc⟩ := source_exec x
  have hh := hM x (output x) ticks default hr
  have hb := budget_bound x
  have ho : 1+(output x).length ≤ 11*(1+x.length) := by
    simp only [output,List.length_append,prefix_length]
    omega
  have ho2 : (1+(output x).length)^2 ≤ 121*(1+x.length)^2 := by
    have h := Nat.pow_le_pow_left ho 2
    nlinarith only [h]
  have ht : (1+x.length)^2 + Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot x.reverse) +
      (1+(output x).length)^2 ≤ 10122*(1+x.length)^2 := by
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot x.reverse) ≤ budget x at hc
    nlinarith only [hc,hb,ho2]
  have ht' := Nat.mul_le_mul_left C ht
  have ht'' : C*((1+x.length)^2 + Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot x.reverse) +
      (1+(output x).length)^2) ≤ (10122*C)*(1+x.length)^2 := by
    nlinarith only [ht']
  exact runs_mono hh (by simpa [output] using ht'') (by simpa [output] using ht'')

/-- The same fixed machine handles the two canonical wire fields. No claim is
made here that the fields encode valid or distinct wires. -/
theorem raw_wire_fields :
    ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
      ∀ u v : ℕ, Runs M (natBits u ++ natBits v)
        (natBits 1 ++ natBits 7 ++ (natBits u ++ natBits v))
        (coef*(1+(natBits u ++ natBits v).length)^2)
        (coef*(1+(natBits u ++ natBits v).length)^2) := by
  obtain ⟨states,coef,M,hcoef,hM⟩ := raw_machine
  refine ⟨states,coef,M,hcoef,?_⟩
  intro u v
  simpa [prefixWord,List.append_assoc] using hM (natBits u ++ natBits v)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCnotWord
