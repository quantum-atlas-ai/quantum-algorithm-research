import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Preserve one actual reversed word and produce a second reversed copy.
The readonly copier really writes the forward word; a real transfer restores
the direction expected by arithmetic sources. Both passes are charged. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy

set_option backward.isDefEq.respectTransparency false in
inductive Slot where
  | source | temporary | forward | output
  deriving DecidableEq, Fintype
inductive Label where
  | copy (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | transfer (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.copy .emit⟩
abbrev Local := Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev sourceSlot : Slot := .source
abbrev outputSlot : Slot := .output
def copyCode : Fin 3 → Slot | 0 => .source | 1 => .temporary | _ => .forward
def transferCode : Fin 2 → Slot | 0 => .forward | _ => .output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.transfer 0)
      id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .done
      id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt
def state (source forward output : Bits) : Slot → Bits
  | .source => source | .forward => forward | .output => output | _ => []
def initial (word : Bits) : Config := ⟨some default, default, state word.reverse [] []⟩
def finalState (word : Bits) : Slot → Bits := state word.reverse [] word.reverse
def budget (word : Bits) : ℕ := 7 * word.length ^ 2 + 17 * word.length + 11

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Label) (ret : Label) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ Local)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret id (fun _ w => w) (P l))
    (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, default, a⟩ ⟨none, default, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), default, S⟩ ⟨some ret, default, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) P program hcode default ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, id_eq, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, id_eq, hi] using hC.trans_le hc

theorem source_exec (word : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial word) ⟨none, default, finalState word⟩ (budget word) := by
  have hcopy := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete word.reverse [] default
  have e0 := lift copyCode (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [copyCode])
    Label.copy (.transfer 0) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
    (state word.reverse [] []) (state word.reverse word [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple word.reverse [] []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple word.reverse [] word)
    .emit (word.length * (5 * word.length + 12) + 7)
    ⟨2 * word.length + 3, by simpa only [List.length_reverse,
      List.reverse_reverse, List.append_nil, show (default : Local) = none from rfl] using hcopy.1,
      by simpa using hcopy.2.le⟩
    (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact (hj 2 rfl).elim)
  have et : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, default, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair word []⟩
      ⟨none, default, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] word.reverse⟩ (word.length * (2 * word.length + 5) + 3) := by
    refine ⟨word.length + 1, ?_, ?_⟩
    · simpa only [List.append_nil, show (default : Local) = none from rfl] using
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] default
    · simpa using (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] default).le
  have e1 := lift transferCode (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode])
    Label.transfer .done Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    (state word.reverse word []) (finalState word)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair word []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] word.reverse) 0 _ et
    (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim)
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState word⟩
      ⟨none, default, finalState word⟩ 1 := ⟨1, rfl, le_rfl⟩
  have h := (e0.trans e1).trans e2
  convert h using 1
  · rfl
  · unfold budget
    ring

theorem budget_bound (word : Bits) : budget word ≤ 100 * (1 + word.length) ^ 2 := by
  unfold budget
  nlinarith only [Nat.zero_le (word.length ^ 2), Nat.zero_le word.length]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
