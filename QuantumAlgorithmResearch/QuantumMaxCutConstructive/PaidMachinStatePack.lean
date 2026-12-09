import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinTerm
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Real packing of the three physical Machin state banks. The supplied sign
is consumed unchanged. FrameCopy counts the actual term-input bits and emits
their length header; no header is supplied by the caller.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStatePack

inductive Slot where
  | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot) | sign | accumulator | copyTemp | output
  deriving DecidableEq, Fintype
inductive Label where
  | start | copy (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | frame (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Label)
  | transfer (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol
def countersSlot : Slot := .frame .source
def signSlot : Slot := .sign
def accumulatorSlot : Slot := .accumulator
def outputSlot : Slot := .output
def counterBits (power odd : ℕ) : Bits := natBits power ++ natBits odd
def packed (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  framed (PaidMachinTerm.input power odd negative) ++ RedundantGridTable.encode acc
def state (counters sign acc buffer output : Bits) : Slot → Bits
  | .frame .source => counters | .frame .output => buffer | .frame _ => []
  | .sign => sign | .accumulator => acc | .copyTemp => [] | .output => output
def initial (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state (counterBits power odd).reverse [negative] (RedundantGridTable.encode acc).reverse [] []
def finalState (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state (PaidMachinTerm.input power odd negative).reverse [] (RedundantGridTable.encode acc).reverse []
    (packed power odd negative acc).reverse
theorem output (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState power odd negative acc outputSlot =
      (framed (PaidMachinTerm.input power odd negative) ++ RedundantGridTable.encode acc).reverse := by
  unfold finalState outputSlot
  dsimp only [state]
  rfl
def copyCode : Fin 3 → Slot | 0 => .accumulator | 1 => .copyTemp | _ => .frame .output
def transferCode : Fin 2 → Slot | 0 => .frame .output | _ => .output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start => .pop signSlot (fun _ bit => bit)
      (.push countersSlot (fun bit => bit.getD false)
        (.load (fun _ => none) (.goto (fun _ => .copy .emit))))
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.frame (.copy false .emit))
      id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .frame l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.frame Label.frame (.transfer 0)
      id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .done
      id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => none) .halt

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret id (fun _ w => w) (P l))
    (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (v last : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, v, s⟩ ⟨none, last, t⟩ B)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret id (fun _ w => w)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) P program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, id_eq, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, id_eq, hi] using hnc.trans_le hc

private theorem copyCode_injective : Function.Injective copyCode := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [copyCode]
private theorem transferCode_injective : Function.Injective transferCode := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [transferCode]

theorem start_call (counters acc : Bits) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .start, none, state counters.reverse [negative] acc.reverse [] []⟩
      ⟨some (.copy .emit), none, state (negative :: counters.reverse) [] acc.reverse [] []⟩
      (2 * counters.length + 7) := by
  refine ⟨1, ?_, ?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, signSlot, countersSlot,
      state, List.head?_cons, List.tail_cons, Option.getD_some]
    congr 2
    funext k
    cases k with
    | frame k => cases k <;> simp [state]
    | sign => simp [state]
    | accumulator => simp [state]
    | copyTemp => simp [state]
    | output => simp [state]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, state, signSlot, countersSlot]
    omega

theorem copy_call (counters acc : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy .emit), none, state counters [] acc.reverse [] []⟩
      ⟨some (.frame (.copy false .emit)), none, state counters [] acc.reverse acc []⟩
      (25 * (1 + acc.length) ^ 2) := by
  have hr := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete acc.reverse [] none).1
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound acc.reverse [] none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.length_nil,
    Nat.add_zero] at hr hc
  refine lift copyCode copyCode_injective Label.copy (.frame (.copy false .emit))
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl) _ _ _ _ _ _ _ _
    ⟨2 * acc.length + 3, hr, hc⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | frame k => cases k <;> first | rfl | exact (hj 2 rfl).elim
    | sign => rfl
    | accumulator => exact (hj 0 rfl).elim
    | copyTemp => exact (hj 1 rfl).elim
    | output => rfl

theorem frame_call (term acc : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.frame (.copy false .emit)), none, state term.reverse [] acc.reverse acc []⟩
      ⟨some (.transfer 0), none, state term.reverse [] acc.reverse (framed term ++ acc) []⟩
      (10000 * (1 + term.length + acc.length) ^ 3) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.complete term acc none
  refine lift Slot.frame (fun _ _ h => Slot.frame.inj h) Label.frame (.transfer 0)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program (fun _ => rfl) _ _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro j hj
    cases j with
    | frame k => exact (hj k rfl).elim
    | sign => rfl
    | accumulator => rfl
    | copyTemp => rfl
    | output => rfl

theorem transfer_call (counters acc buffer : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0), none, state counters [] acc buffer []⟩
      ⟨some .done, none, state counters [] acc [] buffer.reverse⟩
      (20 * (1 + buffer.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run buffer [] none
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock buffer [] none
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift transferCode transferCode_injective Label.transfer .done
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) _ _ _ _ _ _ _ _
    ⟨buffer.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | frame k => cases k <;> first | rfl | exact (hj 0 rfl).elim
    | sign => rfl
    | accumulator => rfl
    | copyTemp => rfl
    | output => exact (hj 1 rfl).elim

def budget (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  2 * (counterBits power odd).length + 7 +
    25 * (1 + (RedundantGridTable.encode acc).length) ^ 2 +
    10000 * (1 + (PaidMachinTerm.input power odd negative).length +
      (RedundantGridTable.encode acc).length) ^ 3 +
    20 * (1 + (packed power odd negative acc).length) ^ 2 + 1

theorem source_exec (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .start, default, initial power odd negative acc⟩
      ⟨none, default, finalState power odd negative acc⟩ (budget power odd negative acc) := by
  have e0 := start_call (counterBits power odd) (RedundantGridTable.encode acc) negative
  have he : negative :: (counterBits power odd).reverse =
      (PaidMachinTerm.input power odd negative).reverse := by
    simp [PaidMachinTerm.input, counterBits, List.reverse_append]
  rw [he] at e0
  have e1 := copy_call (PaidMachinTerm.input power odd negative).reverse (RedundantGridTable.encode acc)
  have e2 := frame_call (PaidMachinTerm.input power odd negative) (RedundantGridTable.encode acc)
  have e3 := transfer_call (PaidMachinTerm.input power odd negative).reverse
    (RedundantGridTable.encode acc).reverse (packed power odd negative acc)
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, none, finalState power odd negative acc⟩
      ⟨none, none, finalState power odd negative acc⟩ 1 := ⟨1, rfl, le_rfl⟩
  exact (((e0.trans e1).trans e2).trans e3).trans e4

def dataLength (power odd : ℕ) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  (counterBits power odd).length + 1 + (RedundantGridTable.encode acc).length

theorem packed_length_bound (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (packed power odd negative acc).length ≤ 3 * dataLength power odd acc + 1 := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (PaidMachinTerm.input power odd negative).length
  simp only [packed, framed, List.length_append, natBits_length,
    PaidMachinTerm.input, List.length_singleton]
  simp only [PaidMachinTerm.input, List.length_append, List.length_singleton, natBits_length] at h
  unfold dataLength counterBits
  simp only [List.length_append, natBits_length]
  omega

def budgetCoefficient : ℕ := 11000
theorem budget_bound (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    budget power odd negative acc ≤ budgetCoefficient * (1 + dataLength power odd acc) ^ 3 := by
  unfold budgetCoefficient
  let N := dataLength power odd acc
  have hn : 1 ≤ 1 + N := by omega
  have h13 : 1 ≤ (1 + N) ^ 3 := Nat.one_le_pow 3 _ hn
  have h23 : (1 + N) ^ 2 ≤ (1 + N) ^ 3 := Nat.pow_le_pow_right hn (by decide)
  have hc : (counterBits power odd).length ≤ N := by dsimp [N, dataLength]; omega
  have ha : (RedundantGridTable.encode acc).length ≤ N := by dsimp [N, dataLength]; omega
  have ht : (PaidMachinTerm.input power odd negative).length +
      (RedundantGridTable.encode acc).length = N := by
    simp only [PaidMachinTerm.input, N, dataLength, counterBits, List.length_append,
      List.length_singleton]
  have hp : 1 + (packed power odd negative acc).length ≤ 3 * (1 + N) := by
    have h := packed_length_bound power odd negative acc
    change (packed power odd negative acc).length ≤ 3 * N + 1 at h
    omega
  have ha2 := Nat.pow_le_pow_left (Nat.add_le_add_left ha 1) 2
  have hp2 := Nat.pow_le_pow_left hp 2
  have hlinear : 1 + N ≤ (1 + N) ^ 3 := Nat.le_pow (by decide)
  unfold budget
  rw [Nat.add_assoc 1 _ _, ht]
  nlinarith only [hc, ha2, hp2, h13, h23, hlinear]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStatePack
