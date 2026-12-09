import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidBinaryMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.FramedBinaryAddition
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-!
# Uniform raw multiplication with separately framed operands

The same fixed source parses both words, executes the paid multiplier and
clears all scratch. The raw output may retain high-order zeroes. This is not
the canonical natBits wrapper or a rational multiplication implementation.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedBinaryMultiplication

abbrev Slot := Option Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Slot
abbrev Local := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Local
inductive Label where | read (which : Bool) | multiply (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Label) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.read false⟩

def frame (input : Bits) (S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Slot → Bits) : Slot → Bits
  | none => input | some k => S k

theorem frame_at (input : Bits) (S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Slot → Bits) (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Slot) :
    frame input S (some k) = S k := rfl

theorem frame_update (input : Bits) (S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Slot → Bits)
    (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Slot) (bits : Bits) :
    frame input (Function.update S k bits) = Function.update (frame input S) (some k) bits := by
  funext j
  cases j <;> simp [frame, Function.update_apply]

def readCode : Fin 4 → Slot | 0 => none | 1 => some .left | 2 => some .right | _ => some .output
def readLabel : Fin 3 → Label | 0 => .read false | 1 => .read true | _ => .multiply .loop

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .read which => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode readLabel (.multiply .loop)
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.getAdd Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.putAdd
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.readWord (if which then 2 else 1) (if which then 1 else 0) (if which then 2 else 1))
  | .multiply l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt some Label.multiply .done id (fun _ v => v) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.program l)
  | .done => .load (fun _ => default) .halt

def parseState (which : Bool) (input dest other : Bits) : Slot → Bits :=
  frame input (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state (if which then other else dest) (if which then dest else other) [] [] [] [] [] [])

def nextLabel (which : Bool) : Label := if which then .multiply .loop else .read true

theorem parse_step (which bit : Bool) (rest dest other : Bits) (io : Symbol) :
    TM2.step program ⟨some (.read which), (default, io), parseState which (true :: bit :: rest) dest other⟩ =
      some ⟨some (.read which), (default, io), parseState which rest (bit :: dest) other⟩ := by
  cases which <;> simp [program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.readWord,
    TM2.step, TM2.stepAux, readCode, readLabel, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.getAdd,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.putAdd, parseState, frame, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state]
  all_goals
    funext j
    cases j with
    | none => rfl
    | some k => cases k <;> simp [frame, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state]

theorem parse_stop (which : Bool) (rest dest other : Bits) (io : Symbol) :
    TM2.step program ⟨some (.read which), (default, io), parseState which (false :: rest) dest other⟩ =
      some ⟨some (nextLabel which), (default, io), parseState which rest dest other⟩ := by
  cases which <;> simp [program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.readWord,
    TM2.step, TM2.stepAux, readCode, readLabel, nextLabel, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.getAdd,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.putAdd, parseState, frame, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state]
  all_goals
    funext j
    cases j with
    | none => rfl
    | some k => cases k <;> simp [frame, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state]

theorem parse_clock (which bit : Bool) (rest dest other : Bits) (io : Symbol) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1
      ⟨some (.read which), (default, io), parseState which (true :: bit :: rest) dest other⟩ =
      4 * rest.length + 2 * dest.length + 12 := by
  cases which <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.readWord, TM2.step, TM2.stepAux, readCode, readLabel,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.getAdd, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.putAdd,
    parseState, frame, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state] <;> omega

theorem parse_stop_clock (which : Bool) (rest dest other : Bits) (io : Symbol) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1
      ⟨some (.read which), (default, io), parseState which (false :: rest) dest other⟩ =
      2 * rest.length + 4 := by
  cases which <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.readWord, TM2.step, TM2.stepAux, readCode, readLabel,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.getAdd, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.putAdd,
    parseState, frame, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state] <;> omega

private theorem one (s t : TM2.Cfg (fun _ : Slot => Bool) Label Local) (cost : ℕ)
    (h : TM2.step program s = some t) (hc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 s = cost) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program s t cost := ⟨1, (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one program s).trans h, hc.le⟩

theorem parse_exec (which : Bool) (xs rest dest other : Bits) (io : Symbol) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read which), (default, io), parseState which (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame xs ++ rest) dest other⟩
      ⟨some (nextLabel which), (default, io), parseState which rest (xs.reverse ++ dest) other⟩
      (20 * (xs.length + 1) * (xs.length + rest.length + dest.length + 1)) := by
  induction xs generalizing dest with
  | nil =>
    apply (one _ _ _ (parse_stop which rest dest other io) (parse_stop_clock which rest dest other io)).mono
    simp only [List.length_nil]
    nlinarith
  | cons x xs ih =>
    have h := (one _ _ _ (parse_step which x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame xs ++ rest) dest other io)
      (parse_clock which x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame xs ++ rest) dest other io)).trans (ih (x :: dest))
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution.mono (by simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame, List.cons_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using h)
    simp only [List.length_append, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame_length, List.length_cons]
    nlinarith

theorem multiply_call (a b : Bits) : ∃ result,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.multiply .loop), default, frame [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state a b [] [] [] [] [] [])⟩
      ⟨some .done, default, frame [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state [] [] [] [] [] [] [] result.reverse)⟩
      (4000 * (a.length + b.length + 1) ^ 3) ∧
    binaryValue result = binaryValue a * binaryValue b ∧ result.length ≤ a.length + 2 * b.length := by
  obtain ⟨result, ticks, hr, hc, hv, hl⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.source_multiplier a b
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution some Label.multiply .done id (fun _ v => v)
    (frame []) (frame_at []) (frame_update []) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.program program (fun _ => rfl) default ticks _ _ hr
  refine ⟨result, ⟨ticks, ?_, ?_⟩, hv, hl⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some] using hnc.trans_le hc

private theorem total_budget (A B : ℕ) :
    20 * (A + 1) * (A + 2 * B + 2) + 20 * (B + 1) * (B + 1) +
      4000 * (A + B + 1) ^ 3 + 1 ≤ 10000 * (A + B + 1) ^ 3 := by
  let S := A + B + 1
  have ha : A + 1 ≤ S := by dsimp [S]; omega
  have hab : A + 2 * B + 2 ≤ 2 * S := by dsimp [S]; omega
  have hb : B + 1 ≤ S := by dsimp [S]; omega
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 ha) hab
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hb) hb
  have hp : 0 < S := by dsimp [S]; omega
  have h23 := Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
  have h3 : 0 < S ^ 3 := pow_pos hp 3
  change 20 * (A + 1) * (A + 2 * B + 2) + 20 * (B + 1) * (B + 1) +
    4000 * S ^ 3 + 1 ≤ 10000 * S ^ 3
  nlinarith only [h1, h2, h23, h3]

/-- Actual parsing and multiplication are composed before raw compilation. -/
theorem source_exec (a b : Bits) : ∃ result,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init (none : Slot) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).reverse)
      ⟨none, default, frame [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state [] [] [] [] [] [] [] result.reverse)⟩
      (10000 * (a.length + b.length + 1) ^ 3) ∧
    binaryValue result = binaryValue a * binaryValue b ∧ result.length ≤ a.length + 2 * b.length := by
  have e0 := parse_exec false a.reverse (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame b.reverse) [] [] none
  have e1 := parse_exec true b.reverse [] [] a none
  obtain ⟨result, e2, hv, hl⟩ := multiply_call a b
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default, frame [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state [] [] [] [] [] [] [] result.reverse)⟩
      ⟨none, default, frame [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state [] [] [] [] [] [] [] result.reverse)⟩ 1 :=
    ⟨1, rfl, le_rfl⟩
  have e01 := e0.trans (by simpa [nextLabel, parseState, List.reverse_reverse] using e1)
  have e02 := e01.trans e2
  have e03 := e02.trans e3
  refine ⟨result, ?_, hv, hl⟩
  have hi : (TM2.init (none : Slot) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).reverse :
      TM2.Cfg (fun _ : Slot => Bool) Label Local) =
      ⟨some (.read false), default, parseState false
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame a.reverse ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame b.reverse) [] []⟩ := by
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input, List.reverse_reverse]
    have he : Function.update (fun _ => []) (none : Slot)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame a.reverse ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame b.reverse) =
        parseState false (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame a.reverse ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame b.reverse) [] [] := by
      funext j
      cases j with
      | none => simp [parseState, frame]
      | some k => cases k <;> simp [parseState, frame, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state]
    change (⟨some (.read false), default, Function.update (fun _ => []) none _⟩ :
      TM2.Cfg (fun _ : Slot => Bool) Label Local) = _
    rw [he]
  rw [hi]
  apply e03.mono
  simpa only [List.length_reverse, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame_length, List.length_nil, Nat.add_zero, Nat.add_assoc]
    using total_budget a.length b.length

/-- One fixed raw machine, including actual parsing and output, precedes every
operand pair. Its same run computes the product with cubic time and space. -/
theorem raw_multiplier :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ a b : Bits,
      ∃ result : Bits,
        Runs M (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b) result
          (c * (a.length + b.length + 1) ^ 3) (c * (a.length + b.length + 1) ^ 3) ∧
        binaryValue result = binaryValue a * binaryValue b ∧
        result.length ≤ a.length + 2 * b.length := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (none : Slot) (some .output)
  refine ⟨q, 20000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro a b
  obtain ⟨result, ⟨ticks, hr, hc⟩, hv, hl⟩ := source_exec a b
  have he : frame [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state [] [] [] [] [] [] [] result.reverse) =
      Function.update (fun _ => []) (some Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.Slot.output) result.reverse := by
    funext j
    cases j with
    | none => rfl
    | some k => cases k <;> simp [frame, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state]
  rw [he] at hr
  have hm := hM (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b) result ticks default hr
  have hi : 1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).length ≤ 3 * (a.length + b.length + 1) := by
    rw [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input_length]
    omega
  have ho : 1 + result.length ≤ 3 * (a.length + b.length + 1) := by omega
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have h23 := Nat.pow_le_pow_right (show 0 < a.length + b.length + 1 by omega) (by decide : 2 ≤ 3)
  have hb : C * ((1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init none (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).reverse) +
      (1 + result.length) ^ 2) ≤ 20000 * C * (a.length + b.length + 1) ^ 3 := by
    have hh : (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).length) ^ 2 +
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init none (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).reverse) +
        (1 + result.length) ^ 2 ≤ 20000 * (a.length + b.length + 1) ^ 3 := by
      nlinarith only [hc, hi2, ho2, h23]
    exact (Nat.mul_le_mul_left C hh).trans_eq (by ring)
  exact ⟨result, runs_mono hm hb hb, hv, hl⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedBinaryMultiplication
