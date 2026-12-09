module

public import Mathlib.Data.List.Basic

/-!

# A bit-stack machine with charged transitions

The input is on a read-only-to-the-program stream (it can only be consumed).
Each transition reads, moves, or emits at most one bit. Work stacks and the
output stream start empty. A finite instruction table is fixed across inputs.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace SumQLSSat.BitStack

/-- Instructions of a finite-control, fixed-work-stack bit machine. -/
inductive Instruction (r : Nat) where
  | read (eof onFalse onTrue : Nat)
  | pop (stack : Fin r) (empty onFalse onTrue : Nat)
  | push (stack : Fin r) (bit : Bool) (next : Nat)
  | emit (bit : Bool) (next : Nat)
  | halt
  deriving Inhabited

/-- A program consists of a fixed number of stacks and a finite instruction table. -/
structure Machine where
  stacks : Nat
  code : Array (Instruction stacks)

/-- Live machine storage, with output kept in reverse order. -/
structure Configuration (r : Nat) where
  pc : Nat
  input : List Bool
  work : Fin r → List Bool
  outputRev : List Bool

/-- Starting configurations contain the input and no manufactured output or work data. -/
def initial (M : Machine) (input : List Bool) : Configuration M.stacks :=
  ⟨0, input, fun _ => [], []⟩

/-- Execute a single instruction. A missing instruction traps, and only halt returns a word. -/
def step (M : Machine) (c : Configuration M.stacks) :
    Option (List Bool ⊕ Configuration M.stacks) :=
  match M.code[c.pc]? with
  | none => none
  | some .halt => some (.inl c.outputRev)
  | some (.emit b next) => some (.inr { c with pc := next, outputRev := b :: c.outputRev })
  | some (.push i b next) =>
    some (.inr { c with pc := next, work := Function.update c.work i (b :: c.work i) })
  | some (.read eof onFalse onTrue) =>
    match c.input with
    | [] => some (.inr { c with pc := eof })
    | b :: rest => some (.inr { c with pc := if b then onTrue else onFalse, input := rest })
  | some (.pop i empty onFalse onTrue) =>
    match c.work i with
    | [] => some (.inr { c with pc := empty })
    | b :: rest =>
      some (.inr { c with pc := if b then onTrue else onFalse, work := Function.update c.work i rest })

/-- A successful evaluation returns the output and number of executed instructions. -/
def execute (M : Machine) (c : Configuration M.stacks) :
    Nat → Option (List Bool × Nat)
  | 0 => none
  | k + 1 =>
    match step M c with
    | none => none
    | some (.inl out) => some (out.reverse, 1)
    | some (.inr next) => ((execute M next k).map fun (out, t) => (out, t + 1))

/-- Run a single fixed machine on a bit string for at most the given number of instructions. -/
def run (M : Machine) (input : List Bool) (fuel : Nat) : Option (List Bool × Nat) :=
  execute M (initial M input) fuel

/-- Each live transition extends the output by at most one bit. -/
theorem step_live_output (M : Machine) (c next : Configuration M.stacks)
    (h : step M c = some (.inr next)) : next.outputRev.length ≤ c.outputRev.length + 1 := by
  unfold step at h
  split at h
  · simp at h
  · simp at h
  · cases h
    simp
  · cases h
    simp
  · split at h <;> cases h <;> simp
  · split at h <;> cases h <;> simp

/-- A halt returns the already emitted bits. -/
theorem step_halt_output (M : Machine) (c : Configuration M.stacks) (out : List Bool)
    (h : step M c = some (.inl out)) : out = c.outputRev := by
  unfold step at h
  split at h
  · simp at h
  · simpa using h.symm
  · simp at h
  · simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h

/-- The interpreter charges the halt and each preceding instruction, including each emitted bit. -/
theorem execute_budget (M : Machine) (c : Configuration M.stacks)
    (fuel : Nat) (out : List Bool) (t : Nat) (h : execute M c fuel = some (out, t)) :
    out.length + 1 ≤ c.outputRev.length + t ∧ t ≤ fuel := by
  induction fuel generalizing c out t with
  | zero => simp [execute] at h
  | succ k ih =>
    simp only [execute] at h
    split at h
    · simp at h
    · rename_i w hw
      obtain rfl : w = c.outputRev := step_halt_output M c w hw
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · rename_i next hn
      cases he : execute M next k with
      | none => simp [he] at h
      | some result =>
        rcases result with ⟨w, s⟩
        simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hs := ih next w s he
        have ho := step_live_output M c next hn
        omega

/-- A successful run spends positive time, bounded by its actual fuel, and pays for its output. -/
theorem run_budget (M : Machine) (input out : List Bool) (fuel t : Nat)
    (h : run M input fuel = some (out, t)) :
    out.length + 1 ≤ t ∧ t ≤ fuel := by
  simpa [initial] using execute_budget M (initial M input) fuel out t h

/-- Increasing a successful run's fuel cannot change the reported output or the number
of instructions taken. This compares two budgets on the same configuration. -/
theorem execute_unique (M : Machine) (c : Configuration M.stacks)
    (f₁ f₂ : Nat) (r₁ r₂ : List Bool × Nat)
    (h₁ : execute M c f₁ = some r₁) (h₂ : execute M c f₂ = some r₂) :
    r₁ = r₂ := by
  induction f₁ generalizing c f₂ r₁ r₂ with
  | zero => simp [execute] at h₁
  | succ k ih =>
    cases f₂ with
    | zero => simp [execute] at h₂
    | succ j =>
      simp only [execute] at h₁ h₂
      cases hs : step M c with
      | none => simp [hs] at h₁
      | some z =>
        cases z with
        | inl out =>
          simp only [hs, Option.some.injEq] at h₁ h₂
          exact h₁.symm.trans h₂
        | inr next =>
          cases he₁ : execute M next k with
          | none => simp [hs, he₁] at h₁
          | some x =>
            cases he₂ : execute M next j with
            | none => simp [hs, he₂] at h₂
            | some y =>
              obtain rfl : x = y := ih next j x y he₁ he₂
              simp only [hs, he₁, he₂, Option.map_some, Option.some.injEq] at h₁ h₂
              exact h₁.symm.trans h₂

/-- No compiler can halt or hand a bit word to a decoder at zero cost. -/
theorem run_zero (M : Machine) (input : List Bool) : run M input 0 = none := rfl

/-- Copy a stream using one read and one emit per input bit, then EOF and halt. -/
def writer : Machine :=
  ⟨0, #[.read 3 1 2, .emit false 0, .emit true 0, .halt]⟩

/-- The writer's exact continuation semantics, including output already present. -/
theorem writer_execute (xs acc : List Bool) (work : Fin writer.stacks → List Bool) :
    execute writer ⟨0, xs, work, acc⟩ (2 * xs.length + 2) =
      some (acc.reverse ++ xs, 2 * xs.length + 2) := by
  induction xs generalizing acc with
  | nil =>
    change some (acc.reverse, 2) = some (acc.reverse ++ [], 2)
    simp
  | cons b xs ih =>
    have hcost : 2 * (b :: xs).length + 2 = (2 * xs.length + 2) + 1 + 1 := by
      simp only [List.length_cons]
      omega
    rw [hcost]
    cases b <;>
      change ((execute writer ⟨0, xs, work, _ :: acc⟩ (2 * xs.length + 2)).map
        (fun (out, t) => (out, t + 1))).map
          (fun (out, t) => (out, t + 1)) = _ <;>
      rw [ih] <;> simp [List.reverse_cons, List.append_assoc]

/-- Successful serialization writes the packet and pays for both stream operations on every bit. -/
theorem writer_run (xs : List Bool) :
    run writer xs (2 * xs.length + 2) = some (xs, 2 * xs.length + 2) := by
  simpa [run, initial] using writer_execute xs [] (fun _ => [] : Fin writer.stacks → List Bool)

end SumQLSSat.BitStack
