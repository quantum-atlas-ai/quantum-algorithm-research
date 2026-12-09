module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSClassicalPacket
public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATCompiler

/-!

# Linking the bit-stack program into the metered controller

The bit-stack instruction table is fixed and its work stacks are numbered
ports. The wrapper counts each instruction dispatch, including trap and
halt, and walks the emitted spine to restore stream order. The countdown
is computed with the same unary operations used elsewhere in the wrapper.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace SumQLSSat.Classical

/-- Reverse a list by moving one cell per transition. -/
def reverseInto {α : Type} (out : List α) : List α → Eval (List α)
  | [] => op out
  | x :: xs => do
    let next ← op (x :: out)
    reverseInto next xs

/-- The reversed output has the compiler's original bit order. -/
@[simp] theorem reverseInto_value {α : Type} (out xs : List α) :
    (reverseInto out xs).value = xs.reverse ++ out := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => simp [reverseInto, ih, List.reverse_cons, List.append_assoc]

/-- Every output bit is moved and the end-of-list transition is counted. -/
@[simp] theorem reverseInto_steps {α : Type} (out xs : List α) :
    (reverseInto out xs).steps = xs.length + 1 := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => simp [reverseInto, ih]; omega

/-- Dispatch actual bit-stack instructions. A trap consumes its dispatch, and
fuel exhaustion cannot return a reply. -/
def stackRun (M : BitStack.Machine) (c : BitStack.Configuration M.stacks) :
    Nat → Eval (Option (List Bool))
  | 0 => ⟨none, 0⟩
  | k + 1 => do
    let result ← op (BitStack.step M c)
    match result with
    | none => pure none
    | some (.inl out) =>
      let bits ← reverseInto [] out
      op (some bits)
    | some (.inr next) => stackRun M next k

/-- Dispatching the subroutine gives exactly its compiler-contract reply. -/
theorem stackRun_value (M : BitStack.Machine) (c : BitStack.Configuration M.stacks) (fuel : Nat) :
    (stackRun M c fuel).value = (BitStack.execute M c fuel).map Prod.fst := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    simp only [stackRun, BitStack.execute, value_bind, value_op]
    cases he : BitStack.step M c with
    | none => rfl
    | some result =>
      cases result with
      | inl out => simp
      | inr next => simp [ih, Option.map_map, Function.comp_def]

/-- A successful call pays its exact executed instruction count, plus a
stream-order traversal and the two terminal adapter transitions. -/
theorem stackRun_success_steps (M : BitStack.Machine) (c : BitStack.Configuration M.stacks)
    (fuel : Nat) (out : List Bool) (steps : Nat)
    (h : BitStack.execute M c fuel = some (out, steps)) :
    (stackRun M c fuel).steps = steps + out.length + 2 := by
  induction fuel generalizing c out steps with
  | zero => simp [BitStack.execute] at h
  | succ fuel ih =>
    cases e : BitStack.step M c with
    | none => simp [BitStack.execute, e] at h
    | some result =>
      cases result with
      | inl bits =>
        simp only [BitStack.execute, e, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [stackRun, steps_bind, value_op, steps_op, e, reverseInto_steps,
          List.length_reverse]
        omega
      | inr next =>
        cases he : BitStack.execute M next fuel with
        | none => simp [BitStack.execute, e, he] at h
        | some reply =>
          obtain ⟨bits, k⟩ := reply
          simp only [BitStack.execute, e, he, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [stackRun, steps_bind, value_op, steps_op, e, ih next bits k he]
          omega

/-- At most one bit is written per instruction, and halt walks that output once. -/
theorem stackRun_steps (M : BitStack.Machine) (c : BitStack.Configuration M.stacks)
    (fuel : Nat) : (stackRun M c fuel).steps ≤ 2 * fuel + c.outputRev.length + 1 := by
  induction fuel generalizing c with
  | zero => simp [stackRun]
  | succ fuel ih =>
    simp only [stackRun, steps_bind, steps_op, value_op]
    split
    · change 1 + 0 ≤ _
      omega
    · rename_i out he
      have ho := BitStack.step_halt_output M c out he
      simp only [steps_bind, reverseInto_steps, steps_op, ho]
      omega
    · rename_i next he
      have ht := ih next
      have ho := BitStack.step_live_output M c next he
      omega

/-- Multiply unary counters by counted repeated addition. -/
def times (a : Nat) : Nat → Eval Nat
  | 0 => op 0
  | b + 1 => do
    let _ ← op ()
    let rest ← times a b
    add rest a

/-- The unary multiplication computes the product. -/
@[simp] theorem times_value (a b : Nat) : (times a b).value = a * b := by
  induction b with
  | zero => simp [times]
  | succ b ih => simp [times, ih, Nat.mul_succ]

/-- Each multiplication iteration pays for its unary addition. -/
@[simp] theorem times_steps (a b : Nat) : (times a b).steps = (a + 2) * b + 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [times, steps_bind, steps_op, add_steps, ih, Nat.mul_succ]
    omega

/-- Build the clock power using counted multiplication. -/
def power (base : Nat) : Nat → Eval Nat
  | 0 => op 1
  | exponent + 1 => do
    let _ ← op ()
    let p ← power base exponent
    times p base

/-- The clock evaluator computes natural exponentiation. -/
@[simp] theorem power_value (b d : Nat) : (power b d).value = b ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [power, ih, pow_succ]

/-- Clock exponentiation for a positive base has a bound in its unary result. -/
theorem power_steps (b d : Nat) (hb : 0 < b) :
    (power b d).steps ≤ 5 * (d + 1) * b ^ d := by
  induction d with
  | zero => simp [power]
  | succ d ih =>
    have hp : 1 ≤ b ^ d := Nat.one_le_pow _ _ hb
    have hq : b ^ d ≤ b ^ d * b := Nat.le_mul_of_pos_right _ hb
    have hbd : b ≤ b ^ d * b := by simpa using Nat.mul_le_mul_right b hp
    have hi := Nat.mul_le_mul_left (5 * (d + 1)) hq
    simp only [power, steps_bind, steps_op, times_steps, power_value, pow_succ]
    nlinarith

/-- Compute a unary fuel countdown from the actual input stream. -/
def clockRun (clock : Encoded.Clock) (input : List Bool) : Eval Nat := do
  let len ← length input
  let base ← op (len + 1)
  let p ← power base clock.degree
  times clock.coefficient p

/-- The initial fuel is exactly the clock from the compiler interface. -/
@[simp] theorem clockRun_value (p : Encoded.Clock) (bs : List Bool) :
    (clockRun p bs).value = p.time bs.length := by
  simp [clockRun, Encoded.Clock.time]

/-- The interpreter pays for constructing the unary countdown. -/
theorem clockRun_steps (p : Encoded.Clock) (bs : List Bool) :
    (clockRun p bs).steps ≤
      16 * (p.degree + 1) * (p.coefficient + 1) * (bs.length + 1) ^ (p.degree + 1) := by
  let b := bs.length + 1
  let v := b ^ p.degree
  have hb : 0 < b := by simp [b]
  have hv : 1 ≤ v := Nat.one_le_pow _ _ hb
  have ht := power_steps b p.degree hb
  change (power b p.degree).steps ≤ 5 * (p.degree + 1) * v at ht
  have h₁ : v ≤ v * b := Nat.le_mul_of_pos_right _ hb
  have h₂ : b ≤ v * b := by simpa using Nat.mul_le_mul_right b hv
  have h₃ : 1 ≤ v * b := hv.trans h₁
  have hp : 1 ≤ p.degree + 1 := by omega
  have hc : 1 ≤ p.coefficient + 1 := by omega
  have hpc : 1 ≤ (p.degree + 1) * (p.coefficient + 1) := Nat.mul_le_mul hp hc
  have hmul : (p.degree + 1) * v ≤ (p.degree + 1) * (p.coefficient + 1) * (v * b) := by
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) h₁
  have hmul' : (p.coefficient + 1) * v ≤ (p.degree + 1) * (p.coefficient + 1) * (v * b) := by
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) h₁
  have hr := Nat.mul_le_mul_right (v * b) hpc
  simp only [clockRun, steps_bind, steps_op, value_op, length_value, length_steps, power_value,
    times_steps, pow_succ]
  change 2 * bs.length + 1 + (1 + ((power b p.degree).steps +
    ((p.coefficient + 2) * v + 1))) ≤ _
  change _ ≤ 16 * (p.degree + 1) * (p.coefficient + 1) * (v * b)
  have hs : bs.length < b := by simp [b]
  nlinarith

/-- Call the same instruction machine after computing its count of permitted transitions. -/
def call (M : BitStack.Machine) (p : Encoded.Clock) (xs : List Bool) : Eval (Option (List Bool)) := do
  let fuel ← clockRun p xs
  stackRun M (BitStack.initial M xs) fuel

/-- The call's bytes are the bytes certified by the compiler. -/
@[simp] theorem call_value (M : BitStack.Machine) (p : Encoded.Clock) (xs : List Bool) :
    (call M p xs).value = (BitStack.run M xs (p.time xs.length)).map Prod.fst := by
  simp [call, stackRun_value, BitStack.run]

/-- The combined countdown and actual execution fit the same clock budget. -/
theorem call_steps (M : BitStack.Machine) (p : Encoded.Clock) (xs : List Bool) :
    (call M p xs).steps ≤
      20 * (p.degree + 1) * (p.coefficient + 1) * (xs.length + 1) ^ (p.degree + 1) := by
  have h := clockRun_steps p xs
  have hrun := stackRun_steps M (BitStack.initial M xs) (p.time xs.length)
  simp only [BitStack.initial, List.length_nil, Nat.add_zero] at hrun
  let b := xs.length + 1
  let v := b ^ p.degree
  have hb : 0 < b := by simp [b]
  have hv : 1 ≤ v := Nat.one_le_pow _ _ hb
  have hv' : v ≤ v * b := Nat.le_mul_of_pos_right _ hb
  have hpc : p.coefficient + 1 ≤ (p.degree + 1) * (p.coefficient + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have ht := Nat.mul_le_mul hpc hv'
  simp only [call, steps_bind, clockRun_value, pow_succ] at *
  change _ ≤ 20 * (p.degree + 1) * (p.coefficient + 1) * (v * b)
  change (clockRun p xs).steps ≤ 16 * (p.degree + 1) * (p.coefficient + 1) * (v * b) at h
  change (stackRun M (BitStack.initial M xs) (p.time xs.length)).steps ≤
    2 * (p.coefficient * v) + 1 at hrun
  nlinarith

end SumQLSSat.Classical
