module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSLiftPacket

/-!

# Uniform positive-square-root lift compilation on binary inputs

The lift machine is a finite table of bit-stack instructions. Its clock is a
polynomial in the length of its actual input. All correctness clauses are
about the unique reply from the interpreter, decoded by the fixed codec.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription

namespace SumQLSSat.Encoded

open SumQLSRound2 (columnMass rowProjection)

/-- A fixed polynomial clock, including a unit shift for zero-length inputs. -/
structure Clock where
  coefficient : Nat
  degree : Nat

/-- Evaluate the clock on the input bit length. -/
def Clock.time (p : Clock) (length : Nat) : Nat :=
  p.coefficient * (length + 1) ^ p.degree

/-- A polynomial clock is monotone in the input length. -/
theorem Clock.mono (p : Clock) {a b : Nat} (h : a ≤ b) : p.time a ≤ p.time b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

/-- The positive-square-root lift guarantee at the output of a specific native circuit. -/
noncomputable def LiftContract {n l : Nat} (F : Formula n (2 ^ l)) (a : Nat)
    (gs : List FiniteGateCode) : Prop :=
  finiteWordLegal (l + a + n) gs = true ∧
    ∃ y : Matrix (Fin (2 ^ l) × Assignment n) (Fin 1) ℂ,
      0 < columnMass y ∧
      1 / 4 ≤ columnMass
        (rowProjection (factor F (shift n (2 ^ l)) (fun _ => 1)) (inverse F (shift n (2 ^ l))) * y) /
          columnMass y ∧
      columnNorm
        (inverse F (shift n (2 ^ l)) * (factor F (shift n (2 ^ l)) (fun _ => 1) * y - rhs n)) ≤
        tolerance n (2 ^ l) * columnNorm (inverse F (shift n (2 ^ l)) * rhs n) ∧
      (liftDensity y - reducedDensity (l := l) (n := n) (a := a)
        (circuitState _ gs)).traceNorm / 2 ≤ tolerance n (2 ^ l)

/-- The compiler chooses a finite instruction table and a clock once. The contract binds
both the workspace and gate list to its interpreted binary output on every encoded instance. -/
structure SquareRootLiftCompiler where
  machine : BitStack.Machine
  clock : Clock
  correct : ∀ {n l : Nat} (F : Formula n (2 ^ l)),
    ∃ out steps a gs,
      BitStack.run machine (liftBits F) (clock.time (liftBits F).length) = some (out, steps) ∧
      decodeLiftWord out = some (a, gs) ∧ LiftContract F a gs

/-- Every successful reply has executed at least one instruction, and each physical
workspace slot and decoded gate is paid for by the same execution. -/
theorem compilation_paid {M : BitStack.Machine} {input out : List Bool}
    {fuel steps a : Nat} {gs : List FiniteGateCode}
    (hr : BitStack.run M input fuel = some (out, steps))
    (hd : decodeLiftWord out = some (a, gs)) :
    a + gs.length + 1 ≤ steps ∧ steps ≤ fuel := by
  have h := BitStack.run_budget M input out fuel steps hr
  have hs := decodeLiftWord_size out a gs hd
  omega

end SumQLSSat.Encoded
