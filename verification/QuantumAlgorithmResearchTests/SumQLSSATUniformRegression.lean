module

import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATUniform
meta import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATUniform
meta import Lean.Util.CollectAxioms

/-!

# Strict consumers for binary SAT and the positive-square-root lift compiler
-/

set_option autoImplicit false
set_option warningAsError true

open SumQLSSat SumQLSSat.Encoded
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription

/-- The input-dependent controller consumes binary SAT strings and gives a single
polynomial bound on both its classical steps and the actual quantum executions. -/
example (C : SquareRootLiftCompiler) :
    ∃ P : Controller, ∃ bound : Clock, ∀ x : List Bool,
      (P.run x).decision.Legal ∧
        (∀ ss, (P.run x).value.Fits ss →
          (P.run x).classical ss + (P.run x).decision.gates ≤ bound.time x.length) ∧
        (Encoded3SAT x → 2 / 3 < (P.run x).value.probability) ∧
        (¬ Encoded3SAT x → (P.run x).value.probability = 0) :=
  ⟨.lift C.machine C.clock, decisionClock C.clock, encoded3SAT_decider C⟩

/-- The executable construction admits the encoded language into the uniform class. -/
example (C : SquareRootLiftCompiler) : Encoded3SAT ∈ UniformBQP :=
  encoded3SAT_mem_uniformBQP C

/-- The encoded nonmembership hypothesis contradicts existence of a compiler. -/
example (h : Encoded3SAT ∉ UniformBQP) :
    ¬ Nonempty SquareRootLiftCompiler :=
  no_squareRootLiftCompiler h

/-- The old zero-step update cannot preserve any successful interpreter reply,
even if it keeps a positive fuel allocation and the same output bits. -/
example (M : BitStack.Machine) (input out : List Bool) (fuel : Nat) :
    BitStack.run M input fuel ≠ some (out, 0) := by
  intro h
  have hpaid := (BitStack.run_budget M input out fuel 0 h).1
  omega

/-- The same counterexample also fails if it changes the interpreter's clock to zero. -/
example (M : BitStack.Machine) (input : List Bool) : BitStack.run M input 0 = none :=
  BitStack.run_zero M input

/-- A concrete five-instruction program emits workspace zero and one H on wire zero. -/
def emitOneH : BitStack.Machine :=
  ⟨0, #[.emit false 1, .emit false 2, .emit false 3, .emit false 4, .halt]⟩

/-- Without the halt step the four emitted bits cannot escape the machine. -/
example : BitStack.run emitOneH [] 4 = none := rfl

/-- The returned cost counts four emissions and the halt, and the bits decode as H. -/
example : (BitStack.run emitOneH [] 5).bind (fun (out, _) => decodeLiftWord out) =
    some (0, [FiniteGateCode.h 0]) := rfl

/-- The same machine reply reaches the physical schedule as H, followed by the actual
one-wire decoder, on each of five fresh registers. -/
example :
    ((Controller.lift emitOneH ⟨5, 0⟩).run
      (bitField 1 ++ bitField 2 ++ bitField 0 ++ bitField 0)).decision.shots =
      List.replicate 5 (1, [FiniteGateCode.h 0, FiniteGateCode.h 0]) := rfl


/-- A clock that is identically zero cannot satisfy the compiler contract. -/
example (C : SquareRootLiftCompiler) : C.clock.coefficient ≠ 0 := by
  intro h
  let F : Formula 1 (2 ^ 0) := fun _ => ⟨∅, fun _ => false, by simp⟩
  obtain ⟨out, steps, a, gs, hr, hd, hc⟩ := C.correct F
  simp [Clock.time, h, BitStack.run_zero] at hr

/-- Zero fuel can neither run an instruction nor release a reply from the metered interpreter. -/
example (M : BitStack.Machine) (xs : List Bool) :
    SumQLSSat.Classical.stackRun M (BitStack.initial M xs) 0 = ⟨none, 0⟩ := rfl

/-- The metered compiler adapter charges each dispatch of the successful compilation. -/
example (M : BitStack.Machine) (c : BitStack.Configuration M.stacks)
    (fuel : Nat) (out : List Bool) (steps : Nat)
    (h : BitStack.execute M c fuel = some (out, steps)) :
    (SumQLSSat.Classical.stackRun M c fuel).steps = steps + out.length + 2 :=
  SumQLSSat.Classical.stackRun_success_steps M c fuel out steps h

/-- Normalized repeated positive unit clauses from the second independent assessment. -/
def repeatedUnits (m : Nat) : List Bool :=
  bitField 1 ++ (List.replicate m (bitField 1 ++ bitField 0 ++ bitField 0)).flatten

/-- The assessment's two-step program emits a zero-width workspace and no preparation gates. -/
def emptyReply : BitStack.Machine := ⟨0, #[.emit false 1, .halt]⟩

/-- Every repeated-unit input to a valid compiler gets the same trace-wise total bound. -/
example (C : SquareRootLiftCompiler) (m : Nat) (ss : List (List Bool))
    (h : ((Controller.lift C.machine C.clock).run (repeatedUnits m)).value.Fits ss) :
    (((Controller.lift C.machine C.clock).run (repeatedUnits m)).classical ss +
      ((Controller.lift C.machine C.clock).run (repeatedUnits m)).decision.gates) ≤
      (decisionClock C.clock).time (repeatedUnits m).length :=
  (encoded3SAT_decider C (repeatedUnits m)).2.1 ss h

/-- The actual repeated-unit run returns the expected schedule and verifier counts. -/
def repeatedUnitProbe (m : Nat) : List (Nat × Nat) × Bool × Bool × Nat × Nat :=
  let r := (Controller.lift emptyReply ⟨2, 0⟩).run (repeatedUnits m)
  let accept := List.replicate r.value.width true
  let reject := List.replicate r.value.width false
  let one := r.value.finish [accept]
  let five := r.value.finish (List.replicate 5 accept)
  (r.value.requests.value.map fun (width, word) => (width, word.length),
    five.value, (r.value.finish (List.replicate 5 reject)).value, one.steps, five.steps)

#guard let (shots, accept, reject, one, five) := repeatedUnitProbe 1024
  shots == List.replicate 5 (11, 1) && accept && !reject &&
    decide (0 < one ∧ one < 523776 ∧ 0 < five ∧ five < 492512)

/-- The controller rejects after the zero-clock call, on the same nonempty input. -/
example :
    ((Controller.lift emptyReply ⟨0, 0⟩).run (repeatedUnits 1)).decision.shots = [] := rfl

/-- The exact scheduled gates are the measured request program's output. -/
example (r : Outcome) : r.value.requests.value = r.decision.shots :=
  Schedule.requests_value r.value

run_cmd
  for decl in [``BitStack.run_budget, ``paddedLiftBits_length, ``tableEntry_mantissa,
      ``compilation_paid, ``SumQLSSat.Classical.parse_spec, ``SumQLSSat.Classical.encode_spec,
      ``SumQLSSat.Classical.stackRun_success_steps, ``Schedule.requests_value, ``finish_native,
      ``probability_checked, ``complete_budget, ``encoded3SAT_decider,
      ``encoded3SAT_mem_uniformBQP, ``no_squareRootLiftCompiler] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}."
