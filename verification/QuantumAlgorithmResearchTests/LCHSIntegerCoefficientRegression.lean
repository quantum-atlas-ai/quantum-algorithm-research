import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackIntegerCoefficient
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSIntegerCoefficient
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Complete independent G86 type, including raw source lengths, all signs,
all preserved literal tapes, every output, work/fresh/space and the all-Int consumer. -/
def G86 : Prop :=
  (∀ (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool),
    let c := coefficientRawValues nn xs
    let fuel := binaryIntegerCoefficientBudget xs
    let input := binaryIntegerCoefficientInput nn xs
    let run := bitStackRun binaryIntegerCoefficientProgram fuel input
    run = binaryIntegerCoefficientOutput nn xs c ∧
    (∀ i : Fin 8, run.tapes ⟨i.val,by omega⟩ = nn i::xs i) ∧
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) = c ∧
    (run.tapes 13).length = 1+c.1.natAbs.size ∧
    (run.tapes 14).length = 1+c.2.1.natAbs.size ∧
    (run.tapes 15).length = 1+c.2.2.natAbs.size ∧
    (∀ i : Fin 23, 8 ≤ i.val → i ≠ 13 → i ≠ 14 → i ≠ 15 → run.tapes i = []) ∧
    binaryIntegerCoefficientProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryIntegerCoefficientProgram (fuel+extra) input =
      binaryIntegerCoefficientOutput nn xs c) ∧
    (∀ j, (bitStackRun binaryIntegerCoefficientProgram j input).tapes 22 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryIntegerCoefficientProgram j input) ≤
      coefficientMagnitudeWidth xs+8+fuel)) ∧
  (∀ v : Fin 8 → ℤ,
    let nn := fun i => decide (v i<0)
    let xs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs)
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) =
        integerCoefficientTuple (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))

example : G86 := by
  unfold G86
  have h := binary_stack_integer_coefficient_execution
  unfold BinaryIntegerCoefficientPackage BinaryIntegerCoefficientContract
    BinaryIntegerCoefficientAllIntConsumer at h
  with_reducible exact h

/-- Read the three coefficients from an abstract execution result before
specializing the source tapes to concrete numeric fixtures. -/
private theorem values_of_execution (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool)
    (result : BitStackConfig 1622 23)
    (hr : bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs) = result) :
    (binarySignedTapeValue (result.tapes 13),binarySignedTapeValue (result.tapes 14),
      binarySignedTapeValue (result.tapes 15)) = coefficientRawValues nn xs := by
  have h := binary_stack_integer_coefficient_execution.1 nn xs
  dsimp only at h
  rw [hr] at h
  exact h.2.2.1

/-- A genuine signed table from one already-rounded phase (5,-6), with
source fractions a=1/2, omega=2 and nuhat=3/2. -/
example :
    let v : Fin 8 → ℤ := ![5,-6,1,2,2,1,3,2]
    let nn := fun i => decide (v i<0)
    let xs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs)
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) = (30,-48,-12) := by
  intro v nn xs run
  exact (values_of_execution nn xs run rfl).trans (by decide)

/-- The raw multiplier table has no hidden positive-denominator promise. -/
example :
    let v : Fin 8 → ℤ := ![5,-6,1,0,2,1,3,2]
    let nn := fun i => decide (v i<0)
    let xs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs)
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) = (0,0,-12) := by
  intro v nn xs run
  exact (values_of_execution nn xs run rfl).trans (by decide)

/-- Negative frequency numerator is an arithmetic case; a later positive
common-scale consumer must derive its own physical domain. -/
example :
    let v : Fin 8 → ℤ := ![5,-6,1,2,2,1,-3,2]
    let nn := fun i => decide (v i<0)
    let xs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs)
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) = (-30,-48,-12) := by
  intro v nn xs run
  exact (values_of_execution nn xs run rfl).trans (by decide)

private theorem raw_sources_outputs (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool) :
    let run := bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs)
    (∀ i : Fin 8, run.tapes ⟨i.val,by omega⟩ = nn i::xs i) ∧
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) = coefficientRawValues nn xs := by
  have full := binary_stack_integer_coefficient_execution.1
  unfold BinaryIntegerCoefficientContract at full
  have h := full nn xs
  dsimp only at h ⊢
  with_reducible exact ⟨h.2.1,h.2.2.1⟩

/-- Raw negative zero and padding are preserved in all eight source lanes. -/
example :
    let nn : Fin 8 → Bool := fun _ => true
    let xs : Fin 8 → List Bool := fun _ => [false,false]
    let run := bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs)
    (∀ i : Fin 8, run.tapes ⟨i.val,by omega⟩ = [true,false,false]) ∧
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) = (0,0,0) := by
  have h := raw_sources_outputs (fun _ => true) (fun _ => [false,false])
  have hz : coefficientRawValues (fun _ => true) (fun _ => [false,false]) = (0,0,0) := rfl
  dsimp only at h ⊢
  with_reducible exact ⟨h.1,h.2.trans hz⟩

end Qatlib.Tests.LCHSIntegerCoefficient
