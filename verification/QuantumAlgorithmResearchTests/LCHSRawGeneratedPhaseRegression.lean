import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawGeneratedPhaseConsumers
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSRawGeneratedPhase
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Independent complete G84 expectation. -/
def G84 : Prop :=
  ∀ (nn : Bool) (ns ds ps ks : List Bool), 0 < binaryLSBValue ds →
    let z := rawPhaseRecord nn ns ds ps ks
    let y := rawPhaseValue nn ns ds ps ks
    let fuel := binaryRawGeneratedPhaseBudget nn ns ds ps ks
    let input := binaryRawGeneratedPhaseInput nn ns ds ps ks
    let run := bitStackRun binaryRawGeneratedPhaseProgram fuel input
    run = binaryRawGeneratedPhaseOutput nn ns ds ps ks z y ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ps ∧ run.tapes 3 = ks ∧
    run.tapes 4 = denominatorScaleTape ds ks ∧
    binaryLSBValue (run.tapes 4) = binaryLSBValue ds*2^(binaryLSBValue ks) ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = y ∧
    run.tapes 9 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 10 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 11 = z.den.bits ∧
    (∀ i : Fin 36, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 6 →
      i ≠ 7 → i ≠ 9 → i ≠ 10 → i ≠ 11 → run.tapes i = []) ∧
    binaryRawGeneratedPhaseProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryRawGeneratedPhaseProgram (fuel+extra) input =
      binaryRawGeneratedPhaseOutput nn ns ds ps ks z y) ∧
    (∀ j, (bitStackRun binaryRawGeneratedPhaseProgram j input).tapes 35 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryRawGeneratedPhaseProgram j input) ≤
      ns.length+ds.length+ps.length+ks.length+1+fuel)

example : G84 := binary_stack_raw_generated_phase_execution

/-- Use the verified output without reducing a concrete generated run. -/
private theorem output_of_execution (nn : Bool) (ns ds ps ks : List Bool)
    (hD : 0 < binaryLSBValue ds) (result : BitStackConfig 2938 36)
    (hr : bitStackRun binaryRawGeneratedPhaseProgram
      (binaryRawGeneratedPhaseBudget nn ns ds ps ks)
      (binaryRawGeneratedPhaseInput nn ns ds ps ks) = result) :
    result = binaryRawGeneratedPhaseOutput nn ns ds ps ks
      (rawPhaseRecord nn ns ds ps ks) (rawPhaseValue nn ns ds ps ks) := by
  have h := binary_stack_raw_generated_phase_execution nn ns ds ps ks hD
  dsimp (config := {proj := false}) only at h
  rw [hr] at h
  exact h.1

/-- Full input-preserving prefix, including zero/padded denominators. -/
def ScaleExpected : Prop :=
  ∀ ds ks : List Bool,
    let fuel := binaryDenominatorScaleBudget ds ks
    let input := binaryDenominatorScaleInput ds ks
    let run := bitStackRun binaryDenominatorScaleProgram fuel input
    run = binaryDenominatorScaleOutput ds ks ∧
    run.tapes 0 = ds ∧ run.tapes 1 = ks ∧ run.tapes 2 = denominatorScaleTape ds ks ∧
    binaryLSBValue (run.tapes 2) = binaryLSBValue ds*2^(binaryLSBValue ks) ∧
    (run.tapes 2).length = ds.length+binaryLSBValue ks ∧
    (∀ i : Fin 7, 3 ≤ i.val → run.tapes i = []) ∧
    binaryDenominatorScaleProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryDenominatorScaleProgram (fuel+extra) input =
      binaryDenominatorScaleOutput ds ks) ∧
    (∀ j, (bitStackRun binaryDenominatorScaleProgram j input).tapes 6 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryDenominatorScaleProgram j input) ≤
      ds.length+ks.length+fuel)

example : ScaleExpected := binary_stack_denominator_scale_execution

/-- Actual low-zero emission preserves source padding rather than reconstructing a free canonical denominator. -/
example :
    let run := bitStackRun binaryDenominatorScaleProgram
      (binaryDenominatorScaleBudget [true,false] [false,true])
      (binaryDenominatorScaleInput [true,false] [false,true])
    run.tapes 0 = [true,false] ∧ run.tapes 1 = [false,true] ∧
      run.tapes 2 = [false,false,true,false] := by
  have h := binary_stack_denominator_scale_execution [true,false] [false,true]
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

/-- Zero scale still pays both copies and the real zero-clock scan. -/
example : binaryDenominatorScaleBudget [true,false] [false,false] = 60 := rfl

/-- Padded zero precision and negative zero source remain legitimate; the generated denominator still carries all raw padding. -/
example :
    let run := bitStackRun binaryRawGeneratedPhaseProgram
      (binaryRawGeneratedPhaseBudget true [false,false] [true,false] [false,false] [false,true,false])
      (binaryRawGeneratedPhaseInput true [false,false] [true,false] [false,false] [false,true,false])
    run.tapes 1 = [true,false] ∧ run.tapes 3 = [false,true,false] ∧
      run.tapes 4 = [false,false,true,false] ∧
      (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = (0,0) := by
  intro run
  have h := output_of_execution true [false,false] [true,false]
    [false,false] [false,true,false] (by decide) run rfl
  rw [h]
  decide

/-- The actual original denominator 3 is shifted to 6 before the two Taylor steps and the square. -/
example :
    let run := rawGeneratedPhaseMachineRun (-2) 3 3 1
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = (5,-6) := by
  exact raw_phase_machine_outputs (-2) 3 3 1 (by decide)

/-- The same rational fraction can be supplied unreduced; no GCD/canonical numerator is an input promise. -/
example :
    let run := rawGeneratedPhaseMachineRun (-4) 6 3 1
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = (5,-6) := by
  exact raw_phase_machine_outputs (-4) 6 3 1 (by decide)

example (N : ℤ) (D p s : ℕ) (hD : 0 < D) :
    let run := rawGeneratedPhaseMachineRun N D p s
    integerDyadicValue p (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) =
      rationalPhaseApprox ((N : ℚ)/(D : ℚ)) s p := raw_phase_machine_value N D p s hD

/-- The actual LCHS parameters are used; G79's distinct scale is not substituted. -/
example (A Ω T E Z : BinaryRationalInput) :
    let r := (computedRawSchedule A Ω T E Z).value
    let run := rawGeneratedPhaseMachineRun r.phaseArgument.num r.phaseArgument.den.natAbs
      r.phasePrecision r.phaseScale
    integerDyadicValue r.phasePrecision
      (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) =
      rationalGeneratedPhase A.value Ω.value T.value E.value := raw_lchs_phase_backend_value A Ω T E Z

end Qatlib.Tests.LCHSRawGeneratedPhase
