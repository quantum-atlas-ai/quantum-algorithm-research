import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTaylorRecordConsumers
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSTaylorRecord
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Independent complete G82 expectation. -/
def G82 : Prop :=
  ∀ (nn : Bool) (ns ds ps : List Bool),
    let N := binarySignedValue nn ns
    let D := binaryLSBValue ds
    let p := binaryLSBValue ps
    let z := integerTaylorRecord N D p
    let fuel := binaryTaylorRecordBudget nn ns ds ps
    let input := binaryTaylorRecordInput nn ns ds ps
    let run := bitStackRun binaryTaylorRecordProgram fuel input
    run = binaryTaylorRecordOutput nn ns ds ps z ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ps ∧
    run.tapes 7 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 8 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 9 = z.den.bits ∧
    (binarySignedTapeValue (run.tapes 7),binarySignedTapeValue (run.tapes 8)) =
      (z.re,z.im) ∧ binaryLSBValue (run.tapes 9) = z.den ∧
    (∀ i : Fin 26, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 7 → i ≠ 8 → i ≠ 9 → run.tapes i = []) ∧
    binaryTaylorRecordProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryTaylorRecordProgram (fuel+extra) input =
      binaryTaylorRecordOutput nn ns ds ps z) ∧
    (∀ k : ℕ, (bitStackRun binaryTaylorRecordProgram k input).tapes 25 = []) ∧
    (∀ k : ℕ, k ≤ fuel → bitStackStoredBits (bitStackRun binaryTaylorRecordProgram k input) ≤
      ns.length+ds.length+ps.length+1+fuel)

example : G82 := binary_stack_taylor_record_execution

/-- Specialize the output theorem without reducing a concrete machine run. -/
private theorem output_of_execution (nn : Bool) (ns ds ps : List Bool)
    (result : BitStackConfig 1033 26)
    (hr : bitStackRun binaryTaylorRecordProgram (binaryTaylorRecordBudget nn ns ds ps)
      (binaryTaylorRecordInput nn ns ds ps) = result) :
    result = binaryTaylorRecordOutput nn ns ds ps
      (integerTaylorRecord (binarySignedValue nn ns) (binaryLSBValue ds) (binaryLSBValue ps)) := by
  have h := binary_stack_taylor_record_execution nn ns ds ps
  dsimp (config := {proj := false}) only at h
  rw [hr] at h
  exact h.1

/-- Padded zero counts take the actual zero branch and preserve the original count. -/
example :
    let run := bitStackRun binaryTaylorRecordProgram
      (binaryTaylorRecordBudget true [false,false] [] [false,false])
      (binaryTaylorRecordInput true [false,false] [] [false,false])
    run.tapes 0 = [true,false,false] ∧ run.tapes 2 = [false,false] ∧
      run.tapes 7 = [false] ∧ run.tapes 8 = [false] ∧ run.tapes 9 = [true] := by
  have h := binary_stack_taylor_record_execution true [false,false] [] [false,false]
  exact ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

/-- One term physically follows positive comparison and subtraction into a zero-iteration Horner call. -/
example (N : ℤ) (D : ℕ) :
    let run := taylorRecordMachineRun N D 1
    run.tapes 7 = [false,true] ∧ run.tapes 8 = [false] ∧ run.tapes 9 = [true] := by
  have h := taylor_record_machine_outputs N D 1
  simpa [integerTaylorRecord,integerHornerTail] using And.intro h.1 (And.intro h.2.1 h.2.2.1)

/-- Original padded p=3 is retained while the actual two recurrence steps produce (14,-12,18). -/
example :
    let run := bitStackRun binaryTaylorRecordProgram
      (binaryTaylorRecordBudget true [false,true] [true,true] [true,true,false])
      (binaryTaylorRecordInput true [false,true] [true,true] [true,true,false])
    run.tapes 2 = [true,true,false] ∧
    (binarySignedTapeValue (run.tapes 7),binarySignedTapeValue (run.tapes 8)) = (14,-12) ∧
      binaryLSBValue (run.tapes 9) = 18 := by
  intro run
  have h := output_of_execution true [false,true] [true,true] [true,true,false] run rfl
  rw [h]
  decide

/-- The raw producer does not secretly require D positive. -/
example :
    let run := taylorRecordMachineRun 1 0 3
    (binarySignedTapeValue (run.tapes 7),binarySignedTapeValue (run.tapes 8)) = (-1,0) ∧
      binaryLSBValue (run.tapes 9) = 0 := by
  have h := taylor_record_machine_outputs 1 0 3
  exact h.2.2.2

example (N : ℤ) (D p : ℕ) (hD : 0 < D) :
    0 < binaryLSBValue ((taylorRecordMachineRun N D p).tapes 9) :=
  taylor_record_machine_den_pos N D p hD

example (N : ℤ) (D p : ℕ) :
    let run := taylorRecordMachineRun N D p
    ((binarySignedTapeValue (run.tapes 7) : ℚ)/(binaryLSBValue (run.tapes 9) : ℚ),
      (binarySignedTapeValue (run.tapes 8) : ℚ)/(binaryLSBValue (run.tapes 9) : ℚ)) =
      integerTaylor N D p := taylor_record_machine_value N D p

example (nn : Bool) (ns ds ps : List Bool)
    (hD : 0 < binaryLSBValue ds)
    (hscale : 2*(binarySignedValue nn ns).natAbs ≤ binaryLSBValue ds) :
    let m := binaryLSBValue ps-1
    binaryTaylorRecordBudget nn ns ds ps ≤
      12*ps.length+5*max ps.length 1+34+5*m.size+
        8*(m+1)*(m.size+1)+m*(1024*(6*hornerLoopWidth ns ds m.bits+1)^2+2) :=
  taylor_record_scaled_budget nn ns ds ps hD hscale

end Qatlib.Tests.LCHSTaylorRecord
