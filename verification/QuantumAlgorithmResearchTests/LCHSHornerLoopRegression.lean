import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerLoopCost
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSHornerLoop
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Independent complete G81 expectation; all raw inputs and resources retained. -/
def G81 : Prop :=
  ∀ (nn : Bool) (ns ds ms : List Bool),
    let N := binarySignedValue nn ns
    let D := binaryLSBValue ds
    let m := binaryLSBValue ms
    let t := hornerLoopTapes N D (hornerLoopSeed ms) m
    let z := integerHornerTail N D 1 m
    let fuel := binaryHornerLoopBudget nn ns ds ms
    let input := binaryHornerLoopInput nn ns ds ms
    let run := bitStackRun binaryHornerLoopProgram fuel input
    run = binaryHornerLoopOutput nn ns ds t ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧
    run.tapes 2 = (if m = 0 then ms else []) ∧
    run.tapes 3 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 4 = decide (z.im<0)::z.im.natAbs.bits ∧
    run.tapes 5 = z.den.bits ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      (z.re,z.im) ∧ binaryLSBValue (run.tapes 5) = z.den ∧
    (∀ i : Fin 21, 6 ≤ i.val → run.tapes i = []) ∧
    binaryHornerLoopProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryHornerLoopProgram (fuel+extra) input =
      binaryHornerLoopOutput nn ns ds t) ∧
    (∀ k : ℕ, (bitStackRun binaryHornerLoopProgram k input).tapes 20 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryHornerLoopProgram k input) ≤
        ns.length+ds.length+ms.length+1+fuel)

example : G81 := by
  unfold G81
  have h := binary_stack_horner_loop_execution
  unfold BinaryHornerLoopContract at h
  with_reducible exact h

/-- Expose the proved output while keeping the execution result abstract. -/
private theorem output_of_execution (nn : Bool) (ns ds ms : List Bool)
    (result : BitStackConfig 976 21)
    (hr : bitStackRun binaryHornerLoopProgram (binaryHornerLoopBudget nn ns ds ms)
      (binaryHornerLoopInput nn ns ds ms) = result) :
    result = binaryHornerLoopOutput nn ns ds
      (hornerLoopTapes (binarySignedValue nn ns) (binaryLSBValue ds)
        (hornerLoopSeed ms) (binaryLSBValue ms)) := by
  have h := binary_stack_horner_loop_execution nn ns ds ms
  dsimp (config := {proj := false}) only at h
  rw [hr] at h
  exact h.1

/-- The initialization is physical even when the iteration count is zero. -/
example (nn : Bool) (ns ds : List Bool) :
    let run := bitStackRun binaryHornerLoopProgram (binaryHornerLoopBudget nn ns ds [])
      (binaryHornerLoopInput nn ns ds [])
    run.tapes 3 = [false,true] ∧ run.tapes 4 = [false] ∧ run.tapes 5 = [true] := by
  intro run
  have h := output_of_execution nn ns ds [] run rfl
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

/-- Padded zero count and negative-zero numerator remain legitimate inputs. -/
example :
    let run := bitStackRun binaryHornerLoopProgram
      (binaryHornerLoopBudget true [false,false] [] [false,false])
      (binaryHornerLoopInput true [false,false] [] [false,false])
    run.tapes 0 = [true,false,false] ∧ run.tapes 2 = [false,false] ∧
      run.tapes 3 = [false,true] := by
  intro run
  have h := output_of_execution true [false,false] [] [false,false] run rfl
  rw [h]
  decide

/-- A genuine two-round signed recurrence: -2 / 3 gives record (14,-12,18). -/
example :
    let run := bitStackRun binaryHornerLoopProgram
      (binaryHornerLoopBudget true [false,true] [true,true] [false,true])
      (binaryHornerLoopInput true [false,true] [true,true] [false,true])
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (14,-12) ∧
      binaryLSBValue (run.tapes 5) = 18 := by
  intro run
  have h := output_of_execution true [false,true] [true,true] [false,true] run rfl
  rw [h]
  decide

/-- The raw recurrence remains total at zero divisor; no hidden positivity promise. -/
example :
    let run := bitStackRun binaryHornerLoopProgram
      (binaryHornerLoopBudget false [true] [] [true])
      (binaryHornerLoopInput false [true] [] [true])
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (0,1) ∧
      binaryLSBValue (run.tapes 5) = 0 := by
  intro run
  have h := output_of_execution false [true] [] [true] run rfl
  rw [h]
  decide

/-- Actual tape outputs, rather than a supplied record, give the Taylor value. -/
example (N : ℤ) (D m : ℕ) :
    let run := hornerLoopMachineRun N D m
    ((binarySignedTapeValue (run.tapes 3) : ℚ)/(binaryLSBValue (run.tapes 5) : ℚ),
      (binarySignedTapeValue (run.tapes 4) : ℚ)/(binaryLSBValue (run.tapes 5) : ℚ)) =
      integerTaylor N D (m+1) := horner_loop_machine_taylor N D m

/-- The actual produced denominator, suitable for the phase-stage input. -/
example (N : ℤ) (D m : ℕ) (hD : 0 < D) :
    0 < binaryLSBValue ((hornerLoopMachineRun N D m).tapes 5) :=
  horner_loop_machine_den_pos N D m hD

/-- The complete scaled-domain bound is actually consumed by the regression. -/
example (nn : Bool) (ns ds ms : List Bool)
    (hD : 0 < binaryLSBValue ds)
    (hscale : 2*(binarySignedValue nn ns).natAbs ≤ binaryLSBValue ds) :
    binaryHornerLoopBudget nn ns ds ms ≤
      5*ms.length+8*(binaryLSBValue ms+1)*(ms.length+1)+16+
        binaryLSBValue ms*(1024*(6*hornerLoopWidth ns ds ms+1)^2+2)+1 :=
  horner_loop_scaled_budget nn ns ds ms hD hscale

end Qatlib.Tests.LCHSHornerLoop
