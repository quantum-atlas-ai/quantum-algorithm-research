import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackGeneratedPhaseConsumers
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSGeneratedPhase
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Independent complete G83 expectation. -/
def G83 : Prop :=
  ∀ (nn : Bool) (ns ds ps ks : List Bool), 0 < binaryLSBValue ds →
    let z := generatedPhaseRecord nn ns ds ps
    let y := generatedPhaseValue nn ns ds ps ks
    let fuel := binaryGeneratedPhaseBudget nn ns ds ps ks
    let input := binaryGeneratedPhaseInput nn ns ds ps ks
    let run := bitStackRun binaryGeneratedPhaseProgram fuel input
    run = binaryGeneratedPhaseOutput nn ns ds ps ks z y ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ps ∧ run.tapes 3 = ks ∧
    (binarySignedTapeValue (run.tapes 5),binarySignedTapeValue (run.tapes 6)) = y ∧
    run.tapes 8 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 9 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 10 = z.den.bits ∧
    (∀ i : Fin 34, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 5 → i ≠ 6 →
      i ≠ 8 → i ≠ 9 → i ≠ 10 → run.tapes i = []) ∧
    binaryGeneratedPhaseProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryGeneratedPhaseProgram (fuel+extra) input =
      binaryGeneratedPhaseOutput nn ns ds ps ks z y) ∧
    (∀ k : ℕ, (bitStackRun binaryGeneratedPhaseProgram k input).tapes 33 = []) ∧
    (∀ k : ℕ, k ≤ fuel → bitStackStoredBits (bitStackRun binaryGeneratedPhaseProgram k input) ≤
      ns.length+ds.length+ps.length+ks.length+1+fuel)

example : G83 := binary_stack_generated_phase_execution

/-- Use the verified output without reducing a concrete combined run. -/
private theorem output_of_execution (nn : Bool) (ns ds ps ks : List Bool)
    (hD : 0 < binaryLSBValue ds) (result : BitStackConfig 2909 34)
    (hr : bitStackRun binaryGeneratedPhaseProgram (binaryGeneratedPhaseBudget nn ns ds ps ks)
      (binaryGeneratedPhaseInput nn ns ds ps ks) = result) :
    result = binaryGeneratedPhaseOutput nn ns ds ps ks
      (generatedPhaseRecord nn ns ds ps) (generatedPhaseValue nn ns ds ps ks) := by
  have h := binary_stack_generated_phase_execution nn ns ds ps ks hD
  dsimp (config := {proj := false}) only at h
  rw [hr] at h
  exact h.1

/-- Supplied binary counts are retained literally, including padded zero precision. -/
example :
    let run := bitStackRun binaryGeneratedPhaseProgram
      (binaryGeneratedPhaseBudget true [false,false] [true] [false,false] [false,true,false])
      (binaryGeneratedPhaseInput true [false,false] [true] [false,false] [false,true,false])
    run.tapes 0 = [true,false,false] ∧ run.tapes 2 = [false,false] ∧
      run.tapes 3 = [false,true,false] ∧
      (binarySignedTapeValue (run.tapes 5),binarySignedTapeValue (run.tapes 6)) = (0,0) := by
  intro run
  have h := output_of_execution true [false,false] [true]
    [false,false] [false,true,false] (by decide) run rfl
  rw [h]
  decide

/-- Real zero-round output includes Taylor production and Euclidean rounding. -/
example :
    let run := generatedPhaseMachineRun (-2) 3 3 0
    (binarySignedTapeValue (run.tapes 5),binarySignedTapeValue (run.tapes 6)) = (6,-6) := by
  exact generated_phase_machine_outputs (-2) 3 3 0 (by decide)

/-- The same physical seed goes into the real repeated square, with negative floor preserved. -/
example :
    let run := generatedPhaseMachineRun (-2) 3 3 1
    (binarySignedTapeValue (run.tapes 5),binarySignedTapeValue (run.tapes 6)) = (0,-9) := by
  exact generated_phase_machine_outputs (-2) 3 3 1 (by decide)

/-- This approximation theorem consumes the actual combined machine outputs. -/
example (θ : ℚ) (R : ℕ) :
    let k := phaseScale θ
    let p := phasePrecision θ R
    let run := generatedPhaseMachineRun θ.num (θ.den*2^k) p k
    ‖gaussianRatComplex (integerDyadicValue p
        (binarySignedTapeValue (run.tapes 5),binarySignedTapeValue (run.tapes 6))) -
      Complex.exp (Complex.I*(θ : ℂ))‖ ≤ 1/(2 : ℝ)^R := generated_phase_machine_error θ R

/-- Full executed phase budget, expressed in source widths and selected precision. -/
example (θ : ℚ) (R : ℕ) :
    let k := phaseScale θ
    let p := phasePrecision θ R
    let D := θ.den*2^k
    let m := p-1
    let W := hornerLoopWidth θ.num.natAbs.bits D.bits m.bits
    let Z := p*(D.size+p.size)+2
    binaryGeneratedPhaseBudget (decide (θ.num<0)) θ.num.natAbs.bits D.bits p.bits k.bits ≤
      (12*p.size+5*max p.size 1+34+5*m.size+
        8*(m+1)*(m.size+1)+m*(1024*(6*W+1)^2+2))+1+
      (2048*(Z+p+2)^2+8*(p+1)*(p.size+1)+5*p.size+3*p+
        8*(k+1)*(k.size+1)+5*k.size+k*(squareLoopPhaseStepBudget p+2)+37) :=
  generated_phase_machine_budget θ R

end Qatlib.Tests.LCHSGeneratedPhase
