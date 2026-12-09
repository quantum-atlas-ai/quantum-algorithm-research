import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRecordPhase
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRecordPhaseConsumers
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSRecordPhase
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- G78: generated binary scale, actual Horner rounding and repeated squaring in one run. -/
def G78 : Prop :=
  (∀ (nx ny : Bool) (xs ys ds ps ks : List Bool), 0 < binaryLSBValue ds →
    let p := binaryLSBValue ps
    let k := binaryLSBValue ks
    let seed := recordPhaseSeed nx ny xs ys ds ps
    let z := QuantumAlgorithmResearch.DenseHistory.integerDyadicSquares (2^p) seed k
    let fuel := binaryRecordPhaseBudget nx ny xs ys ds ps ks
    let input := binaryRecordPhaseInput nx ny xs ys ds ps ks
    let run := bitStackRun binaryRecordPhaseProgram fuel input
    run = binaryRecordPhaseOutput nx ny xs ys ds ps ks z ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧ run.tapes 2 = ds ∧
    run.tapes 3 = ps ∧ run.tapes 4 = ks ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = z ∧
    (run.tapes 6).length = 1+z.1.natAbs.size ∧
    (run.tapes 7).length = 1+z.2.natAbs.size ∧
    (∀ i : Fin 31, 5 ≤ i.val → i ≠ 6 → i ≠ 7 → run.tapes i = []) ∧
    binaryRecordPhaseProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryRecordPhaseProgram (fuel+extra) input =
      binaryRecordPhaseOutput nx ny xs ys ds ps ks z) ∧
    (∀ t : ℕ, (bitStackRun binaryRecordPhaseProgram t input).tapes 30 = []) ∧
    (∀ t : ℕ, t ≤ fuel →
      bitStackStoredBits (bitStackRun binaryRecordPhaseProgram t input) ≤
        xs.length+ys.length+ds.length+ps.length+ks.length+2+fuel) ∧
    (∃ scaleSteps : ℕ, scaleSteps ≤ binaryClockBudget ps+5*ps.length+2*p+8 ∧
      bitStackRun binaryRecordPhaseProgram scaleSteps input =
        binaryRecordPhaseScaleReady nx ny xs ys ds ps ks)) ∧
  (∀ (x y : ℤ) (D p k : ℕ), 0 < D →
    let nx := decide (x<0)
    let ny := decide (y<0)
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let seed := (x*((2^p : ℕ) : ℤ)/(D : ℤ),y*((2^p : ℕ) : ℤ)/(D : ℤ))
    let z := QuantumAlgorithmResearch.DenseHistory.integerDyadicSquares (2^p) seed k
    let run := bitStackRun binaryRecordPhaseProgram
      (binaryRecordPhaseBudget nx ny xs ys D.bits p.bits k.bits)
      (binaryRecordPhaseInput nx ny xs ys D.bits p.bits k.bits)
    run = binaryRecordPhaseOutput nx ny xs ys D.bits p.bits k.bits z ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = z)

example : G78 := binary_stack_record_phase_execution

/-- Zero square count still performs generated-scale Horner rounding, and
literal padding in the five original source tapes survives. -/
example :
    let r := bitStackRun binaryRecordPhaseProgram
      (binaryRecordPhaseBudget true false [true,true,true] [true,true,false,true]
        [true,true,false] [true,false] [false,false])
      (binaryRecordPhaseInput true false [true,true,true] [true,true,false,true]
        [true,true,false] [true,false] [false,false])
    r.tapes 0 = [true,true,true,true] ∧ r.tapes 2 = [true,true,false] ∧
    r.tapes 3 = [true,false] ∧ r.tapes 4 = [false,false] ∧
    r.tapes 6 = [true,true,false,true] ∧ r.tapes 7 = [false,true,true,true] ∧
    (∀ i : Fin 31, 5 ≤ i.val → i ≠ 6 → i ≠ 7 → r.tapes i = []) := by
  have h := (binary_stack_record_phase_execution.1 true false
    [true,true,true] [true,true,false,true] [true,true,false] [true,false]
    [false,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Numeric count two, not the length of its padded tape, runs after the real
rounding stage: (-5,7) -> (-12,-35) -> (-541,420). -/
example :
    let r := bitStackRun binaryRecordPhaseProgram
      (binaryRecordPhaseBudget true false [true,true,true] [true,true,false,true]
        [true,true] [true] [false,true,false])
      (binaryRecordPhaseInput true false [true,true,true] [true,true,false,true]
        [true,true] [true] [false,true,false])
    (binarySignedTapeValue (r.tapes 6),binarySignedTapeValue (r.tapes 7)) = (-541,420) := by
  have h := (binary_stack_record_phase_execution.1 true false
    [true,true,true] [true,true,false,true] [true,true] [true]
    [false,true,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Precision zero creates scale one, not zero; negative nonintegral rounding
remains a floor even with no subsequent square. -/
example :
    let r := bitStackRun binaryRecordPhaseProgram
      (binaryRecordPhaseBudget true false [true] [true] [true,true] [] [])
      (binaryRecordPhaseInput true false [true] [true] [true,true] [] [])
    r.tapes 6 = [true,true] ∧ r.tapes 7 = [false] ∧ r.tapes 5 = [] := by
  have h := (binary_stack_record_phase_execution.1 true false
    [true] [true] [true,true] [] [] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Original negative-zero signs survive, but final results are canonical
positive zero, including three actual loop iterations and generated F cleanup. -/
example :
    let r := bitStackRun binaryRecordPhaseProgram
      (binaryRecordPhaseBudget true true [] [false,false] [true,false] [false,true] [true,true])
      (binaryRecordPhaseInput true true [] [false,false] [true,false] [false,true] [true,true])
    r.tapes 0 = [true] ∧ r.tapes 1 = [true,false,false] ∧
      r.tapes 6 = [false] ∧ r.tapes 7 = [false] ∧ r.tapes 5 = [] := by
  have h := (binary_stack_record_phase_execution.1 true true
    [] [false,false] [true,false] [false,true] [true,true] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- The scale starts empty and a full actual intermediate configuration is
reached before the rounding fragment, within the separately paid prefix bound. -/
example (nx ny : Bool) (xs ys ds ps ks : List Bool) (hd : 0 < binaryLSBValue ds) :
    (binaryRecordPhaseInput nx ny xs ys ds ps ks).tapes 5 = [] ∧
    ∃ s : ℕ, s ≤ binaryClockBudget ps+5*ps.length+2*(binaryLSBValue ps)+8 ∧
      bitStackRun binaryRecordPhaseProgram s (binaryRecordPhaseInput nx ny xs ys ds ps ks) =
        binaryRecordPhaseScaleReady nx ny xs ys ds ps ks := by
  refine ⟨rfl,?_⟩
  rcases binary_stack_record_phase_execution.1 nx ny xs ys ds ps ks hd with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hscale⟩
  exact hscale

example (p : ℕ) : recordPhaseScaleTape p = (2^p).bits := record_phase_scale_bits p
example : binaryRecordPhaseProgram 8 = .pop 30 9 9 9 := rfl
example : binaryRecordPhaseProgram 16 = .pop 30 17 17 17 := rfl
example : binaryRecordPhaseProgram 17 = .push 5 true 18 := rfl
example : binaryRecordPhaseProgram 18 = .pop 9 20 19 19 := rfl
example : binaryRecordPhaseProgram 19 = .push 5 false 18 := rfl
example : binaryRecordPhaseProgram 883 = .pop 30 884 884 884 := rfl
example : binaryRecordPhaseProgram 1873 = .pop 30 1874 1874 1874 := rfl
example : binaryRecordPhaseProgram 1874 = .pop 5 1875 1874 1874 := rfl
example : binaryRecordPhaseProgram 1875 = .halt := rfl

example (z : IntegerHornerRecord) (p k : ℕ) (hd : 0 < z.den) :
    (binarySignedTapeValue ((recordPhaseMachineRun z p k).tapes 6),
      binarySignedTapeValue ((recordPhaseMachineRun z p k).tapes 7)) =
      integerDyadicSquares (2^p) (integerHornerRound (2^p) z) k :=
  (integer_record_phase_machine_execution z p k hd).2

example (θ : ℚ) (p k : ℕ) :
    let z := integerTaylorRecord θ.num (θ.den*2^k) p
    let run := recordPhaseMachineRun z p k
    integerDyadicValue p (binarySignedTapeValue (run.tapes 6),
      binarySignedTapeValue (run.tapes 7)) = rationalPhaseApprox θ k p :=
  integer_record_phase_machine_value θ p k

example (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerTaylorRecord θ.num (θ.den*2^k) p
    let run := recordPhaseMachineRun z p k
    ‖gaussianRatComplex (integerDyadicValue p (binarySignedTapeValue (run.tapes 6),
        binarySignedTapeValue (run.tapes 7))) - Complex.exp (Complex.I*(θ : ℂ))‖ ≤
      1/(2 : ℝ)^r := integer_record_phase_machine_error θ r

example (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerTaylorRecord θ.num (θ.den*2^k) p
    let B := recordPhaseWidth z
    binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits p.bits k.bits ≤
      2048*(B+p+2)^2+8*(p+1)*(p.size+1)+5*p.size+3*p+
      8*(k+1)*(k.size+1)+5*k.size+k*(squareLoopPhaseStepBudget p+2)+37 :=
  integer_record_phase_machine_budget θ r

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_record_phase_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.record_phase_scale_value
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.record_phase_scale_bits
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_record_phase_machine_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_record_phase_machine_value
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_record_phase_machine_error
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_record_phase_machine_budget
end Qatlib.Tests.LCHSRecordPhase
