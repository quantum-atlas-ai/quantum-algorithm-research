import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseParameters
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseParametersConsumers
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Complete frozen G79 regression and original-input consumers. Existing
counter/scan interface checks are retained. Concrete outputs use proved execution
and projection interfaces, not independent long trajectory enumeration. -/
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSPhaseParameters
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- G79: physical bit-length selection, precision arithmetic and Taylor denominator production. -/
def G79 : Prop :=
  (∀ (neg : Bool) (xs ds rs : List Bool), 0 < binaryLSBValue ds →
    let k := selectedPhaseScale xs
    let p := selectedPhasePrecision xs rs
    let scaledD := binaryLSBValue ds*2^k
    let fuel := binaryPhaseParametersBudget xs ds rs
    let input := binaryPhaseParametersInput neg xs ds rs
    let run := bitStackRun binaryPhaseParametersProgram fuel input
    run = binaryPhaseParametersOutput neg xs ds rs ∧
    run.tapes 0 = neg::xs ∧ run.tapes 1 = ds ∧ run.tapes 2 = rs ∧
    binaryLSBValue (run.tapes 3) = k ∧ binaryLSBValue (run.tapes 4) = p ∧
    binaryLSBValue (run.tapes 5) = scaledD ∧
    (run.tapes 3).length = k.size ∧ (run.tapes 4).length = p.size ∧
    (run.tapes 5).length = scaledD.size ∧
    (∀ i : Fin 11, 6 ≤ i.val → run.tapes i = []) ∧
    binaryPhaseParametersProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryPhaseParametersProgram (fuel+extra) input =
      binaryPhaseParametersOutput neg xs ds rs) ∧
    (∀ t : ℕ, (bitStackRun binaryPhaseParametersProgram t input).tapes 10 = []) ∧
    (∀ t : ℕ, t ≤ fuel →
      bitStackStoredBits (bitStackRun binaryPhaseParametersProgram t input) ≤
        xs.length+ds.length+rs.length+1+fuel)) ∧
  (∀ (N : ℤ) (D R : ℕ), 0 < D →
    let k := N.natAbs.size+1
    let p := 2*(k+1)+R
    let run := bitStackRun binaryPhaseParametersProgram
      (binaryPhaseParametersBudget N.natAbs.bits D.bits R.bits)
      (binaryPhaseParametersInput (decide (N<0)) N.natAbs.bits D.bits R.bits)
    run = binaryPhaseParametersOutput (decide (N<0)) N.natAbs.bits D.bits R.bits ∧
    run.tapes 3 = k.bits ∧ run.tapes 4 = p.bits ∧ run.tapes 5 = (D*2^k).bits)


/-- The exact local-state increment bound is tested without claiming source-to-halt execution. -/
example (a b r p d x ns z : List Bool) (c : ℕ) :
    ∃ t ≤ 4*c.bits.length+3,
      bitStackRun binaryPhaseParametersProgram t
        (⟨58,![a,b,r,c.bits,p,d,x,[],ns,z,[]]⟩ : BitStackConfig 121 11) =
        ⟨63,![a,b,r,(c+1).bits,p,d,x,[],ns,z,[]]⟩ :=
  binary_phase_parameters_increment_execution a b r p d x ns z c

example (a b r p x z : List Bool) (ns : List Bool) (c D : ℕ) (hD : 0 < D) :
    ∃ t ≤ ns.length*(4*(c+ns.length)+5)+1,
      bitStackRun binaryPhaseParametersProgram t
        (⟨57,![a,b,r,c.bits,p,D.bits,x,[],ns,z,[]]⟩ : BitStackConfig 121 11) =
        ⟨64,![a,b,r,(c+ns.length).bits,p,(D*2^ns.length).bits,x,[],[],z,[]]⟩ :=
  binary_phase_parameters_scan_execution a b r p x z ns c D hD

/-- Three carry bits are physically restored before leaving the increment routine. -/
example : ∃ t ≤ 15,
    bitStackRun binaryPhaseParametersProgram t
      (⟨58,![[],[],[],[true,true,true],[],[],[],[],[],[],[]]⟩ : BitStackConfig 121 11) =
      ⟨63,![[],[],[],[false,false,false,true],[],[],[],[],[],[],[]]⟩ :=
  binary_phase_parameters_increment_execution [] [] [] [] [] [] [] [] 7

/-- Empty scan still executes its final empty read and preserves the supplied state. -/
example : ∃ t ≤ 1,
    bitStackRun binaryPhaseParametersProgram t
      (⟨57,![[],[],[],[true],[],[true],[],[],[],[],[]]⟩ : BitStackConfig 121 11) =
      ⟨64,![[],[],[],[true],[],[true],[],[],[],[],[]]⟩ :=
  binary_phase_parameters_scan_execution [] [] [] [] [] [] [] 1 1 (by decide)

example : binaryPhaseParametersProgram 9 = .pop 6 10 10 10 := rfl
example : binaryPhaseParametersProgram 55 = .push 3 true 56 := rfl
example : binaryPhaseParametersProgram 57 = .pop 8 64 58 58 := rfl
example : binaryPhaseParametersProgram 58 = .pop 3 60 60 59 := rfl
example : binaryPhaseParametersProgram 63 = .push 5 false 57 := rfl
example : binaryPhaseParametersProgram 92 = .push 9 false 93 := rfl
example : binaryPhaseParametersProgram 119 = .pop 10 120 120 120 := rfl
example : binaryPhaseParametersProgram 120 = .halt := rfl

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_phase_parameters_increment_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_phase_parameters_scan_execution
example : G79 := binary_stack_phase_parameters_execution

/-- Padding in all three source tapes does not change significant-bit selection.
For N=-7,D=3,R=5 the actual outputs are k=4,p=15,scaledD=48. -/
example :
    let run := bitStackRun binaryPhaseParametersProgram
      (binaryPhaseParametersBudget [true,true,true,false] [true,true,false] [true,false,true,false])
      (binaryPhaseParametersInput true [true,true,true,false] [true,true,false] [true,false,true,false])
    run.tapes 0 = [true,true,true,true,false] ∧
    run.tapes 1 = [true,true,false] ∧ run.tapes 2 = [true,false,true,false] ∧
    run.tapes 3 = [false,false,true] ∧ run.tapes 4 = [true,true,true,true] ∧
    run.tapes 5 = [false,false,false,false,true,true] ∧
    (∀ i : Fin 11, 6 ≤ i.val → run.tapes i = []) := by
  have h := (binary_stack_phase_parameters_execution.1 true
    [true,true,true,false] [true,true,false] [true,false,true,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Empty negative-zero magnitude and padded zero error exponent: k=1,p=4,D'=2. -/
example :
    let run := bitStackRun binaryPhaseParametersProgram
      (binaryPhaseParametersBudget [] [true,false] [false,false])
      (binaryPhaseParametersInput true [] [true,false] [false,false])
    run.tapes 0 = [true] ∧ run.tapes 3 = [true] ∧
      run.tapes 4 = [false,false,true] ∧ run.tapes 5 = [false,true] := by
  have h := (binary_stack_phase_parameters_execution.1 true [] [true,false]
    [false,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Eight significant bits cross a multi-one carry in the binary k counter. -/
example :
    let run := phaseParametersMachineRun 128 1 0
    (binaryLSBValue (run.tapes 3),binaryLSBValue (run.tapes 4),
      binaryLSBValue (run.tapes 5)) = (9,20,512) := by
  obtain ⟨hk,hp,hd⟩ := phase_parameters_machine_outputs 128 1 0 (by decide)
  dsimp only at hk hp hd ⊢
  rw [hk,hp,hd]
  decide

/-- Large numeric R is represented in 21 bits and incurs no unary-R loop. -/
example : binaryPhaseParametersBudget [] [true] (2^20).bits = 67712 := by decide

example (N : ℤ) (D R : ℕ) (hD : 0 < D) :
    let k := N.natAbs.size+1
    let run := phaseParametersMachineRun N D R
    run.tapes 3 = k.bits ∧ run.tapes 4 = (2*(k+1)+R).bits ∧
      run.tapes 5 = (D*2^k).bits := phase_parameters_machine_outputs N D R hD

example (N : ℤ) (D R : ℕ) (hD : 0 < D) :
    let run := phaseParametersMachineRun N D R
    let k := binaryLSBValue (run.tapes 3)
    let p := binaryLSBValue (run.tapes 4)
    let d := binaryLSBValue (run.tapes 5)
    0 < d ∧ 2*N.natAbs ≤ d ∧ 0 < p ∧
      (4 : ℚ)^(k+1)/(2 : ℚ)^p = 1/(2 : ℚ)^R :=
  phase_parameters_machine_validity N D R hD

example (θ : ℚ) (R : ℕ) :
    let run := phaseParametersMachineRun θ.num θ.den R
    run.tapes 3 = (phaseScale θ).bits ∧ run.tapes 4 = (phasePrecision θ R).bits ∧
    run.tapes 5 = (θ.den*2^(phaseScale θ)).bits := rational_phase_parameters_execution θ R

example (θ : ℚ) (R : ℕ) :
    let run := phaseParametersMachineRun θ.num θ.den R
    let k := binaryLSBValue (run.tapes 3)
    let p := binaryLSBValue (run.tapes 4)
    ‖gaussianRatComplex (integerDyadicValue p (integerPhase θ k p)) -
      Complex.exp (Complex.I*(θ : ℂ))‖ ≤ 1/(2 : ℝ)^R :=
  rational_phase_parameters_error_spec θ R

example (N : ℤ) (D R : ℕ) :
    binaryPhaseParametersBudget N.natAbs.bits D.bits R.bits =
      128*(N.natAbs.size+D.size+R.size+1)^2 := phase_parameters_machine_budget N D R

example : binaryPhaseParametersProgram 8 = .pop 10 9 9 9 := rfl
example : binaryPhaseParametersProgram 9 = .pop 6 10 10 10 := rfl
example : binaryPhaseParametersProgram 55 = .push 3 true 56 := rfl
example : binaryPhaseParametersProgram 56 = .push 5 false 57 := rfl
example : binaryPhaseParametersProgram 57 = .pop 8 64 58 58 := rfl
example : binaryPhaseParametersProgram 58 = .pop 3 60 60 59 := rfl
example : binaryPhaseParametersProgram 63 = .push 5 false 57 := rfl
example : binaryPhaseParametersProgram 73 = .push 7 true 74 := rfl
example : binaryPhaseParametersProgram 92 = .push 9 false 93 := rfl
example : binaryPhaseParametersProgram 119 = .pop 10 120 120 120 := rfl
example : binaryPhaseParametersProgram 120 = .halt := rfl

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_phase_parameters_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.phase_parameters_machine_outputs
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.phase_parameters_machine_validity
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rational_phase_parameters_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rational_phase_parameters_error_spec
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.phase_parameters_machine_budget
end Qatlib.Tests.LCHSPhaseParameters
