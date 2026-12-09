import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseCoefficient
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSPhaseCoefficient
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

attribute [local instance] phaseCoefficientStacks_neZero

/-- Entire independent G87 expectation, all execution/resource/error and
all-Int binders. No precomputed phase or record appears in the input. -/
def G87 : Prop :=
  (∀ (nn : Bool) (ns ds ps ks : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0 < binaryLSBValue ds →
    let z := rawPhaseRecord nn ns ds ps ks
    let y := rawPhaseValue nn ns ds ps ks
    let c := phaseCoefficientTable y fn fs
    let fuel := binaryPhaseCoefficientBudget nn ns ds ps ks fs
    let input := binaryPhaseCoefficientInput nn ns ds ps ks fn fs
    let run := bitStackRun binaryPhaseCoefficientProgram fuel input
    run = binaryPhaseCoefficientOutput nn ns ds ps ks fn fs z y c ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ps ∧ run.tapes 3 = ks ∧
    run.tapes 4 = denominatorScaleTape ds ks ∧
    (∀ i : Fin 6, run.tapes ⟨36+i.val,by omega⟩ = fn i::fs i) ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = y ∧
    (binarySignedTapeValue (run.tapes 17),binarySignedTapeValue (run.tapes 18),
      binarySignedTapeValue (run.tapes 19)) = c ∧
    run.tapes 9 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 10 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 11 = z.den.bits ∧
    (run.tapes 17).length = 1+c.1.natAbs.size ∧
    (run.tapes 18).length = 1+c.2.1.natAbs.size ∧ (run.tapes 19).length = 1+c.2.2.natAbs.size ∧
    (∀ i : Fin 43, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 6 → i ≠ 7 →
      i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 17 → i ≠ 18 → i ≠ 19 →
      (∀ j : Fin 6, i.val ≠ 36+j.val) → run.tapes i = []) ∧
    binaryPhaseCoefficientProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryPhaseCoefficientProgram (fuel+extra) input =
      binaryPhaseCoefficientOutput nn ns ds ps ks fn fs z y c) ∧
    (∀ j, (bitStackRun binaryPhaseCoefficientProgram j input).tapes 42 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPhaseCoefficientProgram j input) ≤
      ns.length+ds.length+ps.length+ks.length+phaseCoefficientFieldWidth fs+7+fuel)) ∧
  (∀ (nn : Bool) (ns ds ps ks : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (h : ℕ),
    0 < binaryLSBValue ds →
    |(binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)| ≤
      (2 : ℚ)^(binaryLSBValue ks)/2 →
    binaryLSBValue ps = 2*binaryLSBValue ks+2+h →
    let p := binaryLSBValue ps
    let s := binaryLSBValue ks
    let fuel := binaryPhaseCoefficientBudget nn ns ds ps ks fs
    let run := bitStackRun binaryPhaseCoefficientProgram fuel
      (binaryPhaseCoefficientInput nn ns ds ps ks fn fs)
    fuel ≤ rawPhaseSourceBudget ns.length ds.length ps.length ks.length p s+1+
      8192*(2*p+phaseCoefficientFieldWidth fs+5)^2 ∧
    ‖gaussianRatComplex (integerDyadicValue p
        (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7))) -
      Complex.exp (Complex.I*((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) : ℂ))‖ ≤
      1/(2 : ℝ)^h) ∧
  (∀ (N : ℤ) (D p s : ℕ) (v : Fin 6 → ℤ), 0 < D →
    let nn := decide (N<0)
    let ns := N.natAbs.bits
    let fn := fun i => decide (v i<0)
    let fs := fun i => (v i).natAbs.bits
    let z := integerTaylorRecord N (D*2^s) p
    let y := integerDyadicSquares (2^p) (integerHornerRound (2^p) z) s
    let run := bitStackRun binaryPhaseCoefficientProgram
      (binaryPhaseCoefficientBudget nn ns D.bits p.bits s.bits fs)
      (binaryPhaseCoefficientInput nn ns D.bits p.bits s.bits fn fs)
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = y ∧
    (binarySignedTapeValue (run.tapes 17),binarySignedTapeValue (run.tapes 18),
      binarySignedTapeValue (run.tapes 19)) =
        integerCoefficientTuple y.1 y.2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))

example : G87 := by
  unfold G87
  have h := binary_stack_phase_coefficient_execution
  unfold PhaseCoefficientPackage BinaryPhaseCoefficientContract
    PhaseCoefficientSourceCostContract PhaseCoefficientAllIntConsumer at h
  with_reducible exact h

/-- Specialize the verified output through an abstract physical final state. -/
private theorem output_of_execution (nn : Bool) (ns ds ps ks : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0 < binaryLSBValue ds)
    (result : BitStackConfig 4560 43)
    (hr : bitStackRun binaryPhaseCoefficientProgram
      (binaryPhaseCoefficientBudget nn ns ds ps ks fs)
      (binaryPhaseCoefficientInput nn ns ds ps ks fn fs) = result) :
    result = binaryPhaseCoefficientOutput nn ns ds ps ks fn fs
      (rawPhaseRecord nn ns ds ps ks) (rawPhaseValue nn ns ds ps ks)
      (phaseCoefficientTable (rawPhaseValue nn ns ds ps ks) fn fs) := by
  have h := phase_coefficient_machine_execution nn ns ds ps ks fn fs hD
  dsimp (config := {proj := false}) only at h
  rw [hr] at h
  exact h.1

/-- This initial state has neither a supplied phase nor an unrounded record. -/
example :
    let x := binaryPhaseCoefficientInput true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits
      (1 : ℕ).bits (fun _ => false) (fun _ => [])
    x.tapes 6 = [] ∧ x.tapes 7 = [] ∧ x.tapes 9 = [] ∧ x.tapes 10 = [] ∧ x.tapes 11 = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The same actual run produces phase (5,-6) and then the integer table.
No second initialized run takes (5,-6) as an input. -/
example :
    let N : ℤ := -2
    let v : Fin 6 → ℤ := ![1,2,2,1,3,2]
    let fn := fun i => decide (v i<0)
    let fs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryPhaseCoefficientProgram
      (binaryPhaseCoefficientBudget (decide (N<0)) N.natAbs.bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits fs)
      (binaryPhaseCoefficientInput (decide (N<0)) N.natAbs.bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits fn fs)
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = (5,-6) ∧
    (binarySignedTapeValue (run.tapes 17),binarySignedTapeValue (run.tapes 18),
      binarySignedTapeValue (run.tapes 19)) = (30,-48,-12) := by
  intro N v fn fs run
  have h := output_of_execution (decide (N<0)) N.natAbs.bits (3 : ℕ).bits
    (3 : ℕ).bits (1 : ℕ).bits fn fs (by decide) run rfl
  rw [h]
  decide

/-- Raw padding, original negative-zero sources and zero Taylor terms are
still genuine execution cases, outside the positive-precision error guard. -/
example :
    let fn : Fin 6 → Bool := fun _ => true
    let fs : Fin 6 → List Bool := fun _ => [false,false]
    let run := bitStackRun binaryPhaseCoefficientProgram
      (binaryPhaseCoefficientBudget true [false,false] [true,false] [false,false] [false] fs)
      (binaryPhaseCoefficientInput true [false,false] [true,false] [false,false] [false] fn fs)
    run.tapes 0 = [true,false,false] ∧ run.tapes 1 = [true,false] ∧
    (∀ i : Fin 6, run.tapes ⟨36+i.val,by omega⟩ = [true,false,false]) ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = (0,0) ∧
    (binarySignedTapeValue (run.tapes 17),binarySignedTapeValue (run.tapes 18),
      binarySignedTapeValue (run.tapes 19)) = (0,0,0) := by
  intro fn fs run
  have h := output_of_execution true [false,false] [true,false]
    [false,false] [false] fn fs (by decide) run rfl
  rw [h]
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro i; fin_cases i <;> rfl

end Qatlib.Tests.LCHSPhaseCoefficient
