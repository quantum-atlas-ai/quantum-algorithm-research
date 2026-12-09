import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisection
set_option backward.isDefEq.respectTransparency true
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Complete independent G91 types and actual initialization, multi-round,
unreduced, normalization and rational-domain boundary consumers. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace Qatlib.Tests.LCHSBisection
open QuantumAlgorithmResearch.LCHSCommutatorScaling

-- Keep machine execution opaque while evaluating the small arithmetic records below.
attribute [local irreducible] bitStackRun

def G91 : Prop :=
  (∀ (ns ds ks : List Bool),
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) k
    let fuel := binaryBisectionBudget ns ds ks
    let input := binaryBisectionInput ns ds ks
    let run := bitStackRun binaryBisectionProgram fuel input
    run = binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat ∧
    run.tapes 0 = ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ks ∧
    run.tapes 6 = z.low.toNat.bits ∧ run.tapes 7 = z.high.toNat.bits ∧
    run.tapes 4 = bisectionScaleTape k ∧
    (binaryLSBValue (run.tapes 6) : ℤ) = z.low ∧
    (binaryLSBValue (run.tapes 7) : ℤ) = z.high ∧
    binaryLSBValue (run.tapes 4) = 2^k ∧
    (run.tapes 6).length = z.low.toNat.size ∧ (run.tapes 7).length = z.high.toNat.size ∧
    (run.tapes 4).length = k+1 ∧
    (∀ i : Fin 22, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → run.tapes i = []) ∧
    binaryBisectionProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryBisectionProgram (fuel+extra) input =
      binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat) ∧
    (∀ j, (bitStackRun binaryBisectionProgram j input).tapes 21 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryBisectionProgram j input) ≤
      ns.length+ds.length+ks.length+fuel)) ∧
  (∀ (N D k : ℕ),
    let z := integerDyadicBisection (N : ℤ) D k
    let run := bitStackRun binaryBisectionProgram (binaryBisectionBudget N.bits D.bits k.bits)
      (binaryBisectionInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 6) : ℤ),(binaryLSBValue (run.tapes 7) : ℤ),
      (binaryLSBValue (run.tapes 4) : ℤ)) = (z.low,z.high,z.scale)) ∧
  (∀ (N D k : ℕ), 0 < D →
    let run := bitStackRun binaryBisectionProgram (binaryBisectionBudget N.bits D.bits k.bits)
      (binaryBisectionInput N.bits D.bits k.bits)
    0 < binaryLSBValue (run.tapes 4) ∧
    ((binaryLSBValue (run.tapes 6) : ℚ)/(binaryLSBValue (run.tapes 4) : ℚ),
      (binaryLSBValue (run.tapes 7) : ℚ)/(binaryLSBValue (run.tapes 4) : ℚ)) =
      ((rationalSqrtBracket ((N : ℚ)/(D : ℚ)) k).1,
        (rationalSqrtBracket ((N : ℚ)/(D : ℚ)) k).2.1))

example : G91 := by
  unfold G91
  have h := binary_stack_bisection_execution
  unfold BinaryBisectionPackage BinaryBisectionContract BisectionAllNatConsumer BisectionRationalConsumer at h
  with_reducible exact h

/-- Initial low, scale, clock and both endpoints are all empty. -/
example :
    let x := binaryBisectionInput [true] [false,true] [true,true]
    x.tapes 3 = [] ∧ x.tapes 4 = [] ∧ x.tapes 5 = [] ∧ x.tapes 6 = [] ∧ x.tapes 7 = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Three actual rounds and final high production, on unreduced 2/4. -/
example :
    let run := bitStackRun binaryBisectionProgram
      (binaryBisectionBudget (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits)
      (binaryBisectionInput (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits)
    ((binaryLSBValue (run.tapes 6) : ℤ),(binaryLSBValue (run.tapes 7) : ℤ),
      (binaryLSBValue (run.tapes 4) : ℤ)) = (5,6,8) := by
  have hall := binary_bisection_execution
  unfold BinaryBisectionContract at hall
  have h := (hall (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Four zero low bits are physically normalized by ADD, while high=1 is
produced by the second actual ADD; no endpoint is supplied at input. -/
example :
    let run := bitStackRun binaryBisectionProgram
      (binaryBisectionBudget (0 : ℕ).bits (1 : ℕ).bits (4 : ℕ).bits)
      (binaryBisectionInput (0 : ℕ).bits (1 : ℕ).bits (4 : ℕ).bits)
    run.tapes 6 = [] ∧ run.tapes 7 = [true] ∧ run.tapes 4 = [false,false,false,false,true] := by
  have hall := binary_bisection_execution
  unfold BinaryBisectionContract at hall
  have h := (hall (0 : ℕ).bits (1 : ℕ).bits (4 : ℕ).bits).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Zero rounds still generate scale and high, preserving raw source padding. -/
example :
    let run := bitStackRun binaryBisectionProgram
      (binaryBisectionBudget [false,false] [true,false] [false,false])
      (binaryBisectionInput [false,false] [true,false] [false,false])
    run.tapes 0 = [false,false] ∧ run.tapes 1 = [true,false] ∧ run.tapes 2 = [false,false] ∧
    run.tapes 6 = [] ∧ run.tapes 7 = [true] ∧ run.tapes 4 = [true] := by
  have hall := binary_bisection_execution
  unfold BinaryBisectionContract at hall
  have h := (hall [false,false] [true,false] [false,false]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Integer execution remains total at D=0. Rational semantics do not extend
there: q=0/0 is zero, whereas the raw integer comparison always accepts. -/
example :
    let run := bitStackRun binaryBisectionProgram
      (binaryBisectionBudget (0 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits)
      (binaryBisectionInput (0 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits)
    ((binaryLSBValue (run.tapes 6) : ℤ),(binaryLSBValue (run.tapes 7) : ℤ),
      (binaryLSBValue (run.tapes 4) : ℤ)) = (1,2,2) ∧
      (rationalSqrtBracket ((0 : ℚ)/0) 1).1 = 0 := by
  have hall := binary_bisection_execution
  unfold BinaryBisectionContract at hall
  have h := (hall (0 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits).1
  dsimp only at h ⊢
  rw [h]
  constructor
  · decide
  · norm_num [rationalSqrtBracket]

#print axioms binary_stack_bisection_execution
#print axioms bisection_machine_endpoints
end Qatlib.Tests.LCHSBisection
