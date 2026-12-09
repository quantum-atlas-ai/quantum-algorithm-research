import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackWeightPrepare
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The complete frozen G94, original signed/padded sources and actual two
rotation data; no machine configuration or precomputed tail is an input. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
namespace Qatlib.Tests.LCHSWeightPrepare
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Classical

attribute [local instance] weightPrepareStacks_neZero zeroTailPayoffStacks_neZero

def G94 : Prop :=
  (∀ (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool),
    let fuel := binaryWeightPrepareBudget v ks
    let input := binaryWeightPrepareInput sign v ks
    let run := bitStackRun binaryWeightPrepareProgram fuel input
    let a := weightPrepareReference v ks 0
    let b := weightPrepareReference v ks 1
    run = binaryWeightPrepareOutput sign v ks ∧
    run.tapes 0 = sign 0::v 0 ∧ run.tapes 1 = sign 1::v 1 ∧ run.tapes 2 = sign 2::v 2 ∧
    run.tapes 3 = ks ∧ run.tapes 4 = v 0 ∧ run.tapes 5 = v 1 ∧ run.tapes 6 = v 2 ∧
    run.tapes 7 = (weightPrepareTail0 v).bits ∧ run.tapes 8 = (weightPrepareTail1 v).bits ∧
    (∀ i : Fin 32, run.tapes (QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly.reservedPorts weightPrepareFirst i) = a.tapes i) ∧
    (∀ i : Fin 32, run.tapes (QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly.reservedPorts weightPrepareSecond i) = b.tapes i) ∧
    0 < binaryLSBValue (run.tapes 19) ∧ 0 < binaryLSBValue (run.tapes 30) ∧
    (∀ i : Fin 50, 31 ≤ i.val → run.tapes i = []) ∧
    binaryWeightPrepareProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryWeightPrepareProgram (fuel+extra) input = binaryWeightPrepareOutput sign v ks) ∧
    (∀ j, (bitStackRun binaryWeightPrepareProgram j input).tapes 49 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryWeightPrepareProgram j input) ≤
      (v 0).length+(v 1).length+(v 2).length+3+ks.length+fuel)) ∧
  (∀ (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool),
    let k := binaryLSBValue ks
    let w := rationalRescaledWeights (binarySignedValue (sign 0) (v 0) : ℚ)
      (binarySignedValue (sign 1) (v 1) : ℚ) (binarySignedValue (sign 2) (v 2) : ℚ)
    let run := bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v ks)
      (binaryWeightPrepareInput sign v ks)
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS run j
      cs = rationalPayoffCS (rationalWeightRatio w j) k ∧
      rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w k j) ∧
  (∀ (C : Fin 3 → ℤ) (k : ℕ),
    let sign := fun i => decide (C i<0)
    let v := fun i => (C i).natAbs.bits
    let w := rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ)
    let run := bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v k.bits)
      (binaryWeightPrepareInput sign v k.bits)
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS run j
      cs = rationalPayoffCS (rationalWeightRatio w j) k ∧
      rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w k j)


example : G94 := by
  have h := binary_stack_weight_prepare_execution
  dsimp (config := {proj := false}) only [G94,BinaryWeightPreparePackage,
    BinaryWeightPrepareContract,WeightPrepareRawConsumer,WeightPrepareAllIntConsumer] at h ⊢
  with_reducible exact h

/-- Only the three original signed strings and the binary precision are loaded. -/
example (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool) :
    ∀ i : Fin 50, 4 ≤ i.val → (binaryWeightPrepareInput sign v ks).tapes i = [] := by
  intro i hi
  fin_cases i <;> first | rfl | (dsimp only at hi; omega)

private theorem actual_pair (sign : Fin 3 → Bool) (v : Fin 3 → List Bool)
    (ks : List Bool) (j : Fin 2) (expected : ℚ × ℚ)
    (hv : rationalPayoffCS (rationalWeightRatio (rationalRescaledWeights
      (binarySignedValue (sign 0) (v 0) : ℚ) (binarySignedValue (sign 1) (v 1) : ℚ)
      (binarySignedValue (sign 2) (v 2) : ℚ)) j) (binaryLSBValue ks) = expected) :
    weightPrepareReadCS (bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v ks)
      (binaryWeightPrepareInput sign v ks)) j = expected := by
  have h := weight_prepare_machine_data sign v ks j
  with_reducible exact h.1.trans hv

private theorem actual_sources (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool) :
    let run := bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v ks)
      (binaryWeightPrepareInput sign v ks)
    run.tapes 0 = sign 0::v 0 ∧ run.tapes 1 = sign 1::v 1 ∧ run.tapes 2 = sign 2::v 2 ∧
      run.tapes 3 = ks ∧ run.tapes 4 = v 0 ∧ run.tapes 5 = v 1 ∧ run.tapes 6 = v 2 := by
  have h := binary_weight_prepare_execution sign v ks
  with_reducible exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
    h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩

/-- Negative zero and nonempty zero padding are preserved literally. -/
example :
    let sign : Fin 3 → Bool := ![true,false,true]
    let v : Fin 3 → List Bool := ![[false,false],[],[false]]
    let ks := [true,false,false]
    let run := bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v ks)
      (binaryWeightPrepareInput sign v ks)
    run.tapes 0 = [true,false,false] ∧ run.tapes 1 = [false] ∧
      run.tapes 2 = [true,false] ∧ run.tapes 3 = ks ∧ run.tapes 4 = v 0 ∧
      run.tapes 5 = v 1 ∧ run.tapes 6 = v 2 := by
  have h := actual_sources ![true,false,true] ![[false,false],[],[false]] [true,false,false]
  dsimp (config := {proj := false}) only at h ⊢
  generalize hr : bitStackRun binaryWeightPrepareProgram
    (binaryWeightPrepareBudget ![[false,false],[],[false]] [true,false,false])
    (binaryWeightPrepareInput ![true,false,true] ![[false,false],[],[false]] [true,false,false]) = actual at h ⊢
  simpa using h

/-- All-zero weights require no positive-total-mass promise. -/
example : weightPrepareReadCS (bitStackRun binaryWeightPrepareProgram
    (binaryWeightPrepareBudget ![[false,false],[],[false]] [true,false,false])
    (binaryWeightPrepareInput ![true,false,true] ![[false,false],[],[false]] [true,false,false])) 0 = (1,0) := by
  with_reducible exact (actual_pair ![true,false,true] ![[false,false],[],[false]] [true,false,false] 0
    (1,0) (by
      simp [rationalWeightRatio,rationalWeightTail,rationalRescaledWeights,Fin.sum_univ_two,
        binarySignedValue,binaryLSBValue]
      norm_num [rationalPayoffCS,rationalPayoffParameter,rationalSqrtBracket]))

example : weightPrepareReadCS (bitStackRun binaryWeightPrepareProgram
    (binaryWeightPrepareBudget ![[false,false],[],[false]] [true,false,false])
    (binaryWeightPrepareInput ![true,false,true] ![[false,false],[],[false]] [true,false,false])) 1 = (1,0) := by
  with_reducible exact (actual_pair ![true,false,true] ![[false,false],[],[false]] [true,false,false] 1
    (1,0) (by
      simp [rationalWeightRatio,rationalWeightTail,rationalRescaledWeights,Fin.sum_univ_two,
        binarySignedValue,binaryLSBValue]
      norm_num [rationalPayoffCS,rationalPayoffParameter,rationalSqrtBracket]))

/-- |C|=(0,2,1): the two actual ratios use different tails, 2/3 and 1/1. -/
example : weightPrepareReadCS (bitStackRun binaryWeightPrepareProgram
    (binaryWeightPrepareBudget ![[false],[false,true,false],[true,false]] [false,true])
    (binaryWeightPrepareInput ![true,false,true] ![[false],[false,true,false],[true,false]] [false,true])) 0 =
    (3/5,4/5) := by
  with_reducible exact (actual_pair ![true,false,true] ![[false],[false,true,false],[true,false]] [false,true] 0
    (3/5,4/5) (by
      simp [rationalWeightRatio,rationalWeightTail,rationalRescaledWeights,Fin.sum_univ_two,
        binarySignedValue,binaryLSBValue]
      norm_num [rationalPayoffCS,rationalPayoffParameter,rationalSqrtBracket]))

example : weightPrepareReadCS (bitStackRun binaryWeightPrepareProgram
    (binaryWeightPrepareBudget ![[false],[false,true,false],[true,false]] [false,true])
    (binaryWeightPrepareInput ![true,false,true] ![[false],[false,true,false],[true,false]] [false,true])) 1 =
    (7/25,24/25) := by
  with_reducible exact (actual_pair ![true,false,true] ![[false],[false,true,false],[true,false]] [false,true] 1
    (7/25,24/25) (by
      simp [rationalWeightRatio,rationalWeightTail,rationalRescaledWeights,Fin.sum_univ_two,
        binarySignedValue,binaryLSBValue]
      norm_num [rationalPayoffCS,rationalPayoffParameter,rationalSqrtBracket]))

/-- Both produced native matrices are the original all-integer-table matrices. -/
example (C : Fin 3 → ℤ) (k : ℕ) (j : Fin 2) :
    let sign := fun i => decide (C i<0)
    let v := fun i => (C i).natAbs.bits
    let run := bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v k.bits)
      (binaryWeightPrepareInput sign v k.bits)
    let cs := weightPrepareReadCS run j
    rationalThreeLabelRotationData j cs.1 cs.2 =
      rationalThreeLabelGateData (rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ)) k j := by
  have h := weight_prepare_machine_all_int
  dsimp (config := {proj := false}) only [WeightPrepareAllIntConsumer] at h
  with_reducible exact (h C k j).2

end Qatlib.Tests.LCHSWeightPrepare
