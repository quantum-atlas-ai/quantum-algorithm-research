import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicReducedBridge
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

-- G44: Exact frozen theorem types for constant-word Boolean DAGs and threshold shift
private theorem check_boolean_word_lsb_from_nat_and_castSucc :
    ∀ (w n : ℕ) (u : Reg (w + 1)),
      booleanWordLSBValue w (booleanWordLSBFromNat w n) = n % 2 ^ w ∧
        booleanWordLSBValue (w + 1) u =
          booleanWordLSBValue w (fun j => u j.castSucc) +
            (if u (Fin.last w) then 1 else 0) * 2 ^ w ∧
        booleanWordLSBValue w (fun j => u j.castSucc) =
          (booleanWordLSBValue (w + 1) u) % 2 ^ w :=
  boolean_word_lsb_from_nat_and_castSucc

private theorem check_boolean_word_const_dag_value :
    ∀ (w : ℕ) (c : Reg w) (x₀ : Reg 0) (i : Fin w),
      booleanDAGValue (booleanWordConstDAG w c) x₀ ⟨i.val, by omega⟩ = c i :=
  boolean_word_const_dag_value

private theorem check_boolean_dag_const_adder :
    ∀ {M K : ℕ} (base : BooleanDAG M K) (w : ℕ)
      (aWires : Fin w → Fin (M + K)) (c : Reg w) (x : Reg M) (y : Reg (w + 1)),
      let G := booleanDAGConstAdder base w aWires c
      let S := booleanDAGConstAdderSelect M K w aWires
      let aVal : Reg w := fun i => booleanDAGValue base x (aWires i)
      (∀ j : Fin (w + 1), booleanDAGValue G x (S j) = booleanWordAdderResult w aVal c j) ∧
        booleanWordLSBValue (w + 1) (fun j => booleanDAGValue G x (S j)) =
          booleanWordLSBValue w aVal + booleanWordLSBValue w c ∧
        booleanWordLSBValue w (fun j => booleanDAGValue G x (S j.castSucc)) =
          (booleanWordLSBValue w aVal + booleanWordLSBValue w c) % 2 ^ w ∧
        Run (1 : Matrix (Reg (M + ((K + w) + (5 * w + 1)) + (w + 1)))
            (Reg (M + ((K + w) + (5 * w + 1)) + (w + 1))) ℂ)
          (reflectionCompile (booleanDAGSteps G S))
          (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M ((K + w) + (5 * w + 1)) (w + 1) x y)) =
          Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M ((K + w) + (5 * w + 1)) (w + 1) x
            (fun j => y j ^^ booleanWordAdderResult w aVal c j)) ∧
        reflectionLegal (booleanDAGSteps G S) ∧
        (booleanDAGSteps G S).length ≤ 30 * K + 181 * w + 31 ∧
        QueryCount (reflectionCompile (booleanDAGSteps G S)) = 0 ∧
        GateCount (reflectionCompile (booleanDAGSteps G S)) = (booleanDAGSteps G S).length :=
  @boolean_dag_const_adder

private theorem check_q1_threshold_offset_and_twos_complement :
    ∀ (x : ℤ) (b : ℕ),
      -((32 : ℤ) * (2 : ℤ) ^ b) ≤ x →
      x < (32 : ℤ) * (2 : ℤ) ^ b →
      booleanWordLSBValue (b + 6) (q1ThresholdOffsetReg b) = 2 ^ (b + 5) ∧
        (booleanWordLSBValue (b + 6) (q1TwoComplementReg x b) +
          booleanWordLSBValue (b + 6) (q1ThresholdOffsetReg b)) % 2 ^ (b + 6) =
          (q1SignedThresholdNatScan x b).value :=
  q1_threshold_offset_and_twos_complement

private theorem check_q1_threshold_shift_dag_execution :
    ∀ (x : ℤ) (b : ℕ),
      -((32 : ℤ) * (2 : ℤ) ^ b) ≤ x →
      x < (32 : ℤ) * (2 : ℤ) ^ b →
      ∀ (y : Reg (b + 6)),
      let G := q1ThresholdShiftDAG b
      let S := q1ThresholdShiftMSBSelect b
      let xReg := q1TwoComplementReg x b
      let mReg := q1SignedThresholdReg x b
      (fun j : Fin (b + 6) => booleanDAGValue G xReg (S j)) = mReg ∧
        booleanDAGOutput G S xReg (ZeroStr (b + 6)) = mReg ∧
        Run (1 : Matrix (Reg ((b + 6) + ((0 + (b + 6)) + (5 * (b + 6) + 1)) + (b + 6)))
            (Reg ((b + 6) + ((0 + (b + 6)) + (5 * (b + 6) + 1)) + (b + 6))) ℂ)
          (reflectionCompile (booleanDAGSteps G S))
          (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (b + 6) ((0 + (b + 6)) + (5 * (b + 6) + 1)) (b + 6) xReg y)) =
          Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (b + 6) ((0 + (b + 6)) + (5 * (b + 6) + 1)) (b + 6) xReg
            (fun j => y j ^^ mReg j)) ∧
        reflectionLegal (booleanDAGSteps G S) ∧
        (booleanDAGSteps G S).length ≤ 181 * (b + 6) + 30 ∧
        QueryCount (reflectionCompile (booleanDAGSteps G S)) = 0 ∧
        GateCount (reflectionCompile (booleanDAGSteps G S)) = (booleanDAGSteps G S).length :=
  q1_threshold_shift_dag_execution

-- G45: Exact frozen theorem types for reduced and raw dual-load nodal Ritz coordinate bridge
private theorem check_q1_periodic_nodal_and_reduced_ritz_identity :
    ∀ (N : ℕ) [NeZero N],
      q1PeriodicNodalRitz2D N =
        q1PeriodicFrame2D (2 * N) * q1PeriodicRitz2D N *
          (q1PeriodicFrame2D (2 * N))ᴴ ∧
      q1PeriodicReducedRitz2D N =
        q1PeriodicReducedFrame2D (2 * N) * q1PeriodicRitz2D N *
          (q1PeriodicReducedFrame2D (2 * N))ᴴ :=
  q1_periodic_nodal_and_reduced_ritz_identity

private theorem check_q1_periodic_mass_symbol_bounds :
    ∀ (N : ℕ) [NeZero N] (k : Fin N),
      1 / (3 * (N : ℝ)) ≤ q1PeriodicMassSymbol N k ∧
        q1PeriodicMassSymbol N k ≤ 1 / (N : ℝ) ∧
        ‖((Real.sqrt (q1PeriodicMassSymbol N k) : ℂ)⁻¹)‖ ≤
          Real.sqrt 3 * Real.sqrt (N : ℝ) :=
  q1_periodic_mass_symbol_bounds

private theorem check_q1_periodic_frame_2d_norm_bounds :
    ∀ (N : ℕ) [NeZero N],
      ‖q1PeriodicFrame2D N‖ ≤ 3 * (N : ℝ) ∧
        ‖(q1PeriodicFrame2D N)ᴴ‖ ≤ 3 * (N : ℝ) ∧
        ‖q1PeriodicReducedFrame2D N‖ ≤ 3 ∧
        ‖(q1PeriodicReducedFrame2D N)ᴴ‖ ≤ 3 :=
  q1_periodic_frame_2d_norm_bounds

private theorem check_q1_periodic_reduced_and_nodal_ritz_norm_bounds :
    ∀ (N : ℕ) [NeZero N],
      ‖q1PeriodicReducedRitz2D N‖ ≤ 12 * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 ∧
        ‖q1PeriodicNodalRitz2D N‖ ≤ 12 :=
  q1_periodic_reduced_and_nodal_ritz_norm_bounds

private theorem check_q1_periodic_executed_reduced_and_nodal_ritz_error :
    ∀ (N : ℕ) [NeZero N] (B d b : ℕ),
      ‖q1PeriodicExecutedReducedRitz2D N B d b - q1PeriodicReducedRitz2D N‖ ≤
        9 * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) *
          (1 / ((2 * N : ℕ) : ℝ)) ^ 2 ∧
      ‖q1PeriodicExecutedNodalRitz2D N B d b - q1PeriodicNodalRitz2D N‖ ≤
        9 * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) :=
  q1_periodic_executed_reduced_and_nodal_ritz_error

-- Concrete consumer 1: 2-bit `booleanDAGConstAdder` evaluation and `b = 0` threshold shift
private def sampleConst2 : Reg 2 := ![true, true]
private def sampleIn2 : Reg 2 := ![true, false]

section ConcreteThresholdShift
attribute [local irreducible] q1ThresholdShiftDAG q1ThresholdShiftMSBSelect
  q1TwoComplementReg q1SignedThresholdReg

example :
    let G2 := booleanDAGConstAdder (.nil : BooleanDAG 2 0) 2
      (fun i => ⟨i.val, by omega⟩) sampleConst2
    let S2 := booleanDAGConstAdderSelect 2 0 2 (fun i => ⟨i.val, by omega⟩)
    booleanWordLSBValue 3 (fun j => booleanDAGValue G2 sampleIn2 (S2 j)) = 4 ∧
    (bitVecEquiv (0 + 6) (fun j =>
      booleanDAGValue (q1ThresholdShiftDAG 0) (q1TwoComplementReg 0 0)
        (q1ThresholdShiftMSBSelect 0 j))).val = 32 ∧
    (bitVecEquiv (0 + 6) (fun j =>
      booleanDAGValue (q1ThresholdShiftDAG 0) (q1TwoComplementReg (-16) 0)
        (q1ThresholdShiftMSBSelect 0 j))).val = 16 := by
  have hc2 := (boolean_dag_const_adder (.nil : BooleanDAG 2 0) 2
    (fun i => ⟨i.val, by omega⟩) sampleConst2 sampleIn2 (ZeroStr 3)).2.1
  have h0 := (q1_threshold_shift_dag_execution 0 0 (by decide) (by decide) (ZeroStr 6)).1
  have h16 := (q1_threshold_shift_dag_execution (-16) 0 (by decide) (by decide) (ZeroStr 6)).1
  have hT0 := (q1_signed_threshold_scan 0 0 (by decide) (by decide)).2.2.2.2.1
  have hT16 := (q1_signed_threshold_scan (-16) 0 (by decide) (by decide)).2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hc2]; decide
  · rw [h0, hT0]; decide
  · rw [h16, hT16]; decide

end ConcreteThresholdShift

-- Concrete consumer 2: N = 2 reduced and nodal Ritz operator norm bounds
example : ‖q1PeriodicReducedRitz2D 2‖ ≤ (3 / 4 : ℝ) ∧
    ‖q1PeriodicNodalRitz2D 2‖ ≤ 12 := by
  have h := q1_periodic_reduced_and_nodal_ritz_norm_bounds 2
  refine ⟨?_, h.2⟩
  have h1 := h.1
  norm_num at h1 ⊢
  exact h1

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.boolean_word_lsb_from_nat_and_castSucc
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.boolean_word_const_dag_value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.boolean_dag_const_adder
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_threshold_offset_and_twos_complement
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_threshold_shift_dag_execution
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_periodic_nodal_and_reduced_ritz_identity
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_periodic_mass_symbol_bounds
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_periodic_frame_2d_norm_bounds
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_periodic_reduced_and_nodal_ritz_norm_bounds
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_periodic_executed_reduced_and_nodal_ritz_error

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
