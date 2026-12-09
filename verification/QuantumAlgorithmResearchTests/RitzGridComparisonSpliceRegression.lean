import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonSignedBridge
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGSplice
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

-- G42: Exact frozen theorem types for signed-threshold quantum comparison-mean bridge
private theorem check_q1_signed_threshold_scan :
    ∀ (x : ℤ) (b : ℕ),
      -((32 : ℤ) * (2 : ℤ) ^ b) ≤ x →
      x < (32 : ℤ) * (2 : ℤ) ^ b →
      let T := q1SignedThresholdNatScan x b
      T.value = (x + (2 : ℤ) ^ (b + 5)).toNat ∧
        (T.value : ℤ) = x + (2 : ℤ) ^ (b + 5) ∧
        T.value < 2 ^ (b + 6) ∧
        T.value.size ≤ b + 6 ∧
        (bitVecEquiv (b + 6) (q1SignedThresholdReg x b)).val = T.value ∧
        T.charge ≤ 65536 * (b + 8) ^ 2 :=
  q1_signed_threshold_scan

private theorem check_q1_signed_threshold_comparison_value :
    ∀ (x : ℤ) (b : ℕ),
      -((32 : ℤ) * (2 : ℤ) ^ b) ≤ x →
      x < (32 : ℤ) * (2 : ℤ) ^ b →
      let m := q1SignedThresholdReg x b
      let M_corner := (q1ComparisonFrame (b + 6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b + 6)) *
        q1ComparisonFrame (b + 6)
      q1ComparisonValue (b + 6) m = (1 / 32 : ℝ) * ((x : ℝ) / (2 : ℝ) ^ b) ∧
        M_corner m m = ((((1 / 32 : ℝ) * ((x : ℝ) / (2 : ℝ) ^ b)) : ℝ) : ℂ) :=
  q1_signed_threshold_comparison_value

private theorem check_q1_angle_threshold_scan :
    ∀ (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ),
      let q := 2 * N.size + B + 7
      let C := q1AngleAllRitzCorrectionScan N j l B d b
      let T := q1AngleThresholdScan N j l B d b
      let R := q1AngleThresholdRegMatrix N j l B d b
      (∀ i k, T.thresholds i k = (C.entries i k + (2 : ℤ) ^ (b + 5)).toNat) ∧
        (∀ i k, (T.thresholds i k : ℤ) = C.entries i k + (2 : ℤ) ^ (b + 5)) ∧
        (∀ i k, 14 * 2 ^ b ≤ T.thresholds i k ∧ T.thresholds i k ≤ 50 * 2 ^ b) ∧
        (∀ i k, T.thresholds i k < 2 ^ (b + 6)) ∧
        (∀ i k, (T.thresholds i k).size ≤ b + 6) ∧
        (∀ i k, (bitVecEquiv (b + 6) (R i k)).val = T.thresholds i k) ∧
        T.charge ≤ 536870912 * (q + d + b + 8) ^ 3 :=
  q1_angle_threshold_scan

private theorem check_q1_angle_comparison_corner_block_error :
    ∀ (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ),
      let D_corner := q1AngleComparisonCornerBlock N j l B d b
      let D_exec := q1AngleExecutedRitzBlock N j l B d b
      let D_true := q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)
      D_corner = ((1 / 32 : ℝ) : ℂ) • D_exec ∧
        ‖D_corner - ((1 / 32 : ℝ) : ℂ) • D_true‖ ≤
          (1 / 32 : ℝ) * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) ∧
        reflectionLegal (q1ComparisonMeanSteps (b + 6)) ∧
        QueryCount (reflectionCompile (q1ComparisonMeanSteps (b + 6))) = 0 ∧
        GateCount (reflectionCompile (q1ComparisonMeanSteps (b + 6))) =
          16 * (b + 6) ^ 2 + 28 * (b + 6) + 1 ∧
        Qatlib.Concepts.BlockEncoding.BlockEncoding
          (Matrix.diagonal (fun m : Reg (b + 6) => (q1ComparisonValue (b + 6) m : ℂ)))
          (reflectionProgramMatrix (q1ComparisonMeanSteps (b + 6)))
          (q1ComparisonFrame (b + 6)) (q1ComparisonFrame (b + 6)) 1 0 :=
  q1_angle_comparison_corner_block_error

private theorem check_q1_alias_block_comparison_corner_error :
    ∀ (N : ℕ) [NeZero N] (B d b : ℕ),
      q1AliasBlockComparisonCorner N B d b =
        ((1 / 32 : ℝ) : ℂ) • q1AliasBlockExecutedCorrection N B d b ∧
      q1PeriodicComparisonCorner2D N B d b =
        ((1 / 32 : ℝ) : ℂ) • q1PeriodicExecutedRitz2D N B d b ∧
      ‖q1AliasBlockComparisonCorner N B d b -
          ((1 / 32 : ℝ) : ℂ) • q1AliasBlockCorrection N‖ ≤
        (1 / 32 : ℝ) * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) ∧
      ‖q1PeriodicComparisonCorner2D N B d b -
          ((1 / 32 : ℝ) : ℂ) • q1PeriodicRitz2D N‖ ≤
        (1 / 32 : ℝ) * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) *
          (1 / ((2 * N : ℕ) : ℝ)) ^ 2 :=
  q1_alias_block_comparison_corner_error

-- G43: Exact frozen theorem types for shared Boolean-DAG splicing and ripple-adder composition
private theorem check_boolean_node_splice_value :
    ∀ (M K m k : ℕ) (inp : Fin m → Fin (M + K))
      (node : BooleanNode (m + k)) (E : Reg (M + (K + k))),
      booleanNodeValue (booleanNodeSplice M K m k inp node) E =
        booleanNodeValue node (fun w => E (booleanDAGSpliceWire M K m k inp w)) :=
  boolean_node_splice_value

private theorem check_boolean_dag_splice_old :
    ∀ {M K m n : ℕ} (base : BooleanDAG M K)
      (inp : Fin m → Fin (M + K)) (g : BooleanDAG m n) (x : Reg M) (i : Fin (M + K)),
      booleanDAGValue (booleanDAGSplice base inp g) x
        ⟨i.val, by have := i.isLt; omega⟩ =
        booleanDAGValue base x i :=
  @boolean_dag_splice_old

private theorem check_boolean_dag_splice_value :
    ∀ {M K m n : ℕ} (base : BooleanDAG M K)
      (inp : Fin m → Fin (M + K)) (g : BooleanDAG m n) (x : Reg M),
      (∀ w : Fin (m + n),
        booleanDAGValue (booleanDAGSplice base inp g) x
          (booleanDAGSpliceWire M K m n inp w) =
          booleanDAGValue g (fun r => booleanDAGValue base x (inp r)) w) ∧
      (∀ (o : ℕ) (sel : Fin o → Fin (m + n)) (j : Fin o),
        booleanDAGValue (booleanDAGSplice base inp g) x
          (booleanDAGSpliceSelect M K m n o inp sel j) =
          booleanDAGValue g (fun r => booleanDAGValue base x (inp r)) (sel j)) :=
  @boolean_dag_splice_value

private theorem check_boolean_dag_splice_execution :
    ∀ {M K m n o : ℕ} (base : BooleanDAG M K)
      (inp : Fin m → Fin (M + K)) (g : BooleanDAG m n) (sel : Fin o → Fin (m + n))
      (x : Reg M) (y : Reg o),
      let G := booleanDAGSplice base inp g
      let S := booleanDAGSpliceSelect M K m n o inp sel
      let x_sub : Reg m := fun r => booleanDAGValue base x (inp r)
      booleanDAGOutput G S x y = booleanDAGOutput g sel x_sub y ∧
        Run (1 : Matrix (Reg (M + (K + n) + o)) (Reg (M + (K + n) + o)) ℂ)
          (reflectionCompile (booleanDAGSteps G S))
          (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M (K + n) o x y)) =
          Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M (K + n) o x (booleanDAGOutput g sel x_sub y)) ∧
        reflectionLegal (booleanDAGSteps G S) ∧
        (booleanDAGSteps G S).length ≤ 30 * (K + n) + o ∧
        QueryCount (reflectionCompile (booleanDAGSteps G S)) = 0 ∧
        GateCount (reflectionCompile (booleanDAGSteps G S)) = (booleanDAGSteps G S).length :=
  @boolean_dag_splice_execution

private theorem check_boolean_dag_splice_adder :
    ∀ {M K : ℕ} (base : BooleanDAG M K) (w : ℕ)
      (aWires bWires : Fin w → Fin (M + K)) (x : Reg M) (y : Reg (w + 1)),
      let G := booleanDAGSpliceAdder base w aWires bWires
      let S := booleanDAGSpliceAdderSelect M K w aWires bWires
      let aVal : Reg w := fun i => booleanDAGValue base x (aWires i)
      let bVal : Reg w := fun i => booleanDAGValue base x (bWires i)
      (∀ j : Fin (w + 1), booleanDAGValue G x (S j) = booleanWordAdderResult w aVal bVal j) ∧
        booleanWordLSBValue (w + 1) (fun j => booleanDAGValue G x (S j)) =
          booleanWordLSBValue w aVal + booleanWordLSBValue w bVal ∧
        Run (1 : Matrix (Reg (M + (K + (5 * w + 1)) + (w + 1)))
            (Reg (M + (K + (5 * w + 1)) + (w + 1))) ℂ)
          (reflectionCompile (booleanDAGSteps G S))
          (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M (K + (5 * w + 1)) (w + 1) x y)) =
          Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M (K + (5 * w + 1)) (w + 1) x
            (fun j => y j ^^ booleanWordAdderResult w aVal bVal j)) ∧
        reflectionLegal (booleanDAGSteps G S) ∧
        (booleanDAGSteps G S).length ≤ 30 * K + 151 * w + 31 ∧
        QueryCount (reflectionCompile (booleanDAGSteps G S)) = 0 ∧
        GateCount (reflectionCompile (booleanDAGSteps G S)) = (booleanDAGSteps G S).length :=
  @boolean_dag_splice_adder

-- Concrete consumer 1: signed threshold shift and comparison value at b = 3
example : (q1SignedThresholdNatScan 0 3).value = 256 ∧
    (q1SignedThresholdNatScan (-16) 3).value = 240 ∧
    q1ComparisonValue 9 (q1SignedThresholdReg 0 3) = 0 ∧
    q1ComparisonValue 9 (q1SignedThresholdReg (-16) 3) = -(1 / 16 : ℝ) := by
  have h0 := (q1_signed_threshold_comparison_value 0 3 (by decide) (by decide)).1
  have h16 := (q1_signed_threshold_comparison_value (-16) 3 (by decide) (by decide)).1
  refine ⟨by decide, by decide, ?_, ?_⟩
  · norm_num at h0 ⊢; exact h0
  · norm_num at h16 ⊢; exact h16

-- Concrete consumer 2: zero-mode threshold scan at b = 5 on 4x4 coarse grid
example : (q1AngleThresholdScan 4 0 0 0 0 5).thresholds (0, 0) (0, 0) = 1024 ∧
    (q1AngleThresholdScan 4 0 0 0 0 5).thresholds (0, 1) (0, 1) = 1026 ∧
    (q1AngleThresholdScan 4 0 0 0 0 5).thresholds (1, 1) (1, 1) = 1025 := by
  decide

-- Concrete consumer 3: spliced 2-bit ripple adder on a non-empty base DAG (M = 4, K = 1)
private def sampleBaseDAG : BooleanDAG 4 1 :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.xor ⟨0, by decide⟩ ⟨1, by decide⟩)

private def sampleAWires : Fin 2 → Fin (4 + 1) := ![⟨0, by decide⟩, ⟨4, by decide⟩]
private def sampleBWires : Fin 2 → Fin (4 + 1) := ![⟨2, by decide⟩, ⟨3, by decide⟩]
private def sampleInput : Reg 4 := ![true, false, false, true]

example :
    let G := booleanDAGSpliceAdder sampleBaseDAG 2 sampleAWires sampleBWires
    let S := booleanDAGSpliceAdderSelect 4 1 2 sampleAWires sampleBWires
    booleanDAGValue G sampleInput ⟨4, by decide⟩ = true ∧
      booleanWordLSBValue 3 (fun j => booleanDAGValue G sampleInput (S j)) = 5 := by
  dsimp only
  have hold := boolean_dag_splice_old sampleBaseDAG
    (booleanDAGAdderWireMap 2 sampleAWires sampleBWires) (booleanWordAdderDAG 2)
    sampleInput ⟨4, by decide⟩
  have hadd := (boolean_dag_splice_adder sampleBaseDAG 2
    sampleAWires sampleBWires sampleInput (ZeroStr 3)).2.1
  constructor
  · change booleanDAGValue (booleanDAGSplice sampleBaseDAG
      (booleanDAGAdderWireMap 2 sampleAWires sampleBWires) (booleanWordAdderDAG 2))
      sampleInput ⟨4, by decide⟩ = true
    rw [hold]
    decide
  · rw [hadd]
    decide

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_signed_threshold_scan
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_signed_threshold_comparison_value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_threshold_scan
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_comparison_corner_block_error
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_alias_block_comparison_corner_error
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.boolean_node_splice_value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.boolean_dag_splice_old
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.boolean_dag_splice_value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.boolean_dag_splice_execution
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.boolean_dag_splice_adder

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
