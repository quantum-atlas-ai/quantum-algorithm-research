import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeEntry
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThreshold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

-- Consumers of the original new-node real block and its actual entry producer.
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_nodal_new_node_entry_word :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2),
  let s := q1NodalNewNodeEntryScaleBits p
  let R := q1NodalNewNodeEntryInteger N p j l e f
  (-(18*(2 : ℤ)^s) ≤ R ∧ R ≤ 18*(2 : ℤ)^s) ∧
    q1NodalNewNodeEntryResult N p (q1FrequencyRitzInput N j l e f) =
      q1SignedThresholdWord s R :=
  q1_nodal_new_node_entry_word

private theorem check_q1_nodal_new_node_entry_signal_error :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2),
  ‖(32 : ℂ) * (q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
      (q1NodalNewNodeEntryResult N p (q1FrequencyRitzInput N j l e f)) : ℂ) -
      (q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f : ℂ)‖ ≤
    1/(2 : ℝ)^(p+4) :=
  q1_nodal_new_node_entry_signal_error

private theorem check_q1_nodal_new_node_entry_resources :
  ∀ (N p : ℕ),
  let P := q1NodalNewNodeEntryProgram N p
  let C := q1NodalNewNodeEntryNodeBound N p
  let m := q1NodalNewNodeEntryThresholdBits p
  let gs := booleanDAGSteps P.graph P.output
  let q := q1NodalNewNodeEntryPrecision N p
  let s := q1NodalNewNodeEntryScaleBits p
  let E := q1NodalNewNodeEntryExpr q s
  booleanSignedExprSize E ≤ 512 ∧
    booleanSignedExprWidth (q+1) E ≤ 1024*(q+s+1) ∧
    booleanSignedExprBudget (q+1) E ≤
      64*booleanSignedExprSize E*(booleanSignedExprWidth (q+1) E+1)^2 ∧
    P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+m ∧
    QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length ∧
    q1FrequencyRitzInputWidth N.size+P.nodes+m ≤ q1FrequencyRitzInputWidth N.size+C+m :=
  q1_nodal_new_node_entry_resources

-- Keep the actual physical DAG opaque when consuming its public endpoints.
attribute [local irreducible] q1NodalNewNodeEntryProgram q1NodalNewNodeEntryFullProgram
  q1NodalNewNodeEntryResult q1AngleCosineNumerator q1CosWordProgram

example (q s : ℕ) : booleanSignedExprSize (q1NodalNewNodeEntryExpr q s)=210 := rfl
example : q1NodalNewNodeEntryPrecision 1 0=20 := rfl
example : q1NodalNewNodeEntryThresholdBits 0=14 := rfl

-- Actual signed-expression boundaries: asymmetric 01/10, a negative nonintegral floor,
-- coarsezero nonconstant detail rows, and padded f00.
example : booleanSignedExprEval (![-1,1,0,0,0,1,0] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryQuotientExpr 1 8)=104 := by decide
example : booleanSignedExprEval (![-1,1,0,0,1,0,0] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryQuotientExpr 1 8)=152 := by decide
example : booleanSignedExprEval (![-3,-3,0,1,0,1,0] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryQuotientExpr 2 8)= -114 := by decide
example : booleanSignedExprEval (![-3,-3,0,1,0,1,0] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryExpr 2 8)=8078 := by decide
example : booleanSignedExprEval (![4,4,0,0,0,1,1] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryQuotientExpr 2 8)=0 := by decide
example : booleanSignedExprEval (![4,4,0,1,0,1,1] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryQuotientExpr 2 8)= -128 := by decide
example : booleanSignedExprEval (![4,4,1,0,1,0,1] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryQuotientExpr 2 8)= -128 := by decide
example : booleanSignedExprEval (![4,4,1,1,1,1,1] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryQuotientExpr 2 8)=128 := by decide
example : booleanSignedExprEval (![-3,-3,0,1,0,0,0] : Fin 7 → ℤ)
    (q1NodalNewNodeEntryQuotientExpr 2 8)=0 := by decide

private theorem nn_integer_detail01 : q1NodalNewNodeEntryInteger 1 0 0 0 (0,1) (0,1)= -128 := by
  simp [q1NodalNewNodeEntryInteger,q1NodalNewNodeEntryScaleBits,
    q1NodalNewNodeEntryQuotientExpr,q1NodalNewNodeExprNumerator,
    q1NodalNewNodeExprDenominator,q1NodalNewNodeExprSelect,q1NodalNewNodeExprP,
    q1NodalNewNodeExprZeroP,q1NodalNewNodeExprOneMinus,q1NodalNewNodeExprSub,
    q1NodalNewNodeExprG,q1NodalNewNodeExprA,q1NodalNewNodeExprThree,
    q1NodalNewNodeExprV,q1NodalNewNodeExprCosSign,q1NodalNewNodeExprT,
    q1NodalNewNodeExprActive,q1NodalNewNodeExprParitySign,q1NodalNewNodeExprNonconstantRow,
    booleanSignedExprEval,booleanSignedRatio,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]

private theorem nn_integer_detail10 : q1NodalNewNodeEntryInteger 1 0 0 0 (1,0) (1,0)= -128 := by
  simp [q1NodalNewNodeEntryInteger,q1NodalNewNodeEntryScaleBits,
    q1NodalNewNodeEntryQuotientExpr,q1NodalNewNodeExprNumerator,
    q1NodalNewNodeExprDenominator,q1NodalNewNodeExprSelect,q1NodalNewNodeExprP,
    q1NodalNewNodeExprZeroP,q1NodalNewNodeExprOneMinus,q1NodalNewNodeExprSub,
    q1NodalNewNodeExprG,q1NodalNewNodeExprA,q1NodalNewNodeExprThree,
    q1NodalNewNodeExprV,q1NodalNewNodeExprCosSign,q1NodalNewNodeExprT,
    q1NodalNewNodeExprActive,q1NodalNewNodeExprParitySign,q1NodalNewNodeExprNonconstantRow,
    booleanSignedExprEval,booleanSignedRatio,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]

private theorem nn_integer_detail11 : q1NodalNewNodeEntryInteger 1 0 0 0 (1,1) (1,1)=128 := by
  simp [q1NodalNewNodeEntryInteger,q1NodalNewNodeEntryScaleBits,
    q1NodalNewNodeEntryQuotientExpr,q1NodalNewNodeExprNumerator,
    q1NodalNewNodeExprDenominator,q1NodalNewNodeExprSelect,q1NodalNewNodeExprP,
    q1NodalNewNodeExprZeroP,q1NodalNewNodeExprOneMinus,q1NodalNewNodeExprSub,
    q1NodalNewNodeExprG,q1NodalNewNodeExprA,q1NodalNewNodeExprThree,
    q1NodalNewNodeExprV,q1NodalNewNodeExprCosSign,q1NodalNewNodeExprT,
    q1NodalNewNodeExprActive,q1NodalNewNodeExprParitySign,q1NodalNewNodeExprNonconstantRow,
    booleanSignedExprEval,booleanSignedRatio,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]

private theorem nn_integer_row00 : q1NodalNewNodeEntryInteger 1 0 0 0 (0,0) (0,1)=0 := by
  simp [q1NodalNewNodeEntryInteger,q1NodalNewNodeEntryScaleBits,
    q1NodalNewNodeEntryQuotientExpr,q1NodalNewNodeExprNumerator,
    q1NodalNewNodeExprDenominator,q1NodalNewNodeExprSelect,q1NodalNewNodeExprP,
    q1NodalNewNodeExprZeroP,q1NodalNewNodeExprOneMinus,q1NodalNewNodeExprSub,
    q1NodalNewNodeExprG,q1NodalNewNodeExprA,q1NodalNewNodeExprThree,
    q1NodalNewNodeExprV,q1NodalNewNodeExprCosSign,q1NodalNewNodeExprT,
    q1NodalNewNodeExprActive,q1NodalNewNodeExprParitySign,q1NodalNewNodeExprNonconstantRow,
    booleanSignedExprEval,booleanSignedRatio,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]

private theorem nn_integer_column00 : q1NodalNewNodeEntryInteger 1 0 0 0 (1,1) (0,0)=0 := by
  simp [q1NodalNewNodeEntryInteger,q1NodalNewNodeEntryScaleBits,
    q1NodalNewNodeEntryQuotientExpr,q1NodalNewNodeExprNumerator,
    q1NodalNewNodeExprDenominator,q1NodalNewNodeExprSelect,q1NodalNewNodeExprP,
    q1NodalNewNodeExprZeroP,q1NodalNewNodeExprOneMinus,q1NodalNewNodeExprSub,
    q1NodalNewNodeExprG,q1NodalNewNodeExprA,q1NodalNewNodeExprThree,
    q1NodalNewNodeExprV,q1NodalNewNodeExprCosSign,q1NodalNewNodeExprT,
    q1NodalNewNodeExprActive,q1NodalNewNodeExprParitySign,q1NodalNewNodeExprNonconstantRow,
    booleanSignedExprEval,booleanSignedRatio,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]

private theorem nn_actual_mean (N : ℕ) [NeZero N] (p : ℕ)
    (j l : Fin N) (e f : Fin 2 × Fin 2) :
    q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
      (q1NodalNewNodeEntryResult N p (q1FrequencyRitzInput N j l e f))=
      (q1NodalNewNodeEntryInteger N p j l e f:ℝ)/(32*(2:ℝ)^(q1NodalNewNodeEntryScaleBits p)) := by
  have hw := q1_nodal_new_node_entry_word N p j l e f
  dsimp only at hw
  rw [hw.2]
  exact (q1_signed_threshold_mean (q1NodalNewNodeEntryScaleBits p) _ hw.1).1

-- The same actual output word, including the three N=1 nonconstant details.
example : q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (0,1) (0,1))=
    q1SignedThresholdWord 8 (q1NodalNewNodeEntryInteger 1 0 0 0 (0,1) (0,1)) :=
  (q1_nodal_new_node_entry_word 1 0 (0 : Fin 1) 0 (0,1) (0,1)).2
example : q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 0)
    (q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (0,1) (0,1)))=-(1/64:ℝ) := by
  rw [nn_actual_mean,nn_integer_detail01]
  norm_num [q1NodalNewNodeEntryScaleBits]

-- The same actual output word, including the three N=1 nonconstant details.
example : q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (1,0) (1,0))=
    q1SignedThresholdWord 8 (q1NodalNewNodeEntryInteger 1 0 0 0 (1,0) (1,0)) :=
  (q1_nodal_new_node_entry_word 1 0 (0 : Fin 1) 0 (1,0) (1,0)).2
example : q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 0)
    (q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (1,0) (1,0)))=-(1/64:ℝ) := by
  rw [nn_actual_mean,nn_integer_detail10]
  norm_num [q1NodalNewNodeEntryScaleBits]

-- The same actual output word, including the three N=1 nonconstant details.
example : q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (1,1) (1,1))=
    q1SignedThresholdWord 8 (q1NodalNewNodeEntryInteger 1 0 0 0 (1,1) (1,1)) :=
  (q1_nodal_new_node_entry_word 1 0 (0 : Fin 1) 0 (1,1) (1,1)).2
example : q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 0)
    (q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (1,1) (1,1)))=(1/64:ℝ) := by
  rw [nn_actual_mean,nn_integer_detail11]
  norm_num [q1NodalNewNodeEntryScaleBits]

-- The same actual output word, including the three N=1 nonconstant details.
example : q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (0,0) (0,1))=
    q1SignedThresholdWord 8 (q1NodalNewNodeEntryInteger 1 0 0 0 (0,0) (0,1)) :=
  (q1_nodal_new_node_entry_word 1 0 (0 : Fin 1) 0 (0,0) (0,1)).2
example : q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 0)
    (q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (0,0) (0,1)))=(0:ℝ) := by
  rw [nn_actual_mean,nn_integer_row00]
  norm_num [q1NodalNewNodeEntryScaleBits]

-- The same actual output word, including the three N=1 nonconstant details.
example : q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (1,1) (0,0))=
    q1SignedThresholdWord 8 (q1NodalNewNodeEntryInteger 1 0 0 0 (1,1) (0,0)) :=
  (q1_nodal_new_node_entry_word 1 0 (0 : Fin 1) 0 (1,1) (0,0)).2
example : q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 0)
    (q1NodalNewNodeEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (1,1) (0,0)))=(0:ℝ) := by
  rw [nn_actual_mean,nn_integer_column00]
  norm_num [q1NodalNewNodeEntryScaleBits]

private theorem nn_cos3_neg : q1AliasCos 3 (2 : Fin 3)= -(1/2:ℝ) := by
  change Real.cos (Real.pi*2/3)= -(1/2:ℝ)
  rw [show Real.pi*2/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
private theorem nn_cos3_pos : q1AliasCos 3 (1 : Fin 3)=(1/2:ℝ) := by
  norm_num [q1AliasCos,Real.cos_pi_div_three]

private theorem nn_r1_01 : q1NodalNewNodePaddedRationalLiftBlock 1 (0,0) (0,1) (0,1)=-(1/2:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ']

private theorem nn_r1_10 : q1NodalNewNodePaddedRationalLiftBlock 1 (0,0) (1,0) (1,0)=-(1/2:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ']

private theorem nn_r1_11 : q1NodalNewNodePaddedRationalLiftBlock 1 (0,0) (1,1) (1,1)=(1/2:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ']

private theorem nn_r1_row00 : q1NodalNewNodePaddedRationalLiftBlock 1 (0,0) (0,0) (0,1)=(0:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ']

private theorem nn_r1_column00 : q1NodalNewNodePaddedRationalLiftBlock 1 (0,0) (1,1) (0,0)=(0:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ']

private theorem nn_r2_01 : q1NodalNewNodePaddedRationalLiftBlock 2 (1,0) (0,0) (0,1)=(0:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ',q1AliasCos]

private theorem nn_r2_10 : q1NodalNewNodePaddedRationalLiftBlock 2 (1,0) (0,0) (1,0)=(1/2:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ',q1AliasCos]

private theorem nn_r3_01 : q1NodalNewNodePaddedRationalLiftBlock 3 (2,1) (0,0) (0,1)=(13/32:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ',nn_cos3_neg,nn_cos3_pos]

private theorem nn_r3_10 : q1NodalNewNodePaddedRationalLiftBlock 3 (2,1) (0,0) (1,0)=(19/32:ℝ) := by
  norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero',Matrix.cons_val_succ',nn_cos3_neg,nn_cos3_pos]

private theorem nn_actual_error_r2_01 (p : ℕ) :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
      (q1NodalNewNodeEntryResult 2 p (q1FrequencyRitzInput 2 1 0 (0,0) (0,1))):ℂ)-
      ((0:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(p+4) := by
  simpa only [nn_r2_01] using
    q1_nodal_new_node_entry_signal_error 2 p (1:Fin 2) 0 (0,0) (0,1)

private theorem nn_actual_error_r2_10 (p : ℕ) :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
      (q1NodalNewNodeEntryResult 2 p (q1FrequencyRitzInput 2 1 0 (0,0) (1,0))):ℂ)-
      ((1/2:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(p+4) := by
  simpa only [nn_r2_10] using
    q1_nodal_new_node_entry_signal_error 2 p (1:Fin 2) 0 (0,0) (1,0)

private theorem nn_actual_error_r3_01 (p : ℕ) :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
      (q1NodalNewNodeEntryResult 3 p (q1FrequencyRitzInput 3 2 1 (0,0) (0,1))):ℂ)-
      ((13/32:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(p+4) := by
  simpa only [nn_r3_01] using
    q1_nodal_new_node_entry_signal_error 3 p (2:Fin 3) 1 (0,0) (0,1)

private theorem nn_actual_error_r3_10 (p : ℕ) :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
      (q1NodalNewNodeEntryResult 3 p (q1FrequencyRitzInput 3 2 1 (0,0) (1,0))):ℂ)-
      ((19/32:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(p+4) := by
  simpa only [nn_r3_10] using
    q1_nodal_new_node_entry_signal_error 3 p (2:Fin 3) 1 (0,0) (1,0)

example :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 0)
      (q1NodalNewNodeEntryResult 2 0 (q1FrequencyRitzInput 2 1 0 (0,0) (0,1))):ℂ)-
      ((0:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(0+4) := nn_actual_error_r2_01 0

example :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 8)
      (q1NodalNewNodeEntryResult 2 8 (q1FrequencyRitzInput 2 1 0 (0,0) (1,0))):ℂ)-
      ((1/2:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(8+4) := nn_actual_error_r2_10 8

example :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 0)
      (q1NodalNewNodeEntryResult 3 0 (q1FrequencyRitzInput 3 2 1 (0,0) (0,1))):ℂ)-
      ((13/32:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(0+4) := nn_actual_error_r3_01 0

example :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 8)
      (q1NodalNewNodeEntryResult 3 8 (q1FrequencyRitzInput 3 2 1 (0,0) (0,1))):ℂ)-
      ((13/32:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(8+4) := nn_actual_error_r3_01 8

example :
    ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits 12)
      (q1NodalNewNodeEntryResult 3 12 (q1FrequencyRitzInput 3 2 1 (0,0) (1,0))):ℂ)-
      ((19/32:ℝ):ℂ)‖ ≤ 1/(2:ℝ)^(12+4) := nn_actual_error_r3_10 12

-- Concrete resource consumers use the public proof, never reduction of the actual DAG.
example : (q1NodalNewNodeEntryProgram 1 0).nodes ≤ q1NodalNewNodeEntryNodeBound 1 0 :=
  (q1_nodal_new_node_entry_resources 1 0).2.2.2.1
example : reflectionLegal (booleanDAGSteps (q1NodalNewNodeEntryProgram 3 8).graph
    (q1NodalNewNodeEntryProgram 3 8).output) :=
  (q1_nodal_new_node_entry_resources 3 8).2.2.2.2.1
example : GateCount (reflectionCompile (booleanDAGSteps (q1NodalNewNodeEntryProgram 3 8).graph
      (q1NodalNewNodeEntryProgram 3 8).output))=
    (booleanDAGSteps (q1NodalNewNodeEntryProgram 3 8).graph (q1NodalNewNodeEntryProgram 3 8).output).length :=
  (q1_nodal_new_node_entry_resources 3 8).2.2.2.2.2.2.2.1
example : q1FrequencyRitzInputWidth (Nat.size 3)+(q1NodalNewNodeEntryProgram 3 12).nodes+
      q1NodalNewNodeEntryThresholdBits 12 ≤
    q1FrequencyRitzInputWidth (Nat.size 3)+q1NodalNewNodeEntryNodeBound 3 12+
      q1NodalNewNodeEntryThresholdBits 12 :=
  (q1_nodal_new_node_entry_resources 3 12).2.2.2.2.2.2.2.2

#print axioms q1_nodal_new_node_entry_word
#print axioms q1_nodal_new_node_entry_signal_error
#print axioms q1_nodal_new_node_entry_resources

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
