import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectEntry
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

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_nodal_direct_entry_word :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2),
  let s := q1NodalDirectEntryScaleBits p
  let R := q1NodalDirectEntryInteger N p j l e f
  (-(18*(2 : ℤ)^s) ≤ R ∧ R ≤ 18*(2 : ℤ)^s) ∧
    q1NodalDirectEntryResult N p (q1FrequencyRitzInput N j l e f) =
      q1SignedThresholdWord s R :=
  q1_nodal_direct_entry_word

private theorem check_q1_nodal_direct_entry_signal_error :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2),
  ‖(32 : ℂ) * (q1ComparisonValue (q1NodalDirectEntryThresholdBits p)
      (q1NodalDirectEntryResult N p (q1FrequencyRitzInput N j l e f)) : ℂ) -
      q1NodalRationalRitzBlock N (j,l) e f‖ ≤ 1/(2 : ℝ)^(p+4) :=
  q1_nodal_direct_entry_signal_error

private theorem check_q1_nodal_direct_entry_resources :
  ∀ (N p : ℕ),
  let P := q1NodalDirectEntryProgram N p
  let C := q1NodalDirectEntryNodeBound N p
  let m := q1NodalDirectEntryThresholdBits p
  let gs := booleanDAGSteps P.graph P.output
  let q := q1NodalDirectEntryPrecision N p
  let s := q1NodalDirectEntryScaleBits p
  let E := q1NodalDirectEntryExpr q s
  booleanSignedExprSize E ≤ 512 ∧
    booleanSignedExprWidth (q+1) E ≤ 1024*(q+s+1) ∧
    booleanSignedExprBudget (q+1) E ≤
      64*booleanSignedExprSize E*(booleanSignedExprWidth (q+1) E+1)^2 ∧
    P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+m ∧
    QueryCount (reflectionCompile gs) = 0 ∧
    GateCount (reflectionCompile gs) = gs.length ∧
    q1FrequencyRitzInputWidth N.size+P.nodes+m ≤
      q1FrequencyRitzInputWidth N.size+C+m :=
  q1_nodal_direct_entry_resources

example (q s : ℕ) : booleanSignedExprSize (q1NodalDirectEntryExpr q s)=282 := rfl
example : q1NodalDirectEntryPrecision 1 0=20 := rfl
example : q1NodalDirectEntryThresholdBits 0=14 := rfl
example : booleanSignedExprEval ![-4,4,0,0,1,0,0]
    (q1NodalDirectEntryQuotientExpr 3 8)= -36 := by decide
-- Negative nonintegral value must use floor, not truncation toward zero.
example : booleanSignedExprEval ![-4,4,0,0,1,0,0]
    (q1NodalDirectEntryQuotientExpr 3 0)= -1 := by decide
example : booleanSignedExprEval ![-4,4,0,0,1,0,0]
    (q1NodalDirectEntryExpr 3 8)=8156 := by decide
-- Exact joint-zero branch remains safe even though the unused rational G is zero.
example : booleanSignedExprEval ![8,8,1,1,1,1,1]
    (q1NodalDirectEntryQuotientExpr 3 8)=96 := by decide
example : booleanSignedExprEval ![8,8,0,0,1,0,1]
    (q1NodalDirectEntryQuotientExpr 3 8)=0 := by decide

attribute [local irreducible] q1AngleCosineNumerator
private theorem direct_entry_zero_last : q1NodalDirectEntryInteger 1 0 0 0 (1,1) (1,1) = 96 := by
  simp [q1NodalDirectEntryInteger, q1NodalDirectEntryScaleBits,
    q1NodalDirectEntryQuotientExpr, booleanSignedExprEval, booleanSignedRatio,
    q1NodalDirectExprSub, q1NodalDirectExprThree, q1NodalDirectExprTwentyFour, q1NodalDirectExprSign, q1NodalDirectExprX, q1NodalDirectExprY, q1NodalDirectExprEqBit, q1NodalDirectExprDelta, q1NodalDirectExprM, q1NodalDirectExprV, q1NodalDirectExprA, q1NodalDirectExprG, q1NodalDirectExprP, q1NodalDirectExprZeroP, q1NodalDirectExprSelect, q1NodalDirectExprNumerator, q1NodalDirectExprDenominator]

private theorem direct_entry_zero_first : q1NodalDirectEntryInteger 1 0 0 0 (0,0) (0,0) = 0 := by
  simp [q1NodalDirectEntryInteger, q1NodalDirectEntryScaleBits,
    q1NodalDirectEntryQuotientExpr, booleanSignedExprEval, booleanSignedRatio,
    q1NodalDirectExprSub, q1NodalDirectExprThree, q1NodalDirectExprTwentyFour, q1NodalDirectExprSign, q1NodalDirectExprX, q1NodalDirectExprY, q1NodalDirectExprEqBit, q1NodalDirectExprDelta, q1NodalDirectExprM, q1NodalDirectExprV, q1NodalDirectExprA, q1NodalDirectExprG, q1NodalDirectExprP, q1NodalDirectExprZeroP, q1NodalDirectExprSelect, q1NodalDirectExprNumerator, q1NodalDirectExprDenominator]

private theorem direct_entry_zero_mixed : q1NodalDirectEntryInteger 1 0 0 0 (0,0) (1,0) = 0 := by
  simp [q1NodalDirectEntryInteger, q1NodalDirectEntryScaleBits,
    q1NodalDirectEntryQuotientExpr, booleanSignedExprEval, booleanSignedRatio,
    q1NodalDirectExprSub, q1NodalDirectExprThree, q1NodalDirectExprTwentyFour, q1NodalDirectExprSign, q1NodalDirectExprX, q1NodalDirectExprY, q1NodalDirectExprEqBit, q1NodalDirectExprDelta, q1NodalDirectExprM, q1NodalDirectExprV, q1NodalDirectExprA, q1NodalDirectExprG, q1NodalDirectExprP, q1NodalDirectExprZeroP, q1NodalDirectExprSelect, q1NodalDirectExprNumerator, q1NodalDirectExprDenominator]

private theorem direct_entry_zero_detail : q1NodalDirectEntryInteger 1 0 0 0 (1,0) (1,0) = 64 := by
  simp [q1NodalDirectEntryInteger, q1NodalDirectEntryScaleBits,
    q1NodalDirectEntryQuotientExpr, booleanSignedExprEval, booleanSignedRatio,
    q1NodalDirectExprSub, q1NodalDirectExprThree, q1NodalDirectExprTwentyFour, q1NodalDirectExprSign, q1NodalDirectExprX, q1NodalDirectExprY, q1NodalDirectExprEqBit, q1NodalDirectExprDelta, q1NodalDirectExprM, q1NodalDirectExprV, q1NodalDirectExprA, q1NodalDirectExprG, q1NodalDirectExprP, q1NodalDirectExprZeroP, q1NodalDirectExprSelect, q1NodalDirectExprNumerator, q1NodalDirectExprDenominator]

example : q1ComparisonValue (q1NodalDirectEntryThresholdBits 0)
    (q1NodalDirectEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (1,1) (1,1))) = (3/256 : ℝ) := by
  have hw := q1_nodal_direct_entry_word 1 0 (0 : Fin 1) 0 (1,1) (1,1)
  rw [hw.2]
  change q1ComparisonValue (q1NodalDirectEntryScaleBits 0+6)
    (q1SignedThresholdWord (q1NodalDirectEntryScaleBits 0)
      (q1NodalDirectEntryInteger 1 0 0 0 (1,1) (1,1))) = _
  rw [(q1_signed_threshold_mean _ _ hw.1).1, direct_entry_zero_last]
  norm_num [q1NodalDirectEntryScaleBits]

example : q1ComparisonValue (q1NodalDirectEntryThresholdBits 0)
    (q1NodalDirectEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (0,0) (0,0))) = 0 := by
  have hw := q1_nodal_direct_entry_word 1 0 (0 : Fin 1) 0 (0,0) (0,0)
  rw [hw.2]
  change q1ComparisonValue (q1NodalDirectEntryScaleBits 0+6)
    (q1SignedThresholdWord (q1NodalDirectEntryScaleBits 0)
      (q1NodalDirectEntryInteger 1 0 0 0 (0,0) (0,0))) = _
  rw [(q1_signed_threshold_mean _ _ hw.1).1, direct_entry_zero_first]
  norm_num [q1NodalDirectEntryScaleBits]

example : q1ComparisonValue (q1NodalDirectEntryThresholdBits 0)
    (q1NodalDirectEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (0,0) (1,0))) = 0 := by
  have hw := q1_nodal_direct_entry_word 1 0 (0 : Fin 1) 0 (0,0) (1,0)
  rw [hw.2]
  change q1ComparisonValue (q1NodalDirectEntryScaleBits 0+6)
    (q1SignedThresholdWord (q1NodalDirectEntryScaleBits 0)
      (q1NodalDirectEntryInteger 1 0 0 0 (0,0) (1,0))) = _
  rw [(q1_signed_threshold_mean _ _ hw.1).1, direct_entry_zero_mixed]
  norm_num [q1NodalDirectEntryScaleBits]

example : q1ComparisonValue (q1NodalDirectEntryThresholdBits 0)
    (q1NodalDirectEntryResult 1 0 (q1FrequencyRitzInput 1 0 0 (1,0) (1,0))) = (1/128 : ℝ) := by
  have hw := q1_nodal_direct_entry_word 1 0 (0 : Fin 1) 0 (1,0) (1,0)
  rw [hw.2]
  change q1ComparisonValue (q1NodalDirectEntryScaleBits 0+6)
    (q1SignedThresholdWord (q1NodalDirectEntryScaleBits 0)
      (q1NodalDirectEntryInteger 1 0 0 0 (1,0) (1,0))) = _
  rw [(q1_signed_threshold_mean _ _ hw.1).1, direct_entry_zero_detail]
  norm_num [q1NodalDirectEntryScaleBits]

private theorem nodal_cos3_neg : q1AliasCos 3 (2 : Fin 3) = -(1/2 : ℝ) := by
  change Real.cos (Real.pi*2/3) = -(1/2 : ℝ)
  rw [show Real.pi*2/3 = Real.pi-Real.pi/3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem nodal_cos3_pos : q1AliasCos 3 (1 : Fin 3) = (1/2 : ℝ) := by
  norm_num [q1AliasCos, Real.cos_pi_div_three]

-- Negative signed cosine and two different nonzero coarse frequencies.
private theorem nodal_block3_offdiag : q1NodalRationalRitzBlock 3 (2,1) (0,0) (1,0) = -(9/64 : ℂ) := by
  norm_num [q1NodalRationalRitzBlock, q1NodalAliasV, q1NodalSignedCos,
    q1NodalAliasG, nodal_cos3_neg, nodal_cos3_pos, Matrix.diagonal]

example : q1NodalRationalRitzBlock 3 (2,1) (0,0) (0,0) = (55/192 : ℂ) := by
  norm_num [q1NodalRationalRitzBlock, q1NodalAliasV, q1NodalSignedCos,
    q1NodalAliasMu, q1NodalAliasG, nodal_cos3_neg, nodal_cos3_pos, Matrix.diagonal]

-- The N=2 nonzero block has genuine alias mixing.
private theorem nodal_block2_offdiag : q1NodalRationalRitzBlock 2 (1,0) (0,0) (1,0) = -(1/4 : ℂ) := by
  norm_num [q1NodalRationalRitzBlock, q1NodalAliasV, q1NodalSignedCos,
    q1NodalAliasG, q1AliasCos, Matrix.diagonal]


-- These are bounds for the same actual frequency-input DAG, with the target
-- evaluated at genuinely mixing original blocks, including negative cosine.
example : ‖(32 : ℂ) * (q1ComparisonValue (q1NodalDirectEntryThresholdBits 0)
    (q1NodalDirectEntryResult 3 0 (q1FrequencyRitzInput 3 2 1 (0,0) (1,0))) : ℂ) -
      (-(9/64 : ℂ))‖ ≤ 1/(2 : ℝ)^(0+4) := by
  simpa only [nodal_block3_offdiag] using
    q1_nodal_direct_entry_signal_error 3 0 (2 : Fin 3) 1 (0,0) (1,0)
example : ‖(32 : ℂ) * (q1ComparisonValue (q1NodalDirectEntryThresholdBits 0)
    (q1NodalDirectEntryResult 2 0 (q1FrequencyRitzInput 2 1 0 (0,0) (1,0))) : ℂ) -
      (-(1/4 : ℂ))‖ ≤ 1/(2 : ℝ)^(0+4) := by
  simpa only [nodal_block2_offdiag] using
    q1_nodal_direct_entry_signal_error 2 0 (1 : Fin 2) 0 (0,0) (1,0)

#print axioms q1_nodal_direct_entry_word
#print axioms q1_nodal_direct_entry_signal_error
#print axioms q1_nodal_direct_entry_resources

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
