import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CircuitQuotient
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped Classical BigOperators
set_option autoImplicit false

example (w n : ℕ) :
    booleanWordLSBValue w (booleanWordEncode w n) = n % 2^w :=
  boolean_word_encode_value w n

example (w n : ℕ) (hn : n.size ≤ w) :
    booleanWordLSBValue w (booleanWordEncode w n) = n :=
  boolean_word_encode_exact w n hn

example (w : ℕ) (z : ℤ) (hz : z.natAbs.size ≤ w) :
    booleanWordSignedValue w (booleanWordEncode w z.natAbs) (decide (z < 0)) = z :=
  boolean_signed_word_encode_exact w z hz

example (w : ℕ) (z : ℤ) (D : ℕ)
    (hz : z.natAbs.size ≤ w) (hD : D.size ≤ w) :
    booleanWordEncodedSignedDivValue w z D = z / (D : ℤ) :=
  boolean_encoded_signed_div_value w z D hz hD

#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_word_encode_value
#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_word_encode_exact
#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_signed_word_encode_exact
#print axioms QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.boolean_encoded_signed_div_value

example (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (d b L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    (q1CorrectionDivisionDivisor K d).size ≤ d+2*L_K+2 ∧
      ∀ i k, (q1CorrectionDivisionNumerator L W b i k).natAbs.size ≤ b+2*L_K+L_W+5 :=
  q1_correction_division_operand_bits K L W d b L_K L_W hK hL hW

example (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (d b L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    ∀ i k, q1CorrectionQuotientKernel (b+d+2*L_K+L_W+8) K L W d b i k =
      (q1IntegerRitzCorrectionScan K L W d b).entries i k :=
  q1_correction_quotient_kernel K L W d b L_K L_W hK hL hW

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleQuotientWidth N B d b
    let v := q1AngleQuotientOperands N j l B d b i k
    let p := booleanWordSignedDivProgram w
    let gs := booleanDAGSteps p.graph p.output
    v.1.natAbs.size ≤ w ∧ v.2.size ≤ w ∧
      q1AngleQuotientKernel N j l B d b i k =
        (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k ∧
      reflectionLegal gs ∧ gs.length ≤ 600*w^2+511*w+303 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      (2*w+1)+p.nodes+(w+3) ≤ 20*w^2+20*w+14 :=
  q1_angle_retained_quotient_kernel N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_correction_division_operand_bits
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_correction_quotient_kernel
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_retained_quotient_kernel

example : booleanWordLSBValue 0 (booleanWordEncode 0 0) = 0 :=
  boolean_word_encode_exact 0 0 (by decide)

example : booleanWordLSBValue 3 (booleanWordEncode 3 7) = 7 :=
  boolean_word_encode_exact 3 7 (by decide)

-- Outside the proved size domain the total representation visibly wraps.
example : booleanWordLSBValue 3 (booleanWordEncode 3 8) = 0 := by
  simpa using boolean_word_encode_value 3 8

example : booleanWordSignedValue 3 (booleanWordEncode 3 (-7 : ℤ).natAbs) (decide ((-7 : ℤ) < 0)) = -7 :=
  boolean_signed_word_encode_exact 3 (-7) (by decide)

example : booleanWordEncodedSignedDivValue 3 (-5) 2 = -3 := by
  have h := boolean_encoded_signed_div_value 3 (-5) 2 (by decide) (by decide)
  norm_num at h
  exact h

example : booleanWordEncodedSignedDivValue 3 (-5) 0 = 0 := by
  simpa using boolean_encoded_signed_div_value 3 (-5) 0 (by decide) (by decide)

example : booleanWordEncodedSignedDivValue 0 0 0 = 0 := by
  simpa using boolean_encoded_signed_div_value 0 0 0 (by decide) (by decide)

private def quotientMixedLift : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun i m =>
  if m=0 then if i=(1,0) then -1 else 1 else 0

private theorem quotientMixedLift_bits : ∀ i m, (quotientMixedLift i m).natAbs.size ≤ 2 := by
  intro i m
  simp only [quotientMixedLift]
  split_ifs <;> decide

private theorem quotientIdentity_bits : ∀ m n : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℤ) m n).natAbs.size ≤ 1 := by
  intro m n
  simp only [Matrix.one_apply]
  split_ifs <;> decide

-- A genuinely negative nonintegral Ritz correction operand: -1 / 4 rounds to -1.
example : q1CorrectionQuotientKernel 13 2 quotientMixedLift 1 0 0 (0,0) (1,0) = -1 := by
  have h := q1_correction_quotient_kernel 2 quotientMixedLift 1 0 0 2 1
    (by decide) quotientMixedLift_bits quotientIdentity_bits (0,0) (1,0)
  have hv := q1_integer_ritz_correction_value 2 quotientMixedLift 1 0 0
  have he : (q1IntegerRitzCorrectionScan 2 quotientMixedLift 1 0 0).entries (0,0) (1,0) = -1 := by
    rw [hv.2,hv.1]
    norm_num [quotientMixedLift,Matrix.mul_apply,Matrix.one_apply,Matrix.transpose_apply,
      Fin.sum_univ_three]
  exact h.trans he

-- The generic actual correction also preserves the total K=0/divisor0 branch.
example : q1CorrectionQuotientKernel 13 0 quotientMixedLift 1 0 0 (0,0) (1,0) = 0 := by
  have h := q1_correction_quotient_kernel 0 quotientMixedLift 1 0 0 2 1
    (by decide) quotientMixedLift_bits quotientIdentity_bits (0,0) (1,0)
  have hv := q1_integer_ritz_correction_value 0 quotientMixedLift 1 0 0
  have he : (q1IntegerRitzCorrectionScan 0 quotientMixedLift 1 0 0).entries (0,0) (1,0) = 0 := by
    rw [hv.2,hv.1]
    simp
  exact h.trans he

example : q1AngleQuotientKernel 1 0 0 0 0 5 (0,0) (0,0) = 0 := by
  have h := (q1_angle_retained_quotient_kernel 1 0 0 0 0 5 (0,0) (0,0)).2.2.1
  rw [q1_angle_retained_all_eq] at h
  simp only [q1AngleAllRitzCorrectionScan] at h
  have he : (q1IntegerZeroGreenScan 5).entries (0,0) (0,0) = 0 := by
    norm_num [q1IntegerZeroGreenScan,gaussianScanNatCast,gaussian_scan_pow2_value,
      gaussian_scan_int_div_value,Matrix.diagonal_apply]
  exact h.trans he

example : q1AngleQuotientKernel 1 0 0 0 0 5 (0,1) (0,1) = 2 := by
  have h := (q1_angle_retained_quotient_kernel 1 0 0 0 0 5 (0,1) (0,1)).2.2.1
  rw [q1_angle_retained_all_eq] at h
  simp only [q1AngleAllRitzCorrectionScan] at h
  have he : (q1IntegerZeroGreenScan 5).entries (0,1) (0,1) = 2 := by
    norm_num [q1IntegerZeroGreenScan,gaussianScanNatCast,gaussian_scan_pow2_value,
      gaussian_scan_int_div_value,Matrix.diagonal_apply]
  exact h.trans he

example : q1AngleQuotientKernel 1 0 0 0 0 5 (1,1) (1,1) = 1 := by
  have h := (q1_angle_retained_quotient_kernel 1 0 0 0 0 5 (1,1) (1,1)).2.2.1
  rw [q1_angle_retained_all_eq] at h
  simp only [q1AngleAllRitzCorrectionScan] at h
  have he : (q1IntegerZeroGreenScan 5).entries (1,1) (1,1) = 1 := by
    norm_num [q1IntegerZeroGreenScan,gaussianScanNatCast,gaussian_scan_pow2_value,
      gaussian_scan_int_div_value,Matrix.diagonal_apply]
  exact h.trans he

example : q1AngleQuotientKernel 1 0 0 0 0 5 (0,1) (1,1) = 0 := by
  have h := (q1_angle_retained_quotient_kernel 1 0 0 0 0 5 (0,1) (1,1)).2.2.1
  rw [q1_angle_retained_all_eq] at h
  simp only [q1AngleAllRitzCorrectionScan] at h
  have he : (q1IntegerZeroGreenScan 5).entries (0,1) (1,1) = 0 := by
    norm_num [q1IntegerZeroGreenScan,gaussianScanNatCast,gaussian_scan_pow2_value,
      gaussian_scan_int_div_value,Matrix.diagonal_apply]
  exact h.trans he

-- Actual nonzero, unequal frequency labels consume the same retained pipeline.
example : q1AngleQuotientKernel 4 1 2 0 2 3 (0,1) (1,0) =
    (q1AngleRetainedAllRitzCorrectionScan 4 1 2 0 2 3).entries (0,1) (1,0) :=
  (q1_angle_retained_quotient_kernel 4 1 2 0 2 3 (0,1) (1,0)).2.2.1

-- The identical width-fixed local circuit is used for every frequency label.
example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    let p := booleanWordSignedDivProgram (q1AngleQuotientWidth N B d b)
    QueryCount (reflectionCompile (booleanDAGSteps p.graph p.output)) = 0 :=
  (q1_angle_retained_quotient_kernel N j l B d b (0,0) (0,0)).2.2.2.2.2.1
