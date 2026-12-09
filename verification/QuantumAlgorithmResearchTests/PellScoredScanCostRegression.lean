import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanCost
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Both branches are charged against their actual whole source input word.
example (P : PaidScoredRecordUpdate.Constants) (C q : ℕ)
 (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidPellScoredScanStep.budgetEmpty Aword k u x ≤
 PellScoredScanCost.sourceSize P C
  (PaidPellScoredScanStep.input Aword k u x []).length q :=
 PellScoredScanCost.budgetEmpty_bound P C Aword k u x

example (P : PaidScoredRecordUpdate.Constants) (C q : ℕ)
 (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (r s t : ℕ) (b : Bool) (tail out : Bits)
 (ho : out.length ≤PellScoredScanCost.recordWidth
  (PaidPellScoredScanStep.input Aword k u x (PaidPellTokenInput.input r s t b tail)).length q) :
 let n:=(PaidPellScoredScanStep.input Aword k u x (PaidPellTokenInput.input r s t b tail)).length
 PaidPellScoredScanStep.budgetCons Aword k u x r s t b tail out
  (C*PaidScoredRecordUpdate.sizeBudget P (10*(1+n)) q) ≤
 PellScoredScanCost.sourceSize P C n q :=
 PellScoredScanCost.budgetCons_bound P C Aword k u x r s t b tail out ho

example (Aword out tail : Bits) (k n q : ℕ)
 (ha : Aword.length ≤n) (hk : (natBits k).length ≤n) (ht : tail.length ≤n)
 (ho : out.length ≤PaidScoredRecordUpdate.comboWidth (10*(1+n)) q) :
 (PaidPellScanStatePack.outputWord Aword (natBits k) out tail).length ≤
 10*(1+n)+PaidScoredRecordUpdate.comboWidth (10*(1+n)) q :=
 PellScoredScanCost.output_length_bound Aword k out tail ha hk ht ho
example (n q : ℕ) : n ≤PellScoredScanCost.outputWidth n q :=
 PellScoredScanCost.empty_output_width n q

-- Specialization to original finite Pell indices changes no fee or input ABI.
-- This is a body resource bound, with no claim that an initializer is supplied.
example (P : PaidScoredRecordUpdate.Constants) (C k : ℕ)
 (A : MatrixCodec.Matrix) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (i : PellRationalSelection.Triple k) (b : Bool) (tail out : Bits)
 (ho : out.length ≤PellScoredScanCost.recordWidth
  (PaidPellScoredScanStep.input (MatrixCodec.encode A) k u x
   (PaidPellTokenInput.input i.1 i.2.1 i.2.2 b tail)).length (PellGateParameters.denominator k)) :
 let n:=(PaidPellScoredScanStep.input (MatrixCodec.encode A) k u x
   (PaidPellTokenInput.input i.1 i.2.1 i.2.2 b tail)).length
 PaidPellScoredScanStep.budgetCons (MatrixCodec.encode A) k u x i.1 i.2.1 i.2.2 b tail out
  (PellScoredScanCost.updateTime P C n (PellGateParameters.denominator k)) ≤
 PellScoredScanCost.sourceSize P C n (PellGateParameters.denominator k) :=
 PellScoredScanCost.budgetCons_bound P C (MatrixCodec.encode A) k u x i.1 i.2.1 i.2.2 b tail out ho

-- Input and output I/O squares remain present outside the source allowance.
example (P : PaidScoredRecordUpdate.Constants) (C n q : ℕ) :
 PellScoredScanCost.sizeBudget P C n q=
 (1+n)^2+PellScoredScanCost.sourceSize P C n q+(1+PellScoredScanCost.outputWidth n q)^2 := rfl
