import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanBounds
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIndexEnumeration
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (q m n : ℕ) (h : m ≤ n) :
 PaidScoredRecordUpdate.currentWidth m q ≤ PaidScoredRecordUpdate.currentWidth n q :=
 PellScoredScanBounds.current_width_mono q h
example (q m n : ℕ) (h : m ≤ n) :
 PaidScoredRecordUpdate.comboWidth m q ≤ PaidScoredRecordUpdate.comboWidth n q :=
 PellScoredScanBounds.combo_width_mono q h
example (P : PaidScoredRecordUpdate.Constants) (q m n : ℕ) (h : m ≤ n) :
 PaidScoredRecordUpdate.sizeBudget P m q ≤ PaidScoredRecordUpdate.sizeBudget P n q :=
 PellScoredScanBounds.update_budget_mono P q h

-- Literal whole-state word and original four-natural enumeration ABI.
-- This proves an input-size bridge; it supplies no initializer or score run.
example (Aword u : Bits) (k r s t : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (b : Bool) (tail : Bits) :
 let n:=(framed Aword++natBits k++(framed u++RedundantGridTable.encode x)++
  (PaidPellIndexEnumeration.encodeNatural r s t b++tail)).length
 Aword.length ≤ n ∧ (natBits k).length ≤ n ∧
 (framed u++RedundantGridTable.encode x).length ≤ n ∧
 (PaidPellIndexEnumeration.encodeNatural r s t b++tail).length ≤ n ∧
 tail.length ≤ n ∧ (natBits r++natBits s++natBits t).length ≤ n :=
 PellScoredScanBounds.component_lengths Aword k u x r s t b tail

example (Aword u : Bits) (k r s t : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (b : Bool) (tail : Bits) :
 ((framed u++RedundantGridTable.encode x)++
  (Aword++[b]++natBits k++(natBits r++natBits s++natBits t))).length ≤
 10*(1+(framed Aword++natBits k++(framed u++RedundantGridTable.encode x)++
  (PaidPellIndexEnumeration.encodeNatural r s t b++tail)).length) :=
 PellScoredScanBounds.child_input_length Aword k u x r s t b tail

example (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ)
 (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix) (W : ℕ)
 (h : (PaidScoredRecordUpdate.input u x (PaidScoredRecordUpdate.currentInput k i b A)).length ≤ W) :
 (PaidScoredRecordUpdate.outputWord u x k i b A).length ≤
 PaidScoredRecordUpdate.comboWidth W (PellGateParameters.denominator k) :=
 PellScoredScanBounds.output_record_length u x k i b A h

-- The real cached-score update budget is controlled by the whole pending
-- input length after the actual token-to-Bool ABI conversion.
example (P : PaidScoredRecordUpdate.Constants) (k : ℕ)
 (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix)
 (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) :
 PaidScoredRecordUpdate.sizeBudget P
  (PaidScoredRecordUpdate.input u x (PaidScoredRecordUpdate.currentInput k i b A)).length
  (PellGateParameters.denominator k) ≤
 PaidScoredRecordUpdate.sizeBudget P
  (10*(1+(framed (MatrixCodec.encode A)++natBits k++(framed u++RedundantGridTable.encode x)++
   (PaidPellIndexEnumeration.encodeIndex (i,b)++tail)).length))
  (PellGateParameters.denominator k) := by
 apply PellScoredScanBounds.update_budget_mono
 simpa only [PaidScoredRecordUpdate.input,PaidScoredRecordUpdate.currentInput,
  IndexedScoreResources.input,PaidIndexedSignedMatrix.input,PaidIndexedMatrixInput.input,
  PaidIndexedMatrixInput.tailWord,PaidPellIndexEnumeration.encodeIndex,
  PaidPellIndexEnumeration.encodeNatural,PaidPellTokenInput.input,PaidPellTokenInput.rstWord,
  PaidPellTokenInput.signNatural,List.append_assoc] using
  PellScoredScanBounds.child_input_length (MatrixCodec.encode A) k u x i.1 i.2.1 i.2.2 b tail
