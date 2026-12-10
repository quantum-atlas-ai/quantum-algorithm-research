import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerCost
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (A : MatrixCodec.Matrix) (k : ℕ) :
 PaidPellScanInitializer.seedWord A k=IndexedScoreResources.input A false k 0 0 0 :=
 PellScoredScanInitializerCost.seedWord_eq A k

-- Every actual child call is charged. The premises bound output lengths,
-- rather than supplying machine runs or replacing the initializer input.
example (P : PellScoredScanInitializerCost.Constants) (A : MatrixCodec.Matrix) (k : ℕ)
 (qWord pending seedRecord : Bits)
 (hq : qWord.length ≤2*PellGateParameters.denominator k+1)
 (hp : pending.length ≤PellScoredScanInitializerBounds.enumWidth (PellGateParameters.denominator k))
 (hs : seedRecord.length ≤PellScoredScanInitializerBounds.seedRecordWidth
  (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) :
 let n:=(MatrixCodec.encode A++natBits k).length
 let q:=PellGateParameters.denominator k
 PaidPellScanInitializer.budget A k qWord pending seedRecord
  (P.Cden*PaidPellParameters.sizeBudget P.H q)
  (P.Cenum*PaidPellEnumerationInput.enumerationSize q)
  (P.RetCoef*PaidRetainedIndexedScore.sizeBudget P.scoreP P.CIS P.ScoreCoef (n+4) q) ≤
 PellScoredScanInitializerCost.sourceSize P n q :=
 PellScoredScanInitializerCost.budget_bound P A k qWord pending seedRecord hq hp hs

example (A : MatrixCodec.Matrix) (k : ℕ) (pending seedRecord : Bits)
 (hp : pending.length ≤PellScoredScanInitializerBounds.enumWidth (PellGateParameters.denominator k))
 (hs : seedRecord.length ≤PellScoredScanInitializerBounds.seedRecordWidth
  (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) :
 (PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord pending).length ≤
 PellScoredScanInitializerBounds.outWidth (MatrixCodec.encode A++natBits k).length
  (PellGateParameters.denominator k) :=
 PellScoredScanInitializerCost.output_length_bound A k pending seedRecord hp hs

example (q m n : ℕ) (h : m ≤ n) :
 PellScoredScanInitializerBounds.outWidth m q ≤PellScoredScanInitializerBounds.outWidth n q :=
 PellScoredScanInitializerCost.outWidth_mono q h
example (P : PellScoredScanInitializerCost.Constants) (q m n : ℕ) (h : m ≤ n) :
 PellScoredScanInitializerCost.sizeBudget P m q ≤PellScoredScanInitializerCost.sizeBudget P n q :=
 PellScoredScanInitializerCost.sizeBudget_n_mono P q h

-- The complete raw allowance includes original input and final output I/O.
example (P : PellScoredScanInitializerCost.Constants) (n q : ℕ) :
 PellScoredScanInitializerCost.sizeBudget P n q=
 (1+n)^2+PellScoredScanInitializerCost.sourceSize P n q+
 (1+PellScoredScanInitializerBounds.outWidth n q)^2 := rfl
example (P : PellScoredScanInitializerCost.Constants) (n q : ℕ) :
 PellScoredScanInitializerCost.sourceSize P n q=
 10000000*(1+n)^3+1000000*(1+PellScoredScanInitializerBounds.outWidth n q)^3+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (PellScoredScanInitializerCost.denTime P q)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*q+1) (PellScoredScanInitializerCost.enumTime P q)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (n+4) (PellScoredScanInitializerCost.seedTime P n q) := rfl
