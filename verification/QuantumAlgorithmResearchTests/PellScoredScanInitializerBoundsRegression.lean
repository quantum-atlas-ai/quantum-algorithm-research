import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerBounds
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (H m n : ℕ) (h : m ≤ n) :
 PaidPellParameters.sizeBudget H m ≤ PaidPellParameters.sizeBudget H n :=
 PellScoredScanInitializerBounds.parameters_budget_mono H h
example (H k : ℕ) : PaidPellParameters.sizeBudget H k ≤
 PaidPellParameters.sizeBudget H (PellGateParameters.denominator k) :=
 PellScoredScanInitializerBounds.denominator_budget_bound H k
example (k : ℕ) : k ≤ PellGateParameters.denominator k :=
 PellScoredScanInitializerBounds.index_le_denominator k

-- Original input is only the original matrix and its actual k field.
example (A : MatrixCodec.Matrix) (k : ℕ) :
 (IndexedScoreResources.input A false k 0 0 0).length=
 (MatrixCodec.encode A++natBits k).length+4 :=
 PellScoredScanInitializerBounds.seedWord_length A k
example (A : MatrixCodec.Matrix) (k : ℕ) :
 IndexedScoreResources.input A false k 0 0 0=
 PaidScoredRecordUpdate.indexedInput k A (PellRationalSelection.initial k) :=
 PellScoredScanInitializerBounds.seedWord_eq_initial A k
example (A : MatrixCodec.Matrix) (k : ℕ) :
 PellScoredScanState.record k A (PellRationalSelection.initial k)=
 PaidRetainedIndexedScore.outputWord k (PellRationalSelection.initial k).1 false A :=
 PellScoredScanInitializerBounds.seed_record_eq A k

-- Seed score and denominator data remain opaque; existing producer contracts
-- must still be connected by the physical initializer.
example (A : MatrixCodec.Matrix) (k : ℕ) :
 (PellScoredScanState.record k A (PellRationalSelection.initial k)).length ≤
 PaidRetainedIndexedScore.outputWidth ((MatrixCodec.encode A++natBits k).length+4)
  (PellGateParameters.denominator k) :=
 PellScoredScanInitializerBounds.seed_record_length_bound A k
example (k : ℕ) :
 ((PellRationalSelection.indices k).flatMap PaidPellIndexEnumeration.encodeIndex).length ≤
 (PellGateParameters.denominator k)^3*(12*PellGateParameters.denominator k+10) :=
 PellScoredScanInitializerBounds.enum_length_bound k
example (A : MatrixCodec.Matrix) (k : ℕ) :
 (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length ≤
 5*(MatrixCodec.encode A++natBits k).length+1+
 PaidRetainedIndexedScore.outputWidth ((MatrixCodec.encode A++natBits k).length+4)
  (PellGateParameters.denominator k)+
 (PellGateParameters.denominator k)^3*(12*PellGateParameters.denominator k+10) :=
 PellScoredScanInitializerBounds.initial_output_length_bound A k

example (P : PaidRetainedIndexedScore.Constants) (CIS ScoreCoef q m n : ℕ) (h : m ≤ n) :
 PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef m q ≤
 PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef n q :=
 PellScoredScanInitializerBounds.retained_budget_mono P CIS ScoreCoef q h
example (q : ℕ) : (natBits q).length ≤ 2*q+1 :=
 PellScoredScanInitializerBounds.natural_codec_length q
example (k : ℕ) : (natBits k).length ≤ 2*PellGateParameters.denominator k+1 :=
 PellScoredScanInitializerBounds.precision_codec_length k
