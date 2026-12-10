import QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndexedScoreResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One machine, fixed before every original runtime index, sign and target.
-- The sole input is the original matrix followed by sign/k/r/s/t codecs.
-- In particular no matrix bound, candidate word, bank or Runs premise is given.
example :
    ∃ (states : ℕ) (P : PaidIndexedSignedMatrix.Constants) (CIS coef : ℕ)
      (M : TM0.Machine Symbol (Fin (states+1))),0<CIS ∧ 0<coef ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix),
        Runs M
          (MatrixCodec.encode A++([b]++(natBits k++(natBits i.1++(natBits i.2.1++natBits i.2.2)))))
          (RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b)))
          (coef*IndexedScoreResources.sizeBudget P CIS
            (MatrixCodec.encode A++([b]++(natBits k++(natBits i.1++(natBits i.2.1++natBits i.2.2))))).length
            (PellGateParameters.denominator k))
          (coef*IndexedScoreResources.sizeBudget P CIS
            (MatrixCodec.encode A++([b]++(natBits k++(natBits i.1++(natBits i.2.1++natBits i.2.2))))).length
            (PellGateParameters.denominator k)) :=
  IndexedScoreResources.raw_indexed_score

-- Both signs are read by that same machine. The unsigned branch scores the
-- original certified matrix; the signed branch negates its original fields.
example :
    ∃ (states : ℕ) (P : PaidIndexedSignedMatrix.Constants) (CIS coef : ℕ)
      (M : TM0.Machine Symbol (Fin (states+1))),0<CIS ∧ 0<coef ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (A : MatrixCodec.Matrix),
        (Runs M (IndexedScoreResources.input A false k i.1 i.2.1 i.2.2)
          (RedundantGridTable.encode
            (RedundantPellSelection.squared A (RedundantGridTable.certifiedTable k i)))
          (coef*IndexedScoreResources.sizeBudget P CIS
            (IndexedScoreResources.input A false k i.1 i.2.1 i.2.2).length
            (PellGateParameters.denominator k))
          (coef*IndexedScoreResources.sizeBudget P CIS
            (IndexedScoreResources.input A false k i.1 i.2.1 i.2.2).length
            (PellGateParameters.denominator k))) ∧
        (Runs M (IndexedScoreResources.input A true k i.1 i.2.1 i.2.2)
          (RedundantGridTable.encode (RedundantPellSelection.squared A
            (fun row col=>RedundantGridTable.negate (RedundantGridTable.certifiedTable k i row col))))
          (coef*IndexedScoreResources.sizeBudget P CIS
            (IndexedScoreResources.input A true k i.1 i.2.1 i.2.2).length
            (PellGateParameters.denominator k))
          (coef*IndexedScoreResources.sizeBudget P CIS
            (IndexedScoreResources.input A true k i.1 i.2.1 i.2.2).length
            (PellGateParameters.denominator k))) := by
  obtain ⟨states,P,CIS,coef,M,hCIS,hcoef,hM⟩:=IndexedScoreResources.raw_indexed_score
  exact ⟨states,P,CIS,coef,M,hCIS,hcoef,fun k i A=>⟨hM k i false A,hM k i true A⟩⟩

-- The real finite index at k=0 is included; no positive-k premise is hidden.
private def zeroTriple : PellRationalSelection.Triple 0 :=
  (⟨0,(PellGateParameters.positive_and_range 0).1⟩,
    ⟨0,(PellGateParameters.positive_and_range 0).1⟩,
    ⟨0,(PellGateParameters.positive_and_range 0).1⟩)
example :
    ∃ (states : ℕ) (P : PaidIndexedSignedMatrix.Constants) (CIS coef : ℕ)
      (M : TM0.Machine Symbol (Fin (states+1))),0<CIS ∧ 0<coef ∧
      ∀ (b : Bool) (A : MatrixCodec.Matrix),
        Runs M (MatrixCodec.encode A++([b]++(natBits 0++(natBits 0++(natBits 0++natBits 0)))))
          (RedundantGridTable.encode (RedundantPellSelection.scores 0 A (zeroTriple,b)))
          (coef*IndexedScoreResources.sizeBudget P CIS
            (MatrixCodec.encode A++([b]++(natBits 0++(natBits 0++(natBits 0++natBits 0))))).length 1)
          (coef*IndexedScoreResources.sizeBudget P CIS
            (MatrixCodec.encode A++([b]++(natBits 0++(natBits 0++(natBits 0++natBits 0))))).length 1) := by
  obtain ⟨states,P,CIS,coef,M,hCIS,hcoef,hM⟩:=IndexedScoreResources.raw_indexed_score
  refine ⟨states,P,CIS,coef,M,hCIS,hcoef,?_⟩
  intro b A
  have h:=hM 0 zeroTriple b A
  have hden : PellGateParameters.denominator 0=1 := rfl
  simpa only [IndexedScoreResources.input,PaidIndexedSignedMatrix.input,
    PaidIndexedMatrixInput.input,PaidIndexedMatrixInput.tailWord,zeroTriple,hden] using h
