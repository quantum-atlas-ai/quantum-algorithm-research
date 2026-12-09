import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Literal cold input and full original seed/stream State. The denominator,
-- parameter header, original score cache, pending stream and all child Runs
-- are produced internally by one machine preceding every k and target A.
example : ∃ (states : ℕ) (P : PellScoredScanInitializerCost.Constants) (coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix),
    Runs M (MatrixCodec.encode A++natBits k)
      (framed (MatrixCodec.encode A)++(natBits k++
        ((framed (IndexedScoreResources.input A false k 0 0 0)++
          RedundantGridTable.encode (RedundantPellSelection.scores k A (PellRationalSelection.initial k)))++
          (PellRationalSelection.indices k).flatMap PaidPellIndexEnumeration.encodeIndex)))
      (coef*PellScoredScanInitializerCost.sizeBudget P (MatrixCodec.encode A++natBits k).length
        (PellGateParameters.denominator k))
      (coef*PellScoredScanInitializerCost.sizeBudget P (MatrixCodec.encode A++natBits k).length
        (PellGateParameters.denominator k)) := PellScoredScanInitializerResources.raw_initial_state
