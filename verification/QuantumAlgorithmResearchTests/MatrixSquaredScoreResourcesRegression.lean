import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixSquaredScoreResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One actual machine, no MatrixBound/initial-bank/intermediate-run premises.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
    ∀ A B : RedundantPellSelection.Qubit,
      Runs M (MatrixCodec.encode A ++ MatrixCodec.encode B)
        (RedundantGridTable.encode (RedundantPellSelection.squared A B))
        (coef*(1+(MatrixCodec.encode A ++ MatrixCodec.encode B).length)^6)
        (coef*(1+(MatrixCodec.encode A ++ MatrixCodec.encode B).length)^6) :=
  MatrixSquaredScoreResources.raw_score_polynomial

-- Specialization is from the supplied signed matrix WORD, not index production.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
    ∀ (k : ℕ) (A : RedundantPellSelection.Qubit) (i : PellRationalSelection.Index k),
      Runs M (MatrixCodec.encode A ++ MatrixCodec.encode
        (RedundantPellSelection.signed i.2 (RedundantGridTable.certifiedTable k i.1)))
        (RedundantGridTable.encode (RedundantPellSelection.scores k A i))
        (coef*(1+(MatrixCodec.encode A ++ MatrixCodec.encode
          (RedundantPellSelection.signed i.2 (RedundantGridTable.certifiedTable k i.1))).length)^6)
        (coef*(1+(MatrixCodec.encode A ++ MatrixCodec.encode
          (RedundantPellSelection.signed i.2 (RedundantGridTable.certifiedTable k i.1))).length)^6) := by
  obtain ⟨q,c,M,hc,hM⟩ := MatrixSquaredScoreResources.raw_score_polynomial
  exact ⟨q,c,M,hc,fun k A i => hM A (RedundantPellSelection.signed i.2
    (RedundantGridTable.certifiedTable k i.1))⟩

example (n : ℕ) : MatrixSquaredScoreResources.sizeBudget n ≤
    MatrixSquaredScoreResources.polynomialCoefficient*(1+n)^6 :=
  MatrixSquaredScoreResources.sizeBudget_polynomial n

example (A B : RedundantPellSelection.Qubit) :
    RedundantPellSelection.MatrixBound (MatrixCodec.encode A ++ MatrixCodec.encode B).length A :=
  MatrixSquaredScoreResources.pair_bound_left A B
