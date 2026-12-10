import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- All 32 output fields belong to the four original row-major entries. No
-- phase, sum, product, duplicate output word or execution is a premise.
example : ∃ (states D K H J G C coef : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ 0 < coef ∧
    ∀ q r s t d : ℕ,
      Runs M (natBits q ++ (natBits r ++ (natBits s ++ (natBits t ++ natBits d))))
        (GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 0 0) ++
          GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 0 1) ++
          GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 1 0) ++
          GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 1 1))
        (coef * PaidCandidateMatrixResources.sizeBudget D K H J G C q r s t d)
        (coef * PaidCandidateMatrixResources.sizeBudget D K H J G C q r s t d) := by
  obtain ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc, hM⟩ :=
    PaidCandidateMatrixResources.raw_matrix
  refine ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc, ?_⟩
  intro q r s t d
  simpa only [CandidateMatrixData.originalInput,CandidateMatrixData.encode_eq_entries] using hM q r s t d

-- The implementation produces the existing unreduced certified-table data.
-- It still receives the actual denominator and precision words as input.
example : ∃ (states D K H J G C coef : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ 0 < coef ∧
    ∀ (k d : ℕ) (i : PellRationalSelection.Triple k),
      Runs M (natBits (PellGateParameters.denominator k) ++
          (natBits i.1 ++ (natBits i.2.1 ++ (natBits i.2.2 ++ natBits d))))
        (GaussianCodec.encode (RedundantGridTable.table k d i 0 0) ++
          GaussianCodec.encode (RedundantGridTable.table k d i 0 1) ++
          GaussianCodec.encode (RedundantGridTable.table k d i 1 0) ++
          GaussianCodec.encode (RedundantGridTable.table k d i 1 1))
        (coef * PaidCandidateMatrixResources.sizeBudget D K H J G C
          (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d)
        (coef * PaidCandidateMatrixResources.sizeBudget D K H J G C
          (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d) :=
  PaidCandidateMatrixResources.raw_grid_matrix

-- Certified precision is a literal input word; this does not supply a machine
-- that generates either the Pell denominator or its precision from k.
example : ∃ (states D K H J G C coef : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ 0 < coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k),
      Runs M (natBits (PellGateParameters.denominator k) ++
          (natBits i.1 ++ (natBits i.2.1 ++ (natBits i.2.2 ++ natBits (PellGridTable.tablePrecision k)))))
        (GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 0) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 1) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 0) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 1))
        (coef * PaidCandidateMatrixResources.sizeBudget D K H J G C
          (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 (PellGridTable.tablePrecision k))
        (coef * PaidCandidateMatrixResources.sizeBudget D K H J G C
          (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 (PellGridTable.tablePrecision k)) :=
  PaidCandidateMatrixResources.raw_certified_matrix
