import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixResourceEnvelope
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (D K H J G C : ℕ) {q r s t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (hs : s ≤ Q) (ht : t ≤ Q)
    (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    PaidCandidateMatrixResources.sizeBudget D K H J G C q r s t d ≤
      CandidateMatrixResourceEnvelope.closedBound D K H J G C Q L E :=
  CandidateMatrixResourceEnvelope.sizeBudget_bound D K H J G C hq hr hs ht hd he

example (k : ℕ) :
    PellGridTable.tablePrecision k ≤ 36000 * (PellGateParameters.denominator k) ^ 2 ∧
    8 ^ (PellGridTable.tablePrecision k + 3) ≤
      512 * (36000 * (PellGateParameters.denominator k) ^ 2) ^ 3 :=
  CandidateMatrixResourceEnvelope.pell_precision_bounds k

-- The denominator-only fee bounds the whole original same-run matrix machine,
-- rather than just the data sizes. Actual q/d words remain explicit inputs.
example : ∃ (states D K H J G C coef : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ 0 < coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k),
      Runs M (natBits (PellGateParameters.denominator k) ++
          (natBits i.1 ++ (natBits i.2.1 ++ (natBits i.2.2 ++ natBits (PellGridTable.tablePrecision k)))))
        (GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 0) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 1) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 0) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 1))
        (coef * CandidateMatrixResourceEnvelope.qBudget D K H J G C (PellGateParameters.denominator k))
        (coef * CandidateMatrixResourceEnvelope.qBudget D K H J G C (PellGateParameters.denominator k)) :=
  CandidateMatrixResourceEnvelope.raw_certified_matrix_qBudget
