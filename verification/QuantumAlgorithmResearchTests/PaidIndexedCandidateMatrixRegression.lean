import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedCandidateMatrix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- This is the unsigned original certified table: no Boolean global-sign input
-- or signed score-selected matrix is claimed. Output is the four row-major
-- original Gaussian codecs, hence all 32 original natural fields.
example : ∃ (states HP c Cpar D K HM J G C coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),
    0<HP ∧ 0<c ∧ 0<Cpar ∧ 0<D ∧ 0<K ∧ 0<HM ∧ 0<J ∧ 0<G ∧ 0<C ∧ 0<coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k),
      Runs M (natBits k ++ (natBits i.1 ++ (natBits i.2.1 ++ natBits i.2.2)))
        (GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 0) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 1) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 0) ++
          GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 1))
        (coef*PaidIndexedCandidateMatrix.qBudget HP c Cpar D K HM J G C (PellGateParameters.denominator k))
        (coef*PaidIndexedCandidateMatrix.qBudget HP c Cpar D K HM J G C (PellGateParameters.denominator k)) :=
  PaidIndexedCandidateMatrix.raw_certified_matrix

-- q and d are outputs of preparation, absent from the original input ABI.
example (k r s t : ℕ) : PaidIndexedMatrixInput.input k r s t =
    natBits k ++ (natBits r ++ (natBits s ++ natBits t)) := rfl
example (k r s t : ℕ) : PaidIndexedMatrixInput.prepared k r s t =
    natBits (PellGateParameters.denominator k) ++ (natBits r ++ (natBits s ++
      (natBits t ++ natBits (PellGridTable.tablePrecision k)))) := rfl
example (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    RedundantGridTable.certifiedTable k i u v =
      RedundantGridTable.table k (Nat.clog 2 (18000*(PellGateParameters.denominator k)^2)) i u v := rfl
example (k : ℕ) (i : PellRationalSelection.Triple k) :
    PellRationalSelection.signedRational false (PellGridTable.certifiedTable k i) =
      PellGridTable.certifiedTable k i := rfl

-- The original k=0 grid is still nonempty (denominator=1).
example : (PellRationalSelection.initial 0).1.1.val = 0 := rfl
example : (PellRationalSelection.initial 0).1.2.1.val = 0 := rfl
example : (PellRationalSelection.initial 0).1.2.2.val = 0 := rfl
