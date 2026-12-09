import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- The original four entries are retained in row-major order, including the
-- original negate(conj b) and conj a representations.
example (q r s t d : ℕ) : CandidateMatrixData.encode q r s t d =
    GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 0 0) ++
    GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 0 1) ++
    GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 1 0) ++
    GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 1 1) :=
  CandidateMatrixData.encode_eq_entries q r s t d

example (k d : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    CandidateMatrixData.matrix (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d u v =
      RedundantGridTable.table k d i u v := CandidateMatrixData.matrix_eq_table k d i u v

-- Each phase input remains an original four-natural word. The plus index
-- requires real natural addition in the physical producer, not a supplied sum.
example (q r s t d : ℕ) : CandidateMatrixData.phaseInput q r s t d 0 =
    natBits q ++ (natBits s ++ (natBits 0 ++ natBits d)) := rfl
example (q r s t d : ℕ) : CandidateMatrixData.phaseInput q r s t d 1 =
    natBits q ++ (natBits (r + t) ++ (natBits 0 ++ natBits d)) := rfl
example (q r s t d : ℕ) : CandidateMatrixData.phaseInput q r s t d 2 =
    natBits q ++ (natBits r ++ (natBits t ++ natBits d)) := rfl

example (q r s t d : ℕ) (i : Fin 3) :
    RedundantCayley.PairBound (CandidateMatrixData.phaseBound q r s t d)
      (CandidateMatrixData.phase q r s t d i) := CandidateMatrixData.phase_bound q r s t d i
example (q r s t d : ℕ) (i : Fin 4) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2 * CandidateMatrixData.phaseBound q r s t d + 1)
      (CandidateMatrixData.parts q r s t d i) := CandidateMatrixData.parts_bound q r s t d i
example (q r s t d : ℕ) : (CandidateMatrixData.encode q r s t d).length ≤
    CandidateMatrixData.width q r s t d := CandidateMatrixData.output_length_bound q r s t d

example (b : ℕ) (f : Fin 4 → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (h : ∀ i, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (f i)) :
    (CandidateMatrixData.encodeParts f).length ≤ 64 * b + 96 :=
  CandidateMatrixData.encodeParts_length h
