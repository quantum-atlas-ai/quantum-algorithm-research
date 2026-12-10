import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedSignedMatrix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Both runtime signs and all original grid triples share one fixed actual
-- machine. No unsigned matrix, precision, denominator or subroutine run enters.
example : ∃ (states : ℕ) (P : PaidIndexedSignedMatrix.Constants) (coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool),
      Runs M ([b]++(natBits k++(natBits i.1++(natBits i.2.1++natBits i.2.2))))
        (MatrixCodec.encode (RedundantPellSelection.signed b (RedundantGridTable.certifiedTable k i)))
        (coef*PaidIndexedSignedMatrix.qBudget P (PellGateParameters.denominator k))
        (coef*PaidIndexedSignedMatrix.qBudget P (PellGateParameters.denominator k)) :=
  PaidIndexedSignedMatrix.raw_signed_matrix

example (k r s t : ℕ) (b : Bool) : PaidIndexedSignedMatrix.input b k r s t =
    [b]++(natBits k++(natBits r++(natBits s++natBits t))) := rfl
example (k : ℕ) (i : PellRationalSelection.Triple k) :
    PaidIndexedSignedMatrix.target false k i = MatrixCodec.encode (RedundantGridTable.certifiedTable k i) := rfl
example (k : ℕ) (i : PellRationalSelection.Triple k) :
    PaidIndexedSignedMatrix.target true k i = MatrixCodec.encode
      (fun u v => RedundantGridTable.negate (RedundantGridTable.certifiedTable k i u v)) := rfl

-- Clean whole-source output, including reset of the retained finite sign.
example (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) :
    PaidIndexedSignedMatrix.finalState b k i PaidIndexedSignedMatrix.outputSlot =
      (MatrixCodec.encode (RedundantPellSelection.signed b (RedundantGridTable.certifiedTable k i))).reverse := by
  simp [PaidIndexedSignedMatrix.finalState,PaidIndexedSignedMatrix.target,PaidIndexedSignedMatrix.matrix]
example (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) :
    PaidIndexedSignedMatrix.finalState b k i .reader = [] := by
  simp [PaidIndexedSignedMatrix.finalState,PaidIndexedSignedMatrix.outputSlot]

example (qU qS : ℕ) : Fintype (PaidIndexedSignedMatrix.Label qU qS) := inferInstance
example : Fintype PaidIndexedSignedMatrix.Slot := inferInstance
example : Fintype PaidIndexedSignedMatrix.Local := inferInstance
