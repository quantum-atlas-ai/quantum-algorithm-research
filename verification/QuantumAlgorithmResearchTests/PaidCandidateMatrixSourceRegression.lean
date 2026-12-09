import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixSource
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One fixed phase machine is called on three physically prepared parameter words.
example {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM + 1))) (D K H J G C : ℕ)
    (hPhase : ∀ q r t d, Runs M (natBits q ++ (natBits r ++ (natBits t ++ natBits d)))
      (GaussianCodec.encode (RedundantCayley.phaseData q ((r : ℤ) - t) d))
      (C * PaidCayleyPhaseResources.sizeBudget D K H J G q r t d)
      (C * PaidCayleyPhaseResources.sizeBudget D K H J G q r t d))
    (q r s t d : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidCandidateMatrixSource.program M)
      (TM2.init PaidCandidateMatrixSource.rawSlot
        (natBits q ++ (natBits r ++ (natBits s ++ (natBits t ++ natBits d)))).reverse)
      ⟨none, default, PaidCandidateMatrixSource.finalState q r s t d⟩
      (PaidCandidateMatrixSource.budget D K H J G C q r s t d) :=
  PaidCandidateMatrixSource.source_exec M D K H J G C hPhase q r s t d

example (q r s t d : ℕ) :
    PaidCandidateMatrixSource.finalState q r s t d PaidCandidateMatrixSource.outputSlot =
      (GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 0 0) ++
        GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 0 1) ++
        GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 1 0) ++
        GaussianCodec.encode (CandidateMatrixData.matrix q r s t d 1 1)).reverse := by
  rw [PaidCandidateMatrixSource.output, CandidateMatrixData.encode_eq_entries]

-- The original formal table is returned, including its full stored fields.
example (k d : ℕ) (i : PellRationalSelection.Triple k) :
    PaidCandidateMatrixSource.finalState (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d
      PaidCandidateMatrixSource.outputSlot =
      (GaussianCodec.encode (RedundantGridTable.table k d i 0 0) ++
        GaussianCodec.encode (RedundantGridTable.table k d i 0 1) ++
        GaussianCodec.encode (RedundantGridTable.table k d i 1 0) ++
        GaussianCodec.encode (RedundantGridTable.table k d i 1 1)).reverse := by
  rw [PaidCandidateMatrixSource.output, CandidateMatrixData.encode_eq_entries]
  simp only [CandidateMatrixData.matrix_eq_table]

example (q r s t d : ℕ) (k : PaidCandidatePhaseInputs.Slot)
    (h0 : k ≠ PaidCandidatePhaseInputs.outputSlot 0)
    (h1 : k ≠ PaidCandidatePhaseInputs.outputSlot 1)
    (h2 : k ≠ PaidCandidatePhaseInputs.outputSlot 2) :
    PaidCandidateMatrixSource.finalState q r s t d (.front k) =
      PaidCandidatePhaseInputs.finalState q r s t d k :=
  PaidCandidateMatrixSource.front_residual q r s t d k h0 h1 h2

example : PaidCandidateMatrixSource.input 0 0 0 0 0 = [false, false, false, false, false] := rfl
example : PaidCandidateMatrixSource.rawSlot ≠ PaidCandidateMatrixSource.outputSlot := by decide
example (i : Fin 3) : PaidCandidateMatrixSource.phaseCode i .raw =
    .front (PaidCandidatePhaseInputs.outputSlot i) := rfl
example (i : Fin 4) : PaidCandidateMatrixSource.assemblyCode (.part i) =
    .product (PaidCandidateMatrixProducts.outputSlot i) := rfl
example : Fintype PaidCandidateMatrixSource.Slot := inferInstance
example : Fintype (PaidCandidateMatrixSource.Label 0) := inferInstance
noncomputable example : Fintype PaidCandidateMatrixSource.Local := inferInstance
