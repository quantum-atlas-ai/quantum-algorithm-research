import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixSource
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A complete original candidate matrix from the five actual natural fields.
The phase machine is constructed internally. Copies, addition of indices,
phase calls, four products, every matrix-output copy and erasure are charged.
The generic bound retains the unreduced precision-dependent field growth.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixResources

def sourceSize (D K H J G C q r s t d : ℕ) : ℕ :=
  let W := CandidateMatrixData.width q r s t d
  let B := CandidateMatrixData.phaseBound q r s t d
  1000000 * (1 + W) ^ 2 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidCandidateMatrixSource.phaseTime D K H J G C q r s t d 0) +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidCandidateMatrixSource.phaseTime D K H J G C q r s t d 1) +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidCandidateMatrixSource.phaseTime D K H J G C q r s t d 2) +
    PaidCandidateMatrixProducts.sizeBudget B + PaidCandidateMatrixAssembly.sizeBudget (2 * B + 1) + 1
def scratchWidth (D K H J G C q r s t d : ℕ) : ℕ :=
  CandidateMatrixData.width q r s t d + sourceSize D K H J G C q r s t d
def sizeBudget (D K H J G C q r s t d : ℕ) : ℕ :=
  42 * (1 + CandidateMatrixData.width q r s t d) ^ 2 + sourceSize D K H J G C q r s t d +
    Fintype.card PaidCandidateMatrixSource.Slot *
      (scratchWidth D K H J G C q r s t d ^ 2 + 3 * scratchWidth D K H J G C q r s t d + 3) + 2

private theorem call_bound (D K H J G C q r s t d : ℕ) (i : Fin 3) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CandidateMatrixData.phaseInput q r s t d i).length
      (PaidCandidateMatrixSource.phaseTime D K H J G C q r s t d i) ≤
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CandidateMatrixData.width q r s t d)
      (PaidCandidateMatrixSource.phaseTime D K H J G C q r s t d i) := by
  have h := CandidateMatrixData.phaseInput_length_bound q r s t d i
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr

theorem source_budget_bound (D K H J G C q r s t d : ℕ) :
    PaidCandidateMatrixSource.budget D K H J G C q r s t d ≤
      sourceSize D K H J G C q r s t d := by
  have hinput := CandidateMatrixData.input_length_bound q r s t d
  have hf : PaidCandidatePhaseInputs.budget q r s t d ≤
      1000000 * (1 + CandidateMatrixData.width q r s t d) ^ 2 := by
    dsimp only [PaidCandidatePhaseInputs.budget, PaidCandidatePhaseInputs.budgetCoefficient]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    exact Nat.add_le_add_left hinput 1
  have h0 := call_bound D K H J G C q r s t d 0
  have h1 := call_bound D K H J G C q r s t d 1
  have h2 := call_bound D K H J G C q r s t d 2
  have hp := PaidCandidateMatrixProducts.budget_bound
    (CandidateMatrixData.phase_bound q r s t d 0)
    (CandidateMatrixData.phase_bound q r s t d 1)
    (CandidateMatrixData.phase_bound q r s t d 2)
  have ha := PaidCandidateMatrixAssembly.budget_bound (CandidateMatrixData.parts_bound q r s t d)
  dsimp only [PaidCandidateMatrixSource.budget, sourceSize]
  omega

theorem rawBudget_bound (D K H J G C q r s t d : ℕ) :
    PaidResidualCompiler.rawBudget (K := PaidCandidateMatrixSource.Slot)
      (CandidateMatrixData.originalInput q r s t d) (CandidateMatrixData.encode q r s t d)
      (PaidCandidateMatrixSource.budget D K H J G C q r s t d) ≤
      sizeBudget D K H J G C q r s t d := by
  have hi := CandidateMatrixData.input_length_bound q r s t d
  have ho := CandidateMatrixData.output_length_bound q r s t d
  have hb := source_budget_bound D K H J G C q r s t d
  calc
    _ = (1 + (CandidateMatrixData.originalInput q r s t d).length) ^ 2 +
        PaidCandidateMatrixSource.budget D K H J G C q r s t d +
        41 * (1 + (CandidateMatrixData.encode q r s t d).length) ^ 2 +
        Fintype.card PaidCandidateMatrixSource.Slot *
          (((CandidateMatrixData.originalInput q r s t d).length +
              PaidCandidateMatrixSource.budget D K H J G C q r s t d) ^ 2 +
            3 * ((CandidateMatrixData.originalInput q r s t d).length +
              PaidCandidateMatrixSource.budget D K H J G C q r s t d) + 3) + 2 := by
      unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget
      ring
    _ ≤ (1 + CandidateMatrixData.width q r s t d) ^ 2 + sourceSize D K H J G C q r s t d +
        41 * (1 + CandidateMatrixData.width q r s t d) ^ 2 +
        Fintype.card PaidCandidateMatrixSource.Slot *
          ((CandidateMatrixData.width q r s t d + sourceSize D K H J G C q r s t d) ^ 2 +
            3 * (CandidateMatrixData.width q r s t d + sourceSize D K H J G C q r s t d) + 3) + 2 := by
      gcongr
    _ = _ := by unfold sizeBudget scratchWidth; ring

/-- One fixed machine starts with the original five natural fields and
returns all four original Gaussian matrix entries in row-major order. -/
theorem raw_matrix :
    ∃ (states D K H J G C coef : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
      0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ 0 < coef ∧
      ∀ q r s t d : ℕ, Runs M (CandidateMatrixData.originalInput q r s t d)
        (CandidateMatrixData.encode q r s t d)
        (coef * sizeBudget D K H J G C q r s t d)
        (coef * sizeBudget D K H J G C q r s t d) := by
  obtain ⟨qP, D, K, H, J, G, C, P, hD, hK, hH, hJ, hG, hC, hP⟩ :=
    PaidCayleyPhaseResources.raw_phase
  obtain ⟨states, M, coef, hc, hM⟩ := PaidResidualCompiler.raw_residual_compiler
    (PaidCandidateMatrixSource.program P) PaidCandidateMatrixSource.rawSlot PaidCandidateMatrixSource.outputSlot
  refine ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc, ?_⟩
  intro q r s t d
  have e := PaidCandidateMatrixSource.source_exec P D K H J G C hP q r s t d
  have hr := hM (CandidateMatrixData.originalInput q r s t d) (CandidateMatrixData.encode q r s t d)
    (PaidCandidateMatrixSource.budget D K H J G C q r s t d) default
    (PaidCandidateMatrixSource.finalState q r s t d) e (PaidCandidateMatrixSource.output q r s t d)
  have hf := Nat.mul_le_mul_left coef (rawBudget_bound D K H J G C q r s t d)
  exact runs_mono hr hf hf

/-- The exact existing grid table is the consumer, rather than a matrix with
only equal rational values. The Pell denominator is still an actual input. -/
theorem raw_grid_matrix :
    ∃ (states D K H J G C coef : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
      0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ 0 < coef ∧
      ∀ (k d : ℕ) (i : PellRationalSelection.Triple k),
        Runs M (CandidateMatrixData.originalInput (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d)
          (GaussianCodec.encode (RedundantGridTable.table k d i 0 0) ++
            GaussianCodec.encode (RedundantGridTable.table k d i 0 1) ++
            GaussianCodec.encode (RedundantGridTable.table k d i 1 0) ++
            GaussianCodec.encode (RedundantGridTable.table k d i 1 1))
          (coef * sizeBudget D K H J G C (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d)
          (coef * sizeBudget D K H J G C (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d) := by
  obtain ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc, hM⟩ := raw_matrix
  refine ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc, ?_⟩
  intro k d i
  simpa only [CandidateMatrixData.encode_eq_entries, CandidateMatrixData.matrix_eq_table] using
    hM (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d

/-- Certified-precision output from its actual input word. This specialization
does not compute the denominator or precision word from `k`. -/
theorem raw_certified_matrix :
    ∃ (states D K H J G C coef : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
      0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ 0 < coef ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k),
        Runs M (CandidateMatrixData.originalInput (PellGateParameters.denominator k)
            i.1 i.2.1 i.2.2 (PellGridTable.tablePrecision k))
          (GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 0) ++
            GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 1) ++
            GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 0) ++
            GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 1))
          (coef * sizeBudget D K H J G C (PellGateParameters.denominator k)
            i.1 i.2.1 i.2.2 (PellGridTable.tablePrecision k))
          (coef * sizeBudget D K H J G C (PellGateParameters.denominator k)
            i.1 i.2.1 i.2.2 (PellGridTable.tablePrecision k)) := by
  obtain ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc, hM⟩ := raw_grid_matrix
  exact ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc,
    fun k i => hM k (PellGridTable.tablePrecision k) i⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixResources
