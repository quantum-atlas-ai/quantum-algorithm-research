module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.FixedGateSynthesis
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeProjectiveWordWitness
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeCleanRegister

@[expose] public section
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.PureStateMath

/-! A projective acceptance certificate does not supply a full-phase error
certificate. The final consumer below uses the actual fixed-word interpreter. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib Qatlib.Concepts.MatrixAccess.RitzPipeline
open scoped Classical Matrix.Norms.L2Operator

theorem negative_phase_exact {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : approxUpToPhase (-M) M 0 := by
  refine ⟨Real.pi, ?_⟩
  rw [Complex.exp_pi_mul_I]
  simp

theorem negative_phase_full_error {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : ‖-M - M‖ = 2 * ‖M‖ := by
  have he : -M - M = (-2 : ℂ) • M := by
    simp [neg_add_rev, two_smul, sub_eq_add_neg]
  rw [he, norm_smul]
  norm_num

/-- An actual finite description of the identity target, not a new matrix oracle. -/
def projectiveWitnessTarget : LocalQFTGate 1 := .cp 0 0 0 false

/-- One clean auxiliary wire and eight legal fixed primitive letters. -/
def projectiveWitnessAnswer : SynthAnswer := ⟨2, projectiveWitnessWord⟩

/-- The existing projective acceptance contract accepts this same answer at
every requested precision. This is not a claim about a uniform compiler. -/
theorem projectiveWitness_accepts (k : ℕ) :
    Accepts 1 projectiveWitnessTarget k projectiveWitnessAnswer := by
  refine ⟨⟨1, rfl⟩, projectiveWitnessWord_legal, rfl, ?_, ?_⟩
  · change approxUpToPhase
      (localProgramMatrix projectiveWitnessWord * cleanEmbed 1 2)
      (cleanEmbed 1 2 * localGateMatrix (.cp (0 : Fin 1) 0 0 false)) (tolerance k)
    rw [projectiveWitnessWord_matrix, projectiveIdentityTarget_matrix,
      Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨θ, hθ⟩ := negative_phase_exact (cleanEmbed 1 2)
    exact ⟨θ, hθ.trans (tolerance_nonneg k)⟩
  · change ancillaRestored 1
      (localProgramMatrix projectiveWitnessWord * cleanEmbed 1 2) (tolerance k)
    rw [projectiveWitnessWord_matrix]
    intro ψ hψ
    exact (cleanEmbed_one_two_neg_restored ψ hψ).trans (tolerance_nonneg k)

/-- The very same legal answer has full clean-input error exactly two. -/
theorem projectiveWitness_full_error :
    ‖localProgramMatrix projectiveWitnessAnswer.word * cleanEmbed 1 projectiveWitnessAnswer.width -
      cleanEmbed 1 projectiveWitnessAnswer.width * localGateMatrix projectiveWitnessTarget‖ = 2 := by
  change ‖localProgramMatrix projectiveWitnessWord * cleanEmbed 1 2 -
    cleanEmbed 1 2 * localGateMatrix (.cp (0 : Fin 1) 0 0 false)‖ = 2
  rw [projectiveWitnessWord_matrix, projectiveIdentityTarget_matrix,
    Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one]
  simpa only [cleanEmbed_one_two_norm, mul_one] using!
    negative_phase_full_error (cleanEmbed 1 2)

theorem projectiveWitness_unitary :
    localProgramMatrix projectiveWitnessAnswer.word ∈ Matrix.unitaryGroup (Reg 2) ℂ := by
  exact (localDyadicProgram_run_adjoint_cost 2 projectiveWitnessWord 0).2.2.2.2.1

theorem projectiveWitness_det :
    Matrix.det (localProgramMatrix projectiveWitnessAnswer.word) = 1 := by
  change Matrix.det (localProgramMatrix projectiveWitnessWord) = 1
  rw [projectiveWitnessWord_matrix, Matrix.det_neg, Matrix.det_one]
  norm_num [Reg, Fintype.card_fun]

/-- Even adding special unitarity to the actual projective acceptance
certificate does not imply the full-phase error required downstream. -/
theorem projectiveWitness_not_full_error (k : ℕ) :
    ¬ ‖localProgramMatrix projectiveWitnessAnswer.word * cleanEmbed 1 projectiveWitnessAnswer.width -
      cleanEmbed 1 projectiveWitnessAnswer.width * localGateMatrix projectiveWitnessTarget‖ ≤
        tolerance k := by
  rw [projectiveWitness_full_error]
  have ht : tolerance k ≤ 1 := by
    dsimp [tolerance]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem projectiveAcceptance_full_error_counterexample :
    ∃ (g : LocalQFTGate 1) (ans : SynthAnswer), ans.width = 2 ∧ ans.word.length = 8 ∧
      localProgramMatrix ans.word ∈ Matrix.unitaryGroup (Reg ans.width) ℂ ∧
      Matrix.det (localProgramMatrix ans.word) = 1 ∧
      ∀ k : ℕ, Accepts 1 g k ans ∧
        ¬ ‖localProgramMatrix ans.word * cleanEmbed 1 ans.width -
          cleanEmbed 1 ans.width * localGateMatrix g‖ ≤ tolerance k := by
  refine ⟨projectiveWitnessTarget, projectiveWitnessAnswer, rfl, ?_,
    projectiveWitness_unitary, projectiveWitness_det, ?_⟩
  · rfl
  · intro k
    exact ⟨projectiveWitness_accepts k, projectiveWitness_not_full_error k⟩

#print axioms negative_phase_exact
#print axioms negative_phase_full_error
#print axioms projectiveWitnessTarget
#print axioms projectiveWitnessAnswer
#print axioms projectiveWitness_accepts
#print axioms projectiveWitness_full_error
#print axioms projectiveWitness_unitary
#print axioms projectiveWitness_det
#print axioms projectiveWitness_not_full_error
#print axioms projectiveAcceptance_full_error_counterexample
end TrotterLongRangeResearch
