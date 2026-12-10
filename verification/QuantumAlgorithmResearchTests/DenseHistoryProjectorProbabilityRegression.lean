import QuantumAlgorithmResearch.DenseHistory.ProjectorHistoryBorn
import QuantumAlgorithmResearch.DenseHistory.SmallProbabilityAEBudget
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess

/-! Actual normalization-one projector-block input, raw original integral,
and the same native AE program's square budget. History implementation and
unknown-oracle lowering remain separate from this conditional readout bridge. -/
set_option autoImplicit false

noncomputable section
namespace QuantumAlgorithmResearchTests.DenseHistoryProjectorProbabilityRegression
open Matrix Qatlib MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator

private def projector : Matrix Bool Bool ℂ := Matrix.diagonal (fun b => if b then 1 else 0)
private def projectorAccess : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  permMatrix (fun x => (x.1 ^^ (!x.2),x.2))

private theorem projector_contract :
    ProjectedUnitaryEncoding projector projectorAccess (encodingFiber false) (encodingFiber false) := by
  refine ⟨permMatrix_unitary ?_, encodingFiber_isIsometry false,
    encodingFiber_isIsometry false, ?_⟩
  · rintro ⟨b,d⟩
    cases b <;> cases d <;> rfl
  · ext b d
    rw [compress_encodingFiber_eq]
    cases b <;> cases d <;> simp [projector, projectorAccess, permMatrix]

private theorem projector_star : projectorᴴ = projector := by
  ext b d
  cases b <;> cases d <;> simp [projector]

private theorem projector_square : projector * projector = projector := by
  rw [projector, Matrix.diagonal_mul_diagonal]
  ext b d
  cases b <;> cases d <;> simp

private def rawIntegral {E : Type} [Fintype E] (H : Matrix Bool Bool ℂ)
    (psi : QState (E × Bool)) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, (Matrix.trace (projector *
    (HamiltonianEvolution H t * purifiedDensity psi * (HamiltonianEvolution H t)ᴴ))).re

example {E : Type} [Fintype E] [DecidableEq E]
    (H : Matrix Bool Bool ℂ) (hH : H.IsHermitian)
    (psi : QState (E × Bool)) (hpsi : Normalized psi)
    (alpha T : ℝ) (halpha : ‖H‖ ≤ alpha) (hT : 0 ≤ T) (N : ℕ) (hN : 0 < N) :
    |rawIntegral H psi T - T * MeasureProb
      (ProjectorHistoryBorn.idealOutput projectorAccess false
        (fun j : Fin N => HamiltonianEvolution H (T * FilteredEvolution.Clock.midpoint N j)) psi)
      {x | x.2.2.1 = false}| ≤ alpha * ‖projector‖ * T^2 / (2*N) :=
  ProjectorHistoryBorn.midpoint_born_quadrature H hH projector projectorAccess false
    projector_contract projector_star projector_square psi hpsi alpha T halpha hT N hN

example (T B eps : ℚ) (hT : 0 ≤ T) (hB : 0 ≤ B) (heps : 0 < eps) :
    1024*B*T ≤ eps^2*(Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps : ℚ)^2 ∧
    64*T ≤ eps*(Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps : ℚ)^2 ∧
    (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps : ℚ)^2 ≤
      8+4*Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.request T B eps ∧
    T/(2:ℚ)^(Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits T eps) ≤ eps/8 :=
  ⟨Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.variance_budget_rat T B eps heps,
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.quadratic_budget_rat T B eps heps,
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counter_square_upper T B eps hT hB,
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoder_budget_rat T eps heps⟩

/-- A concrete native program, including real control/QFT synthesis, at its
own actual Born target. This endpoint does not take a caller probability law. -/
example (T eps : ℚ) (hT : 0 < T) (heps : 0 < eps) :
    MeasureProb (PaidFiniteFreshMedian.execute
      (SmallProbabilityAEBudget.trial T T eps ([] : List (TaylorFiniteInstructions.Instruction 1)) 0))
      (Finset.univ.filter (fun z =>
        |((SmallProbabilityAEBudget.trial T T eps
          ([] : List (TaylorFiniteInstructions.Instruction 1)) 0).decode z : ℝ) -
          (T:ℝ)*SmallProbabilityAEBudget.amplitude
            ([] : List (TaylorFiniteInstructions.Instruction 1)) 0| ≤ 5*(eps:ℝ)/8)) ≥ 3/4 := by
  have hlegal : Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionLegal
      (([] : List (TaylorFiniteInstructions.Instruction 1)).map TaylorFiniteInstructions.interpret) := by
    simp [Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionLegal]
  apply SmallProbabilityAEBudget.success_actual_mass T T eps hT heps [] 0 hlegal
  exact (mul_le_mul_of_nonneg_left (SmallProbabilityAEBudget.amplitude_le_one [] 0 hlegal)
    (by exact_mod_cast hT.le)).trans_eq (mul_one _)

end QuantumAlgorithmResearchTests.DenseHistoryProjectorProbabilityRegression
